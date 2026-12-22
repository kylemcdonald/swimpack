//! The compression model: one pass in document order, context mixing, bounded memory.
//!
//! Every line is a sequence of (markup token, value) pairs. Tokens are guessed from the same
//! flight's previous message of the same kind and from the preceding tokens. For each value a
//! handful of candidates is collected (this flight's last value of the field, what followed the
//! previous value last time, a copy of another field in the message, the previous number plus
//! the usual step, ...); "is it candidate k?" is one binary decision each, and only when all
//! fail is the value spelled out. Route traversal blocks have their own model (`block`).

use crate::cm::*;
use crate::lex::{lex_blocks, parse_line, Span};
use crate::traj;
use crate::util::*;
use memchr::{memchr, memmem};
use rustc_hash::FxHashMap;
use std::io::{BufRead, Write};

pub const MAGIC: &[u8; 8] = b"SWIMPK1\n";
const NIL: u32 = u32::MAX;
const NOV: i64 = i64::MIN;
const UNK: u32 = u32::MAX - 1; // a string the model has not seen yet

// ---------- strings ----------

#[derive(Default)]
struct Interner {
    map: FxHashMap<Box<[u8]>, u32>,
    arena: Vec<u8>,
    ends: Vec<usize>,
}

impl Interner {
    fn id(&mut self, s: &[u8]) -> u32 {
        if let Some(&i) = self.map.get(s) {
            return i;
        }
        let i = self.ends.len() as u32;
        self.map.insert(s.into(), i);
        self.arena.extend_from_slice(s);
        self.ends.push(self.arena.len());
        i
    }
    /// Id of a string if it is known. The encoder must not register a string before it is coded:
    /// ids feed the contexts and the decoder assigns them in coding order.
    fn peek(&self, s: &[u8]) -> u32 {
        self.map.get(s).copied().unwrap_or(UNK)
    }
    fn get(&self, i: u32) -> &[u8] {
        let i = i as usize;
        &self.arena[if i == 0 { 0 } else { self.ends[i - 1] }..self.ends[i]]
    }
}

// A value is a tagged integer: numbers are v << 1, strings are id << 1 | 1.
#[inline]
fn vnum(v: i64) -> i64 {
    v << 1
}
#[inline]
fn vstr(id: u32) -> i64 {
    (id as i64) << 1 | 1
}
#[inline]
fn is_str(v: i64) -> bool {
    v & 1 == 1
}

fn hb(s: &[u8]) -> u64 {
    let mut h = 0xcbf2_9ce4_8422_2325u64;
    for &c in s {
        h = (h ^ c as u64).wrapping_mul(0x0000_0100_0000_01b3);
    }
    mix(h, s.len() as u64)
}

/// Checksum of the original bytes, stored at the end of the file.
pub struct Sum(u64, u64);
impl Sum {
    pub fn new() -> Self {
        Sum(0x243F_6A88_85A3_08D3, 0)
    }
    pub fn add(&mut self, b: &[u8]) {
        self.1 += b.len() as u64;
        let mut it = b.chunks_exact(8);
        for c in &mut it {
            self.0 = (self.0 ^ u64::from_le_bytes(c.try_into().unwrap())).wrapping_mul(0x9E37_79B9_7F4A_7C15).rotate_left(29);
        }
        for &c in it.remainder() {
            self.0 = (self.0 ^ c as u64).wrapping_mul(0xD6E8_FEB8_6659_FD93).rotate_left(31);
        }
    }
    pub fn get(&self) -> u64 {
        mix(self.0, self.1)
    }
}

// ---------- fields ----------

const K: usize = 10; // candidate kinds
const C_REF: usize = 0; // this flight's previous message of this kind, aligned
const C_ENT: usize = 1; // last value of the field for this flight / callsign
const C_VAL: usize = 2; // what followed the previous value last time
const C_VAL2: usize = 3; // what followed the previous two values last time
const C_LINK: usize = 4; // copy of another field of this message
const C_LAST: usize = 5; // the field's last value
const C_STEP: usize = 6; // previous number + this field's last step
const C_STEP2: usize = 7; // previous number + the step that followed the previous step
const C_REFD: usize = 8; // previous number + the step the reference message took here

const C_POS: usize = 9; // from the motion of the flight, or of the clock

#[derive(Clone, Copy, PartialEq)]
enum Sp {
    Lat(u8),
    Lon(u8),
    Clock,
    Sent,
    Port,
    NextLat,
    NextLon,
    None,
    Uuid,
    Tail,
    Dep,
    Arr,
    Acid,
    Fac,
    FlightRef,
}

struct Col {
    name: u64,
    label: String,
    sp: Sp,
    ty: u8,
    param: u8,
    score: i32,
    flips: u8,
    seen: bool,
    last: i64,
    step: i64,
    hist: u32,
    link: u32,
    hit: [i32; K],
    mag: [i32; K],
    lastmag: u32,
    slots: Vec<i64>,
    next: usize,
    slot_ok: i32,
    cost: f64,
    n: u64,
}

/// Last two reported positions of a flight, in arc seconds, with their times.
#[derive(Clone, Copy, Default)]
struct Pos {
    a: [i32; 2],
    o: [i32; 2],
    t: [i64; 2],
    err: [u8; 2], // size of the last prediction errors
}

struct Tok {
    text: Vec<u8>,
    term: bool,
    start: bool,
    block: bool,
    opens: bool,
    col: FxHashMap<u32, u32>,
    tag: u32,
}

#[derive(Clone, Copy, Default)]
struct Rng {
    s: u32,
    e: u32,
}

/// Lists of one traversal block, as ranges into the shared arrays. Each range ends in a sentinel.
#[derive(Clone, Copy, Default)]
struct Traj {
    fix: Rng,
    wp: Rng,
    air: Rng,
    cen: Rng,
    sec: Rng,
}

#[derive(Clone, Copy)]
struct Wp {
    a: i32,
    o: i32,
    t: i32,
    fix: u32, // name of the fix here, or NIL
}
#[derive(Clone, Copy)]
struct Nt {
    name: u32,
    t: i32,
    wp: u32, // index into the waypoint array, or NIL
}
const END: u32 = u32::MAX - 7;
const ENDP: i32 = i32::MAX;

/// The newest 2^k items of an endless list, addressed by their running number.
struct Ring<T> {
    v: Vec<T>,
    n: u32,
    mask: u32,
}
impl<T: Copy> Ring<T> {
    fn new(bits: u32, zero: T) -> Self {
        Ring { v: vec![zero; 1 << bits], n: 0, mask: (1 << bits) - 1 }
    }
    #[inline]
    fn push(&mut self, x: T) {
        self.v[(self.n & self.mask) as usize] = x;
        self.n += 1;
    }
    #[inline]
    fn len(&self) -> u32 {
        self.n
    }
    /// Still stored, with room for the lists of one more message.
    #[inline]
    fn live(&self, i: u32) -> bool {
        i < self.n && self.n - i + 8192 < self.mask
    }
    #[inline]
    fn get(&self, i: u32) -> Option<&T> {
        if i < self.n { Some(&self.v[(i & self.mask) as usize]) } else { None }
    }
}
impl<T> std::ops::Index<u32> for Ring<T> {
    type Output = T;
    #[inline]
    fn index(&self, i: u32) -> &T {
        &self.v[(i & self.mask) as usize]
    }
}
impl<T> std::ops::IndexMut<u32> for Ring<T> {
    #[inline]
    fn index_mut(&mut self, i: u32) -> &mut T {
        &mut self.v[(i & self.mask) as usize]
    }
}

/// A markup token and the value after it in eight bytes; values that need more are not kept.
#[inline]
fn pack(tok: u32, v: i64) -> u64 {
    let v = if v << 16 >> 16 == v { v } else { PNONE };
    (tok as u64) << 48 | (v as u64 & 0xffff_ffff_ffff)
}
const PNONE: i64 = -(1 << 47);
#[inline]
fn ptok(x: u64) -> u32 {
    (x >> 48) as u32
}
#[inline]
fn pval(x: u64) -> i64 {
    let v = (x << 16) as i64 >> 16;
    if v == PNONE { NOV } else { v }
}

/// Fixed-size cache from context to value; newest entry wins.
struct Vals {
    t: Vec<(u32, i64)>,
}
impl Vals {
    fn new(bits: u32) -> Self {
        Vals { t: vec![(0, NOV); 1 << bits] }
    }
    #[inline]
    fn get(&self, h: u64) -> i64 {
        let e = self.t[h as usize & (self.t.len() - 1)];
        if e.0 == (h >> 32) as u32 { e.1 } else { NOV }
    }
    #[inline]
    fn set(&mut self, h: u64, v: i64) {
        let n = self.t.len() - 1;
        self.t[h as usize & n] = ((h >> 32) as u32, v);
    }
}

/// Hash table from context to array index; newest entry wins.
struct Look {
    t: Vec<(u32, u32)>,
}
impl Look {
    fn new(bits: u32) -> Self {
        Look { t: vec![(0, NIL); 1 << bits] }
    }
    #[inline]
    fn get(&self, h: u64) -> u32 {
        let e = self.t[h as usize & (self.t.len() - 1)];
        if e.0 == (h >> 32) as u32 {
            e.1
        } else {
            NIL
        }
    }
    #[inline]
    fn set(&mut self, h: u64, v: u32) {
        let n = self.t.len() - 1;
        self.t[h as usize & n] = ((h >> 32) as u32, v);
    }
}

pub struct LineIn<'a> {
    pub recv: i64,
    pub logical: &'a [u8],
    pub spans: &'a [Span],
}

pub struct Model<C: Coder> {
    pub cm: Cm<C>,
    strs: Interner,
    toks: Vec<Tok>,
    tokmap: [FxHashMap<Vec<u8>, u32>; 2],
    tags: FxHashMap<Vec<u8>, u32>,
    cols: Vec<Col>,
    colmap: FxHashMap<(u32, u64), u32>,
    // token prediction
    o2: FxHashMap<u64, u32>,
    o3: FxHashMap<u64, u32>,
    ov: FxHashMap<u64, u32>,
    thist: u32,
    // stored messages
    log: Ring<u64>,
    refs: FxHashMap<u64, (u32, u32)>,
    // value prediction
    ent: Vals,
    foll: Vals,
    foll2: Vals,
    stepm: Vals,
    msg_vals: Vec<(u32, i64)>,
    // flights
    flights: FxHashMap<i64, u32>,
    fseq: Vec<i64>,
    last_fl: FxHashMap<u32, u32>,
    last_fac: i64,
    fac_after: FxHashMap<i64, i64>,
    maxref: i64,
    // routes
    trajs: FxHashMap<u32, Traj>,
    od: FxHashMap<u64, Traj>,
    fix: Ring<Nt>,
    sec: Ring<Nt>,
    cen: Ring<Nt>,
    air: Ring<Nt>,
    wp: Ring<Wp>,
    fixm: Look,
    wpm: Look,
    secm: Look,
    airm: Look,
    geo: Geo,
    fixpos: FxHashMap<u32, (i32, i32)>,
    center_of: FxHashMap<u32, u32>,
    uuids: FxHashMap<u32, Vec<u128>>,
    heads: Vec<i64>,
    flog: FxHashMap<u32, Vec<u32>>,
    fidx: FxHashMap<u64, u32>,
    pos: FxHashMap<u64, Pos>,
    pkey: u64,
    pctx: u64,
    // text
    hist: Vec<u8>,
    hmap: Vec<u32>,
    prev_recv: i64,
    clock: i64,
    sent: i64,
    cur: (i32, i32),
    guess: (i32, i32),
    next: Option<(i32, i32)>,
    lh: [u32; 8],
    pub cat: [(f64, u64); 24],
    tmp: Vec<u8>,
}

const CATS: [&str; 24] = [
    "receive time", "tokens", "new tokens", "flight identity", "fix names", "fix times", "waypoint positions", "waypoint times", "airways", "sector names",
    "sector times", "center names", "center times", "verbatim", "", "", "", "", "", "", "", "", "", "",
];

#[inline]
fn lg(x: i64) -> u64 {
    64 - x.unsigned_abs().leading_zeros() as u64
}

/// Sines and tangents in steps of 0.01 degree, built with + - * / so every machine agrees.
struct Geo {
    sin: Vec<f64>, // 0..=360 degrees
    tan: Vec<f64>, // 0..=89.9 degrees
}
impl Geo {
    fn new() -> Self {
        let pi = 3.141_592_653_589_793_f64;
        let q: Vec<f64> = (0..=9000)
            .map(|i| {
                let x = i as f64 * pi / 18000.0;
                let (mut t, mut s) = (x, x);
                for k in 1..14 {
                    t = -t * x * x / ((2 * k) as f64 * (2 * k + 1) as f64);
                    s += t;
                }
                s
            })
            .collect();
        let sin = (0..=36000usize)
            .map(|i| match i / 9000 {
                0 => q[i],
                1 => q[18000 - i],
                2 => -q[i - 18000],
                _ => -q[36000 - i],
            })
            .collect();
        let tan = (0..=8990).map(|i| q[i] / q[9000 - i]).collect();
        Geo { sin, tan }
    }
    fn s(&self, x: i32) -> f64 {
        self.sin[x.rem_euclid(36000) as usize]
    }
    fn t(&self, a: i32) -> f64 {
        let t = self.tan[a.unsigned_abs().min(8990) as usize];
        if a < 0 { -t } else { t }
    }
    /// Latitude where the great circle from A to B crosses longitude `o` (0.01 degree units).
    fn lat_at(&self, a: (i32, i32), b: (i32, i32), o: i32) -> i32 {
        let d = self.s(b.1 - a.1);
        if d == 0.0 {
            return a.0;
        }
        let t = (self.t(a.0) * self.s(b.1 - o) + self.t(b.0) * self.s(o - a.1)) / d;
        let m = if t < 0.0 { -t } else { t };
        let i = self.tan.partition_point(|&x| x < m).min(8990);
        let i = if i > 0 && m - self.tan[i - 1] < self.tan[i] - m { i - 1 } else { i } as i32;
        if t < 0.0 { -i } else { i }
    }
    /// Longitude where the great circle from A to B crosses latitude `a0`, between A and B.
    fn lon_at(&self, a: (i32, i32), b: (i32, i32), la: i32) -> i32 {
        let up = b.0 > a.0;
        let (mut u, mut v) = (0i32, (b.1 - a.1).abs());
        let sg = if b.1 < a.1 { -1 } else { 1 };
        while v - u > 1 {
            let m = (u + v) / 2;
            if (self.lat_at(a, b, a.1 + sg * m) < la) == up { u = m } else { v = m }
        }
        let e = |m: i32| (self.lat_at(a, b, a.1 + sg * m) - la).abs();
        a.1 + sg * if e(u) <= e(v) { u } else { v }
    }
}

static COSD: [u32; 10] = [65536, 64540, 61584, 56756, 50203, 42126, 32768, 22415, 11380, 0];
fn dist(a0: i32, o0: i32, a1: i32, o1: i32) -> f64 {
    let d = ((a0 + a1).unsigned_abs() as usize / 200).min(89);
    let (i, f) = (d / 10, d % 10);
    let c = (COSD[i] as f64 * (10 - f) as f64 + COSD[i + 1] as f64 * f as f64) / 655360.0;
    let (y, x) = ((a1 - a0) as f64, (o1 - o0) as f64 * c);
    (x * x + y * y).sqrt()
}

/// One list being predicted from an older list (this flight's last one, or one that matched).
#[derive(Clone, Copy)]
struct Al {
    p: u32,  // index of the predicted next element, NIL = none
    j0: u32, // element the previous item matched, NIL = none
    e: u32,  // sentinel index (0 = unknown)
    run: u32,
}
impl Al {
    fn none() -> Self {
        Al { p: NIL, j0: NIL, e: 0, run: 0 }
    }
    fn at(r: Rng) -> Self {
        if r.e > r.s {
            Al { p: r.s, j0: NIL, e: r.e - 1, run: 0 }
        } else {
            Al::none()
        }
    }
}

impl<C: Coder> Model<C> {
    pub fn new(c: C, track: bool) -> Self {
        Model {
            cm: Cm::new(c, 24, track),
            strs: Interner::default(),
            toks: Vec::new(),
            tokmap: Default::default(),
            tags: FxHashMap::default(),
            cols: Vec::new(),
            colmap: FxHashMap::default(),
            o2: FxHashMap::default(),
            o3: FxHashMap::default(),
            ov: FxHashMap::default(),
            thist: 0,
            log: Ring::new(24, 0),
            refs: FxHashMap::default(),
            ent: Vals::new(22),
            foll: Vals::new(19),
            foll2: Vals::new(19),
            stepm: Vals::new(17),
            msg_vals: Vec::new(),
            flights: FxHashMap::default(),
            fseq: vec![0],
            last_fl: FxHashMap::default(),
            last_fac: 0,
            fac_after: FxHashMap::default(),
            maxref: 0,
            trajs: FxHashMap::default(),
            od: FxHashMap::default(),
            fix: Ring::new(21, Nt { name: END, t: 0, wp: NIL }),
            sec: Ring::new(21, Nt { name: END, t: 0, wp: NIL }),
            cen: Ring::new(20, Nt { name: END, t: 0, wp: NIL }),
            air: Ring::new(19, Nt { name: END, t: 0, wp: NIL }),
            wp: Ring::new(23, Wp { a: ENDP, o: 0, t: 0, fix: NIL }),
            fixm: Look::new(18),
            wpm: Look::new(21),
            secm: Look::new(18),
            airm: Look::new(16),
            geo: Geo::new(),
            fixpos: FxHashMap::default(),
            center_of: FxHashMap::default(),
            uuids: FxHashMap::default(),
            heads: Vec::new(),
            flog: FxHashMap::default(),
            fidx: FxHashMap::default(),
            pos: FxHashMap::default(),
            pkey: 0,
            pctx: 0,
            hist: Vec::new(),
            hmap: vec![0; 1 << 18],
            prev_recv: 0,
            clock: 0,
            sent: 0,
            cur: (0, 0),
            guess: (-1, -1),
            next: None,
            lh: [0; 8],
            cat: [(0.0, 0); 24],
            tmp: Vec::new(),
        }
    }

    // ---------- text ----------

    /// Spell out a string. `c` identifies the field, `p1`/`p2` are strings it may resemble.
    fn text(&mut self, s: &[u8], c: u64, p1: Option<i64>, p2: Option<i64>) -> Vec<u8> {
        let g = |m: &Self, p: Option<i64>| -> Vec<u8> { p.filter(|&v| v != NOV && is_str(v)).map_or(Vec::new(), |v| m.strs.get((v >> 1) as u32).to_vec()) };
        let (a, b) = (g(self, p1), g(self, p2));
        let mut out: Vec<u8> = Vec::with_capacity(s.len());
        let (mut ok1, mut ok2) = (!a.is_empty(), !b.is_empty());
        let mut pre = mix(c, 77);
        let mut mp = 0usize; // match position in the history of spelled-out text
        let mut ml = 0u32;
        loop {
            let i = out.len();
            let ch = if C::DEC { 0 } else { s.get(i).copied().unwrap_or(0) } as u32;
            let at = |k: usize| if i >= k { out[i - k] as u64 } else { 0 };
            let (c1, c2, c3) = (at(1), at(2), at(3));
            let e1 = if ok1 { a.get(i).copied().unwrap_or(0) as u64 + 1 } else { 0 };
            let e2 = if ok2 { b.get(i).copied().unwrap_or(0) as u64 + 1 } else { 0 };
            let e3 = if ml > 0 { self.hist[mp] as u64 + 1 } else { 0 };
            let o3 = c1 | c2 << 8 | c3 << 16;
            let h = [
                mix(mix(c, i.min(20) as u64), 1),
                mix(mix(c, c1), 2),
                mix(c1 | c2 << 8, 3 + (c << 8)),
                mix(o3 | at(4) << 24, 4),
                pre,
                mix(e1 | e2 << 9, mix(c, 6)),
                mix(e3 | (ml.min(15) as u64) << 9, 7),
            ];
            let mut node = 1u32;
            let exp3 = e3.wrapping_sub(1) as u32;
            for k in (0..8).rev() {
                let e3ok = e3 > 0 && (exp3 | 256) >> (k + 1) == node;
                let r = self.cm.bit(ch >> k & 1, &h, node as u64, 12288 + if e3ok { ml.min(15) as usize } else { 0 } * 4 + (e1 > 0) as usize * 2 + (e2 > 0) as usize, 12288 + 64 + (i.min(15) * 8 + k as usize));
                node = node << 1 | r;
            }
            let ch = node as u8;
            // history and its hash of the last five bytes
            if e3 > 0 && exp3 as u8 == ch {
                ml += 1;
                mp += 1;
            } else {
                ml = 0;
            }
            self.hist.push(ch);
            let n = self.hist.len();
            if n >= 5 {
                let w = &self.hist[n - 5..];
                let x = (u32::from_le_bytes([w[0], w[1], w[2], w[3]]) as u64 | (w[4] as u64) << 32).wrapping_mul(0x9E37_79B9_7F4A_7C15) >> 46;
                if ml == 0 {
                    let q = self.hmap[x as usize] as usize;
                    if q > 0 {
                        mp = q;
                        ml = 1;
                    }
                }
                self.hmap[x as usize] = n as u32;
            }
            if ch == 0 {
                break;
            }
            ok1 = ok1 && a.get(i) == Some(&ch);
            ok2 = ok2 && b.get(i) == Some(&ch);
            pre = mix(pre, ch as u64 + 1);
            out.push(ch);
        }
        out
    }

    // ---------- tokens ----------

    fn new_tok(&mut self, text: Vec<u8>, term: bool) -> u32 {
        let id = self.toks.len() as u32;
        let x = memchr(0, &text).map_or(&text[..], |k| &text[k + 1..]);
        let tag = memchr::memrchr(b'<', x).map(|k| {
            let t = &x[k..];
            let e = t.iter().position(|&b| b == b' ' || b == b'>' || b.is_ascii_whitespace()).unwrap_or(t.len());
            t[..e].to_vec()
        });
        let opens = tag.is_some();
        let nt = self.tags.len() as u32;
        let tag = tag.map_or(NIL, |t| *self.tags.entry(t).or_insert(nt));
        self.toks.push(Tok {
            start: memmem::find(&text, b"fltdMessage ").is_some(),
            block: text.ends_with(traj::OPEN),
            opens,
            term,
            tag,
            col: FxHashMap::default(),
            text: text.clone(),
        });
        self.tokmap[term as usize].insert(text, id);
        id
    }

    fn column(&mut self, tok: u32, tagctx: u32) -> u32 {
        if let Some(&c) = self.toks[tok as usize].col.get(&tagctx) {
            return c;
        }
        let t = &self.toks[tok as usize].text;
        let x = memchr(0, t).map_or(&t[..], |k| &t[k + 1..]);
        let tail = memchr::memrchr(b'<', x).map_or(&t[..], |k| &x[k..]);
        let n = self.cols.len() as u32;
        // the field's own name: attribute name, or element name
        let local: Vec<u8> = {
            let q: Vec<&[u8]> = tail.split(|b| !(b.is_ascii_alphanumeric() || *b == b'_')).filter(|w| !w.is_empty()).collect();
            q.last().map_or(Vec::new(), |w| w.to_vec())
        };
        let dms = [&b"degrees"[..], b"minutes", b"seconds"].iter().position(|w| *w == &local[..]);
        let tagname = |n: &[u8]| self.tags.get(n).copied() == Some(tagctx);
        let sp = match &local[..] {
            _ if dms.is_some() && tagname(b"<nxce:latitudeDMS") => Sp::Lat(dms.unwrap() as u8),
            _ if dms.is_some() && tagname(b"<nxce:longitudeDMS") => Sp::Lon(dms.unwrap() as u8),
            b"latitudeDecimal" if tagname(b"<nxcm:nextEvent") => Sp::NextLat,
            b"longitudeDecimal" if tagname(b"<nxcm:nextEvent") => Sp::NextLon,
            b"JMS_BEA_DeliveryTime" => Sp::Clock,
            b"sourceTimeStamp" => Sp::Sent,
            b"airport" => Sp::Port,
            b"UUID" | b"MessageUUID" => Sp::Uuid,
            b"breadcrumbId" => Sp::Tail,
            b"depArpt" => Sp::Dep,
            b"arrArpt" => Sp::Arr,
            b"aircraftId" | b"acid" => Sp::Acid,
            b"sourceFacility" => Sp::Fac,
            b"flightRef" | b"flightReference" => Sp::FlightRef,
            _ => Sp::None,
        };
        let local = if sp == Sp::FlightRef { b"flightRef".to_vec() } else { local };
        let key = (tagctx, hb(tail));
        let c = *self.colmap.entry(key).or_insert(n);
        if c == n {
            self.cols.push(Col {
                name: hb(&local),
                label: String::from_utf8_lossy(&tail[tail.len().saturating_sub(70)..]).replace('\n', " "),
                sp,
                ty: T_STR,
                param: 0,
                score: 0,
                flips: 0,
                seen: false,
                last: NOV,
                step: 0,
                hist: 0,
                link: NIL,
                hit: [2000, 2200, 1500, 1800, 1600, 1000, 900, 950, 1200, 1100],
                mag: [10; K],
                lastmag: 0,
                slots: Vec::new(),
                next: 0,
                slot_ok: 1000,
                cost: 0.0,
                n: 0,
            });
        }
        self.toks[tok as usize].col.insert(tagctx, c);
        c
    }

    // ---------- lines ----------

    /// Code one well-formed line. Returns the receive time; the text goes to `out` when decoding.
    pub fn line(&mut self, inp: Option<&LineIn>, out: &mut Vec<u8>) -> i64 {
        let c0 = self.cm.cost;
        let d = self.cm.num(inp.map_or(0, |l| l.recv.wrapping_sub(self.prev_recv)), &[mix(1, 9001), mix(self.lh[0] as u64, 9002), mix(self.lh[0] as u64 | (self.lh[1] as u64) << 8, 9003)], 1);
        let recv = self.prev_recv.wrapping_add(d);
        self.prev_recv = recv;
        self.lh[1] = self.lh[0];
        self.lh[0] = lg(d) as u32;
        self.cat[0].0 += self.cm.cost - c0;
        self.cat[0].1 += 1;

        self.msg_vals.clear();
        let (mut t1, mut t2, mut t3) = (NIL, NIL, NIL);
        let mut lastv = 0i64;
        let mut tagctx = NIL;
        let mut kid = 0u32;
        let mut entity = 0u64;
        let mut fac = NOV;
        let mut line_fl = 0u32;
        let (mut dep, mut arr) = (0i64, 0i64);
        // reference message
        let (mut rp, mut re) = (0u32, 0u32);
        let mut armed = true;
        let mut armkey = 1u64;
        let mut bound: Option<(u64, u64, u32)> = None;
        let mut docref: Option<(u64, u64, u32)> = None;
        let mut newdoc = false;
        let mut numprev = NOV;
        let mut refprev = NOV;
        let mut stepprev = 0i64;
        let mut route = 0u64; // the airports named so far in this message
        let mut mout = 0u32; // outcome history inside this line
        let mut m = 0usize;
        let mut k = 0usize;
        loop {
            // ---- token
            let (tin, tterm, span): (&[u8], bool, Option<Span>) = match inp {
                Some(l) => {
                    if k == l.spans.len() {
                        (&l.logical[m..], true, None)
                    } else {
                        (&l.logical[m..l.spans[k].s as usize], false, Some(l.spans[k]))
                    }
                }
                None => (&[], false, None),
            };
            let c0 = self.cm.cost;
            let g1 = if rp < re { ptok(self.log[rp]) } else { NIL };
            let hv = mix(t1 as u64, lastv as u64 ^ 0x55);
            let h2 = (t2 as u64) << 32 | t1 as u64;
            let h3 = mix(h2, t3 as u64);
            let g2 = *self.o3.get(&h3).unwrap_or(&NIL);
            let g3 = *self.o2.get(&h2).unwrap_or(&NIL);
            let g4 = *self.ov.get(&hv).unwrap_or(&NIL);
            let want = if C::DEC { NIL } else { self.tokmap[tterm as usize].get(tin).copied().unwrap_or(NIL) };
            let mut id = NIL;
            let mut tried = [NIL; 4];
            let mut nt = 0;
            for (q, g) in [g1, g4, g2, g3].into_iter().enumerate() {
                if g == NIL || tried[..nt].contains(&g) {
                    continue;
                }
                let agree = (g == g1) as u64 | ((g == g2) as u64) << 1 | ((g == g3) as u64) << 2 | ((g == g4) as u64) << 3 | (nt as u64) << 4 | ((g1 != NIL) as u64) << 6;
                let h = [
                    mix(agree, 101),
                    mix(mix(t1 as u64, g as u64), 102 + agree),
                    mix(mix(t1 as u64, g as u64), 103 + ((self.thist & 0xf) as u64) * 256),
                    mix(mix(h2, g as u64), 104),
                    mix(mix(hv, g as u64), 105),
                    mix(mix(t1 as u64, stepprev as u64), 106 + g as u64 * 8),
                ];
                let r = self.cm.bit((g == want) as u32, &h, 0, 13000 + agree as usize, 13200 + ((self.thist & 0xff) as usize));
                self.thist = self.thist << 1 | (r ^ 1);
                tried[nt] = g;
                nt += 1;
                let _ = q;
                if r == 1 {
                    id = g;
                    break;
                }
            }
            if id == NIL {
                let nn = self.toks.len() as u32;
                let sym = if want == NIL { 0 } else { want + 1 };
                let mut node = 1u32;
                for b in (0..16).rev() {
                    let h = [mix(node as u64, 201), mix(mix(node as u64, t1 as u64), 202), mix(mix(node as u64, h2), 203), mix(mix(node as u64, hv), 204)];
                    node = node << 1 | self.cm.bit(sym >> b & 1, &h, 0, 13500 + b, 13520 + b);
                }
                let sym = node & 0xffff;
                if sym == 0 {
                    let term = self.cm.bit(tterm as u32, &[mix(5, 205)], 0, 13540, 13540) != 0;
                    // tokens hold a 0 byte where the properties end; send it as 1
                    let s: Vec<u8> = tin.iter().map(|&b| if b == 0 { 1 } else { b }).collect();
                    let mut s = self.text(&s, 301, None, None);
                    if let Some(z) = memchr(1, &s) {
                        s[z] = 0;
                    }
                    id = self.new_tok(s, term);
                    debug_assert_eq!(id, nn);
                    self.cat[2].0 += self.cm.cost - c0;
                    self.cat[2].1 += 1;
                } else {
                    id = sym - 1;
                }
            }
            if g2 != id {
                self.o3.insert(h3, id);
            }
            if g3 != id {
                self.o2.insert(h2, id);
            }
            if g4 != id {
                self.ov.insert(hv, id);
            }
            self.cat[1].0 += self.cm.cost - c0;
            self.cat[1].1 += 1;
            (t3, t2, t1) = (t2, t1, id);
            // align with the reference message
            let mut refv = NOV;
            if rp < re {
                if g1 == id {
                    refv = pval(self.log[rp]);
                    rp += 1;
                } else if let Some(j) = (rp..re.min(rp + 48)).position(|z| ptok(self.log[z]) == id) {
                    refv = pval(self.log[rp + j as u32]);
                    rp += j as u32 + 1;
                }
            }
            let (start, term, block, opens, tag) = { let t = &self.toks[id as usize]; (t.start, t.term, t.block, t.opens, t.tag) };
            if C::DEC {
                out.extend_from_slice(&self.toks[id as usize].text);
            }
            if start {
                // ---- a flight message begins: who is it about?
                self.close_ref(&mut bound);
                let c0 = self.cm.cost;
                let (mut fin, mut kin, mut refno) = (&[][..], 0u32, NOV);
                if let Some(l) = inp {
                    let vs = span.map_or(l.logical.len(), |s| s.s as usize);
                    let e = memchr(b'>', &l.logical[vs..]).map_or(l.logical.len(), |t| vs + t);
                    let region = &l.logical[m..e];
                    if let Some(v) = attr(region, b" sourceFacility=\"") {
                        fin = v;
                    }
                    if let Some(v) = attr(region, b" flightRef=\"") {
                        if let Some(v) = parse(T_INT, 0, v, &mut self.tmp).filter(|v| *v > 0 && *v < 1 << 40) {
                            refno = v;
                            kin = self.flights.get(&v).copied().unwrap_or(0);
                        }
                    }
                }
                (kid, fac) = self.flight(kin, refno, fin, line_fl, fac);
                line_fl = kid;
                entity = mix(kid as u64, 0xF11);
                self.cat[3].0 += self.cm.cost - c0;
                self.cat[3].1 += 1;
                armed = true;
                armkey = mix(kid as u64, 0xABC);
                rp = 0;
                re = 0;
                self.msg_vals.clear();
                numprev = NOV;
            } else if armed && opens {
                armed = false;
                let key = mix(armkey, id as u64);
                if let Some(&(s, e)) = self.refs.get(&key).filter(|r| self.log.live(r.0)) {
                    rp = s;
                    re = e;
                } else if let Some(&(s, e)) = self.refs.get(&mix(0xABCD, id as u64)).filter(|r| self.log.live(r.0)) {
                    rp = s;
                    re = e;
                }
                bound = Some((key, mix(0xABCD, id as u64), self.log.len()));
            }
            if term {
                self.log.push(pack(id, NOV));
                break;
            }
            if opens {
                tagctx = tag;
            }
            // ---- value
            if block {
                let b = inp.map(|l| traj::parse(&l.logical[span.unwrap().s as usize..]).unwrap().0);
                self.block(b, kid, mix(dep as u64, arr as u64), out);
                self.log.push(pack(id, NOV));
                lastv = 0;
            } else {
                let c = self.column(id, tagctx);
                let vin = inp.map_or(&[][..], |l| { let s = span.unwrap(); &l.logical[s.s as usize..s.e as usize] });
                let c0 = self.cm.cost;
                let ctx = Ctx { refv, entity, lastv, numprev, refprev, stepprev, route, mout, fac, kid, recv, t1: id };
                let sp = self.cols[c as usize].sp;
                if sp == Sp::Lat(0) {
                    self.extrapolate(kid, fac);
                }
                if sp == Sp::Lat(0) || sp == Sp::Lon(0) {
                    self.position(sp == Sp::Lon(0), inp.map(|l| &l.logical[span.unwrap().s as usize..]));
                }
                let v = self.value(c, vin, &ctx, out);
                self.observe(sp, v, kid, recv);
                let col = &mut self.cols[c as usize];
                col.cost += self.cm.cost - c0;
                col.n += 1;
                match col.sp {
                    Sp::Dep => dep = v,
                    Sp::Arr => arr = v,
                    Sp::Port if kid == 0 => route = mix(route, v as u64),
                    Sp::Acid if kid == 0 => {
                        entity = mix(v as u64, 0xACD);
                        newdoc = true;
                    }
                    _ => {}
                }
                mout = mout << 1 | (col.hist & 1);
                self.log.push(pack(id, v));
                self.msg_vals.push((c, v));
                if v != NOV && !is_str(v) {
                    if numprev != NOV && (v >> 1) - (numprev >> 1) < 1 << 20 && (v >> 1) - (numprev >> 1) > -(1 << 20) {
                        stepprev = (v >> 1) - (numprev >> 1);
                    }
                    numprev = v;
                    refprev = refv;
                }
                if newdoc {
                    newdoc = false;
                    let key = mix(entity, 0xD0C);
                    if let Some((k0, k1, s)) = docref.replace((key, NIL as u64, self.log.len())) {
                        let _ = k1;
                        self.refs.insert(k0, (s, self.log.len()));
                    }
                    if let Some(&(s, e)) = self.refs.get(&key).filter(|r| self.log.live(r.0)) {
                        rp = s;
                        re = e;
                    }
                }
                lastv = if v == NOV { 0 } else { v };
            }
            if let Some(s) = span {
                m = s.e as usize;
            }
            k += 1;
        }
        self.close_ref(&mut bound);
        if let Some((k0, _, s)) = docref {
            self.refs.insert(k0, (s, self.log.len()));
        }
        recv
    }

    /// Where should this flight be by now? Last position plus last velocity, preferably from
    /// reports of the same facility (two facilities often report a flight in turn).
    fn extrapolate(&mut self, kid: u32, fac: i64) {
        self.cur = (0, 0);
        self.guess = (-1, -1);
        self.pkey = mix(kid as u64, fac as u64);
        self.pctx = 0;
        if kid == 0 {
            return;
        }
        let own = self.pos.get(&self.pkey).filter(|p| self.sent - p.t[0] < 900);
        let Some(p) = own.or_else(|| self.pos.get(&(kid as u64))) else { return };
        let (dt, gap) = ((self.sent - p.t[0]).clamp(0, 600), p.t[0] - p.t[1]);
        self.guess = (p.a[0], p.o[0]);
        let moving = p.t[1] != 0 && gap > 0 && gap < 900;
        if moving {
            let f = |v: [i32; 2]| (v[0] as i64 + ((v[0] - v[1]) as i64 * dt * 2 + gap).div_euclid(2 * gap)).max(0) as i32;
            self.guess = (f(p.a), f(p.o));
        }
        self.pctx = 1 + moving as u64 + own.is_some() as u64 * 2 + lg(dt) * 8 + (p.err[0] as u64) * 256 + (p.err[1] as u64) * 65536;
    }

    /// Code a latitude or longitude (degrees, minutes and maybe seconds attributes) as one
    /// difference from the extrapolated position; the three values that follow then come free.
    fn position(&mut self, lon: bool, ahead: Option<&[u8]>) {
        let g = if lon { self.guess.1 } else { self.guess.0 };
        if g < 0 {
            return;
        }
        let dms = ahead.and_then(|b| {
            let two = |k: &[u8]| memmem::find(&b[..b.len().min(80)], k).and_then(|i| parse(T_INTW, 2, b.get(i + k.len()..i + k.len() + 2)?, &mut Vec::new()));
            let w = if lon { 3 } else { 2 };
            let d = parse(T_INTW, w, b.get(..w as usize)?, &mut Vec::new())?;
            let e = memchr(b'>', b)?;
            let sec = if memmem::find(&b[..e], b"seconds=\"").is_some() { Some(two(b"seconds=\"")?) } else { None };
            Some((d as i32 * 60 + two(b"minutes=\"")? as i32, sec.map(|s| s as i32)))
        });
        let c = lon as u64 | self.pctx << 1;
        let e = self.pctx >> 8 & 255 | (self.pctx >> 16 & 255) << 8;
        let k = c & 0xff;
        let kind = match dms { None => 0, Some((_, None)) => 1, Some((_, Some(_))) => 2 };
        let has = self.cm.bit((kind > 0) as u32, &[mix(k, 1201)], 0, 14040, 14041);
        if has == 0 {
            if lon { self.guess.1 = -1 } else { self.guess.0 = -1 }
            return;
        }
        let sec = self.cm.bit((kind == 2) as u32, &[mix(k, 1202), mix(self.last_fac as u64, 1203)], 0, 14042, 14043) == 1;
        let (m, s) = dms.map_or((0, 0), |(m, s)| (m, s.unwrap_or(0)));
        let q = if lon { self.pctx >> 16 & 255 } else { self.pctx >> 8 & 255 };
        let h = [mix(k & 15, 1204 + sec as u64), mix(k, 1206 + sec as u64), mix(k & 15 | q << 8, 1208 + sec as u64), mix(k & 7 | e << 8, 1210 + sec as u64)];
        let v = if sec { g + self.cm.num((m * 60 + s - g) as i64, &h, 43 + lon as usize) as i32 } else { (g / 60 + self.cm.num((m - g / 60) as i64, &h, 45) as i32) * 60 };
        let err = lg((v - g) as i64) as u64;
        if lon {
            self.guess.1 = v;
            self.pctx = self.pctx & !(255 << 16) | err << 16;
        } else {
            self.guess.0 = v;
            self.pctx = self.pctx & !(255 << 8) | err << 8;
        }
    }

    fn observe(&mut self, sp: Sp, v: i64, kid: u32, recv: i64) {
        let n = if v == NOV || is_str(v) { 0 } else { v >> 1 };
        match sp {
            Sp::Clock => self.clock = recv,
            Sp::Sent => self.sent = n,
            Sp::Lat(k) => self.cur.0 = self.cur.0.wrapping_add((n as i32).wrapping_mul([3600, 60, 1][k as usize])),
            Sp::Lon(k) => {
                self.cur.1 = self.cur.1.wrapping_add((n as i32).wrapping_mul([3600, 60, 1][k as usize]));
                if k == 2 && kid != 0 {
                    let err = [(self.pctx >> 8) as u8, (self.pctx >> 16) as u8];
                    for key in [self.pkey, kid as u64] {
                        let e = self.pos.entry(key).or_default();
                        if self.sent > e.t[0] {
                            *e = Pos { a: [self.cur.0, e.a[0]], o: [self.cur.1, e.o[0]], t: [self.sent, e.t[0]], err };
                        }
                    }
                }
            }
            _ => {}
        }
    }

    /// The route point after the one nearest to the current position, as text like "41.09".
    fn ahead(&self, kid: u32) -> Option<(i32, i32)> {
        let t = self.trajs.get(&kid).filter(|t| kid != 0 && self.wp.live(t.wp.s))?;
        let p = self.pos.get(&(kid as u64))?;
        let here = (p.a[0] / 36, -(p.o[0] / 36));
        let mut best = (f64::MAX, 0u32);
        for j in t.wp.s..t.wp.e - 1 {
            let d = dist(here.0, here.1, self.wp[j].a, self.wp[j].o);
            if d <= best.0 {
                best = (d, j);
            }
        }
        let j = best.1;
        let w = |j: u32| (self.wp[j].a, self.wp[j].o);
        if j + 1 >= t.wp.e - 1 {
            return Some(w(j));
        }
        // already past the nearest point?
        let (a, b) = (w(j), w(j + 1));
        let past = dist(here.0, here.1, b.0, b.1) < dist(a.0, a.1, b.0, b.1);
        Some(if past { b } else { a })
    }

    fn close_ref(&mut self, bound: &mut Option<(u64, u64, u32)>) {
        if let Some((key, kind, s)) = bound.take() {
            let r = (s, self.log.len());
            self.refs.insert(key, r);
            self.refs.insert(kind, r);
        }
    }

    // ---------- flight identity ----------

    fn flight(&mut self, kin: u32, refno: i64, fb: &[u8], line_fl: u32, line_fac: i64) -> (u32, i64) {
        let fin = if fb.is_empty() { NOV } else { vstr(self.strs.peek(fb)) };
        // reporting facility first: it narrows down which flight reports next
        let ga = if line_fac != NOV { line_fac } else { *self.fac_after.get(&self.last_fac).unwrap_or(&self.last_fac) };
        let same = self.cm.bit((fin == ga) as u32, &[mix(ga as u64, 401 + (line_fl > 0) as u64), mix(self.last_fac as u64, 402), mix(self.lh[2] as u64 & 15, 403)], 0, 13600 + (line_fl > 0) as usize, 13602);
        self.lh[2] = self.lh[2] << 1 | same;
        let fac = if same == 1 {
            ga
        } else {
            let s = self.text(fb, 404, Some(self.last_fac), None);
            if s.is_empty() { NOV } else { vstr(self.strs.id(&s)) }
        };
        self.fac_after.insert(self.last_fac, fac);
        self.last_fac = fac;
        let fk = fac as u32;
        // then the flight
        let lastf = *self.last_fl.get(&fk).unwrap_or(&0);
        let mut kid = NIL;
        if line_fl != 0 && self.cm.bit((kin == line_fl) as u32, &[mix(1, 411), mix(fk as u64, 412)], 0, 13610, 13610) == 1 {
            return (line_fl, fac);
        }
        // A facility reports its flights in much the same order every cycle: walk its log from
        // where the last flight stood, over the entries that are still their flight's newest.
        let (fidx, flog) = (&self.fidx, self.flog.entry(fk).or_default());
        let p0 = *fidx.get(&mix(fk as u64, lastf as u64 | 1 << 40)).unwrap_or(&NIL);
        let mut steps = [0u32; 24];
        let mut ns = 0;
        if p0 != NIL {
            let mut j = p0 as usize + 1;
            while j < flog.len() && ns < 24 && j < p0 as usize + 400 {
                let f = flog[j];
                if f != lastf && f != line_fl && fidx.get(&mix(fk as u64, f as u64)) == Some(&(j as u32)) {
                    steps[ns] = f;
                    ns += 1;
                }
                j += 1;
            }
        }
        if ns > 0 {
            let w = steps[..ns].iter().position(|&f| f == kin);
            let lh = self.lh[3] as u64;
            let (c1, c2, c3) = (mix(lh & 7, 413), mix(fk as u64, 414), mix(fk as u64 | (lh & 3) << 40, 415));
            let r = self.cm.bit(w.is_some() as u32, &[c1, c2, c3], 0, 13611, 13612 + (lh as usize & 7));
            self.lh[3] = self.lh[3] << 1 | r;
            if r == 1 {
                let w = w.unwrap_or(0) as u32;
                let mut i = 0u32;
                while i + 1 < ns as u32 && self.cm.bit((w == i) as u32, &[mix(c1, 1), mix(c2, 2), mix(c3, 3)], 1 + i as u64, 13650 + i as usize, 13680 + (lh as usize & 7)) == 0 {
                    i += 1;
                }
                kid = steps[i as usize];
            }
        }
        if kid == NIL {
            let nf = self.fseq.len() as u32;
            let st = self.cm.bit((kin != 0) as u32, &[mix(fk as u64, 416), mix(lg(nf as i64), 417)], 0, 13630, 13630);
            if st == 1 {
                // a known flight: its number is close to those of flights with similar departure times
                let nb = 32 - nf.leading_zeros();
                let mut x = 0u64;
                for b in (0..nb).rev() {
                    let d = nb - 1 - b;
                    let bit = kin >> b & 1;
                    let r = if d < 7 { self.cm.bit(bit, &[mix(x | 1 << d, 418 + nb as u64), mix(mix(x | 1 << d, 419 + nb as u64), fk as u64)], 0, 13631 + d as usize, 13640) } else { self.cm.raw(bit as u64, 1) as u32 };
                    x = x << 1 | r as u64;
                }
                kid = x as u32;
            } else {
                let has = self.cm.bit((refno != NOV) as u32, &[mix(3, 420)], 0, 13641, 13641);
                if has == 1 {
                    let d = self.cm.num(refno.wrapping_sub(self.maxref), &[mix(1, 421), mix(fk as u64, 422), mix(self.lh[4] as u64, 423)], 2);
                    self.lh[4] = lg(d) as u32;
                    let r = self.maxref.wrapping_add(d);
                    self.maxref = self.maxref.max(r);
                    kid = nf;
                    self.fseq.push(r);
                    self.flights.insert(r, kid);
                    self.ent.set(mix(mix(kid as u64, 0xF11), hb(b"flightRef")), vnum(r));
                } else {
                    kid = 0;
                }
            }
        }
        if kid != 0 {
            let log = self.flog.entry(fk).or_default();
            // the flight's previous place in the log is where the next walk starts
            let k = mix(fk as u64, kid as u64);
            let old = self.fidx.insert(k, log.len() as u32);
            self.fidx.insert(mix(fk as u64, kid as u64 | 1 << 40), old.unwrap_or(NIL));
            log.push(kid);
            self.last_fl.insert(fk, kid);
        }
        (kid, fac)
    }

    // ---------- values ----------

    fn value(&mut self, c: u32, vin: &[u8], x: &Ctx, out: &mut Vec<u8>) -> i64 {
        let ci = c as usize;
        let cc = c as u64 + 1000;
        if self.cols[ci].sp == Sp::Uuid {
            return self.uuid(ci, vin, x, out);
        }
        if !self.cols[ci].seen {
            let g = if C::DEC { (0, 0) } else { guess(vin).unwrap_or((T_STR, 0)) };
            let ty = self.cm.raw(g.0 as u64, 4) as u8;
            let param = self.cm.raw(g.1 as u64, 5) as u8;
            let col = &mut self.cols[ci];
            col.seen = true;
            col.ty = ty;
            col.param = param;
            col.score = 8;
        }
        let (ty, param, name) = { let q = &self.cols[ci]; (q.ty, q.param, q.name) };
        let numeric = ty != T_STR;
        let v = if C::DEC {
            NOV
        } else {
            match if numeric { parse(ty, param, vin, &mut self.tmp).filter(|n| n.unsigned_abs() < 1 << 61) } else { None } {
                Some(n) => vnum(n),
                None => vstr(self.strs.peek(vin)),
            }
        };
        // candidates
        let hf = mix(cc, x.lastv as u64);
        let prev2 = if self.msg_vals.len() >= 2 { self.msg_vals[self.msg_vals.len() - 2].1 } else { 0 };
        let hf2 = mix(hf, prev2 as u64 ^ 0x77);
        let he = mix(x.entity, name);
        let hs = mix(cc, x.stepprev as u64 ^ 0x99);
        let mut cand = [NOV; K];
        {
            let q = &self.cols[ci];
            cand[C_REF] = x.refv;
            cand[C_ENT] = if x.entity != 0 { self.ent.get(he) } else { NOV };
            cand[C_VAL] = self.foll.get(hf);
            cand[C_VAL2] = self.foll2.get(hf2);
            if q.sp == Sp::Fac && x.fac != NOV {
                cand[C_LINK] = x.fac;
            } else if q.link != NIL {
                if let Some(&(_, w)) = self.msg_vals.iter().rev().take(64).find(|e| e.0 == q.link) {
                    cand[C_LINK] = w;
                }
            }
            cand[C_LAST] = q.last;
            if numeric {
                cand[C_POS] = match q.sp {
                    Sp::Clock if q.last != NOV && !is_str(q.last) => vnum((q.last >> 1) + x.recv - self.clock),
                    Sp::Lat(k) | Sp::Lon(k) => {
                        let lat = matches!(q.sp, Sp::Lat(_));
                        let (g, cur) = if lat { (self.guess.0, self.cur.0) } else { (self.guess.1, self.cur.1) };
                        if g < 0 {
                            NOV
                        } else {
                            let w = [3600, 60, 1][k as usize];
                            vnum((((g - cur) / w).clamp(0, if k == 0 { 180 } else { 59 })) as i64)
                        }
                    }
                    _ => NOV,
                };
            }
            if numeric && x.numprev != NOV {
                cand[C_STEP] = vnum((x.numprev >> 1).wrapping_add(q.step));
                let f = self.stepm.get(hs);
                if f != NOV {
                    cand[C_STEP2] = vnum((x.numprev >> 1).wrapping_add(f));
                }
                if x.refv != NOV && x.refprev != NOV && !is_str(x.refv) && !is_str(x.refprev) {
                    cand[C_REFD] = vnum((x.numprev >> 1).wrapping_add((x.refv >> 1).wrapping_sub(x.refprev >> 1)));
                }
            }
            for w in cand.iter_mut() {
                if *w != NOV && !numeric && !is_str(*w) {
                    *w = NOV;
                }
            }
        }
        if cand[C_POS] != NOV && matches!(self.cols[ci].sp, Sp::Lat(_) | Sp::Lon(_)) {
            self.cols[ci].hit[C_POS] = 1 << 20;
        }
        // best candidates first
        let mut order = [0usize; K];
        let mut no = 0;
        for i in 0..K {
            if cand[i] != NOV {
                let mut p = no;
                while p > 0 && self.cols[ci].hit[order[p - 1]] < self.cols[ci].hit[i] {
                    order[p] = order[p - 1];
                    p -= 1;
                }
                order[p] = i;
                no += 1;
            }
        }
        let hist = self.cols[ci].hist;
        let mut got = NOV;
        let mut tried = [NOV; 5];
        let mut nt = 0;
        for &i in &order[..no] {
            let w = cand[i];
            if tried[..nt].contains(&w) {
                continue;
            }
            if nt >= 5 {
                break;
            }
            let mut agree = 0u64;
            for j in 0..K {
                agree |= ((cand[j] == w) as u64) << j;
            }
            let have = cand[C_REF] != NOV;
            let sk = cc | (i as u64) << 32 | (nt as u64) << 40;
            let h = [
                mix(sk, 501 + agree * 1024),
                mix(sk, 502 + ((hist & 0xf) as u64) * 1024),
                mix(mix(cc, w as u64), 503 + nt as u64),
                mix(sk, 504 + ((x.mout & 0x7) as u64) * 1024 + ((have as u64) << 20)),
                mix(mix(cc, w as u64), mix(505, x.lastv as u64)),
                mix(sk, mix(506 + agree, (x.mout & 0x3f) as u64)),
                mix(cc, mix(x.t1 as u64, 507 + agree)),
            ];
            let r = self.cm.bit((v == w) as u32, &h, 0, 1024 + (ci * 8 + nt) % 6000, 13700 + (agree as usize & 0x1ff));
            for j in 0..K {
                if cand[j] == w {
                    let q = &mut self.cols[ci].hit[j];
                    *q += ((r as i32 * 4095) - *q) / 16;
                }
            }
            tried[nt] = w;
            nt += 1;
            if r == 1 {
                got = w;
                break;
            }
        }
        let hit = got != NOV;
        let mut fresh = false;
        if !hit {
            // worth a look only where a difference would cost more than a slot number
            let far = numeric && (0..K).filter(|&i| cand[i] != NOV && !is_str(cand[i])).map(|i| self.cols[ci].mag[i]).min().map_or(true, |m| m > 11 * 16);
            got = if far { self.table(ci, cc, v, numeric, x) } else { NOV };
            if got == NOV {
                got = self.spell(ci, cc, v, vin, &cand, numeric, x);
                fresh = true;
            }
        }
        if fresh && numeric {
            let q = &mut self.cols[ci];
            if !q.slots.contains(&got) {
                if q.slots.len() < 256 {
                    q.slots.push(got);
                } else {
                    q.slots[q.next] = got;
                    q.next = (q.next + 1) & 255;
                }
            }
        }
        // remember
        let n_msg = self.msg_vals.len();
        if self.cols[ci].hit[C_LINK] < 3000 && !hit {
            let lk = self.msg_vals[n_msg.saturating_sub(64)..].iter().rev().find(|e| e.1 == got).map(|e| e.0);
            if let Some(l) = lk {
                self.cols[ci].link = l;
            }
        }
        if numeric && !is_str(got) && x.numprev != NOV {
            let st = (got >> 1).wrapping_sub(x.numprev >> 1);
            self.cols[ci].step = st;
            self.stepm.set(hs, st);
        }
        self.foll.set(hf, got);
        self.foll2.set(hf2, got);
        if x.entity != 0 {
            self.ent.set(he, got);
        }
        let col = &mut self.cols[ci];
        col.hist = col.hist << 1 | (!hit) as u32;
        col.last = got;
        // write, and reconsider the type when values keep not fitting it
        let s0 = out.len();
        if is_str(got) {
            if C::DEC {
                out.extend_from_slice(self.strs.get((got >> 1) as u32));
            }
            if numeric {
                col.score -= 4;
                if col.score < 0 && col.flips < 4 {
                    col.flips += 1;
                    let g = if C::DEC { guess(&out[s0..]) } else { guess(vin) }.unwrap_or((T_STR, 0));
                    (col.ty, col.param) = if col.flips >= 4 { (T_STR, 0) } else { g };
                    col.score = 8;
                }
            }
        } else {
            if C::DEC {
                fmt(ty, param, got >> 1, out);
            }
            col.score = (col.score + 1).min(64);
        }
        got
    }

    /// Numbers that come back (the update time of a flow area, say) are named by their slot in a
    /// small table of the field's values, as long as that keeps working for the field.
    fn table(&mut self, ci: usize, cc: u64, v: i64, numeric: bool, x: &Ctx) -> i64 {
        if !numeric {
            return NOV;
        }
        let q = &mut self.cols[ci];
        let at = q.slots.iter().position(|&w| w == v);
        let mut got = NOV;
        if q.slot_ok > 250 && !q.slots.is_empty() {
            let r = self.cm.bit(at.is_some() as u32, &[mix(cc, 641), mix(cc, mix(642, x.lastv as u64)), mix(cc, 643 + (q.hist as u64 & 7) * 8), mix(cc, 644 + (x.route & 0xffff_ffff) * 8)], 0, 14050, 14051);
            q.slot_ok += (r as i32 * 4095 - q.slot_ok) / 32;
            if r == 1 {
                let w = at.unwrap_or(0) as u32;
                let mut node = 1u32;
                let h = [mix(cc, 645), mix(cc, mix(646, x.lastv as u64)), mix(cc, mix(647, x.route)), mix(cc, mix(648, q.last as u64)), mix(cc, mix(649, x.entity))];
                for b in (0..8).rev() {
                    node = node << 1 | self.cm.bit(w >> b & 1, &h, node as u64, 14060 + b, 14070);
                }
                got = q.slots.get(node as usize & 255).copied().unwrap_or(NOV);
            }
        }
        got
    }

    /// The value is none of the candidates: numbers as a difference from the closest kind of
    /// candidate, text letter by letter.
    fn spell(&mut self, ci: usize, cc: u64, v: i64, vin: &[u8], cand: &[i64; K], numeric: bool, x: &Ctx) -> i64 {
        if numeric {
            let exc = self.cm.bit(is_str(v) as u32, &[mix(cc, 601), mix(cc, 602 + (self.cols[ci].score as u64) * 8)], 0, 14000, 14001);
            if exc == 0 {
                let mut base = 0i64;
                let mut kind = K;
                let mut best = i32::MAX;
                for i in 0..K {
                    if cand[i] != NOV && !is_str(cand[i]) && self.cols[ci].mag[i] < best {
                        best = self.cols[ci].mag[i];
                        base = cand[i] >> 1;
                        kind = i;
                    }
                }
                let lm = self.cols[ci].lastmag as u64;
                let k = cc | (kind as u64) << 32;
                let r = self.cm.num((v >> 1).wrapping_sub(base), &[mix(k, 611), mix(k, 612 + lm * 64), mix(k, mix(613, x.lastv as u64)), mix(k, 614 + (best as u64 / 16) * 64)], 3 + ci % 12);
                let n = base.wrapping_add(r);
                let col = &mut self.cols[ci];
                for i in 0..K {
                    if cand[i] != NOV && !is_str(cand[i]) {
                        let g = lg(n.wrapping_sub(cand[i] >> 1)) as i32 * 16;
                        col.mag[i] += (g - col.mag[i]) / 8;
                    }
                }
                col.lastmag = lg(r) as u32;
                return vnum(n);
            }
        }
        if self.cols[ci].sp == Sp::Tail {
            // "...-1791248624852-0-145500511": a known head and a counter
            let (h, n) = if C::DEC { (Vec::new(), 0) } else { split_tail(vin).map_or((vin.to_vec(), -1), |(h, n)| (h.to_vec(), n)) };
            let hv = vstr(self.strs.peek(&h));
            let mut hid = NOV;
            for r in 0..self.heads.len().min(12) {
                let g = self.heads[r];
                if self.cm.bit((g == hv) as u32, &[mix(r as u64, 631), mix(g as u64, 632), mix(g as u64, mix(633, self.heads[0] as u64)), mix(g as u64, mix(634, x.lastv as u64))], 0, 14020 + r, 14033) == 1 {
                    hid = g;
                    self.heads.remove(r);
                    break;
                }
            }
            let h = if hid != NOV { self.strs.get((hid >> 1) as u32).to_vec() } else { self.text(&h, cc, self.heads.first().copied(), None) };
            let hid = vstr(self.strs.id(&h));
            self.heads.insert(0, hid);
            let hk = mix(hid as u64, 0x7A12);
            let pn = self.ent.get(hk);
            let pn = if pn == NOV { 0 } else { pn >> 1 };
            let d = self.cm.num(n.wrapping_sub(pn), &[mix(cc, 621), mix(hid as u64, 622), mix(self.lh[5] as u64, 623)], 15);
            self.lh[5] = lg(d) as u32;
            let n = pn.wrapping_add(d);
            self.ent.set(hk, vnum(n));
            let mut s = h;
            if n >= 0 {
                fmt(T_INT, 0, n, &mut s);
            }
            let id = vstr(self.strs.id(&s));
            return id;
        }
        let p1 = if cand[C_REF] != NOV { cand[C_REF] } else { cand[C_ENT] };
        let mut p2 = cand[C_LAST];
        if let sp @ (Sp::NextLat | Sp::NextLon) = self.cols[ci].sp {
            if sp == Sp::NextLat {
                self.next = self.ahead(x.kid);
            }
            p2 = NOV;
            if let Some(n) = self.next {
                let mut t = Vec::with_capacity(8);
                traj::put_dec2(&mut t, if sp == Sp::NextLat { n.0 } else { n.1 });
                p2 = vstr(self.strs.id(&t));
            }
        }
        let s = self.text(vin, cc, Some(p1), Some(p2));
        vstr(self.strs.id(&s))
    }

    /// Random identifiers: a recently used one (several messages often share one), or 122 raw bits.
    fn uuid(&mut self, ci: usize, vin: &[u8], x: &Ctx, out: &mut Vec<u8>) -> i64 {
        let cc = mix(ci as u64 + 1000, x.lastv as u64);
        let u = if C::DEC { None } else { parse_uuid(vin).map(u128::from_be_bytes) };
        let list = self.uuids.entry(ci as u32).or_default();
        let n = list.len();
        let pos = u.and_then(|u| list.iter().rev().position(|&w| w == u));
        let hist = self.cols[ci].hist;
        let mut got = None;
        if self.cm.bit(pos.is_some() as u32, &[mix(cc, 701), mix(cc, 702 + (hist as u64 & 15) * 8), mix(cc, 703 + (hist as u64 & 255) * 8)], 0, 14010, 14011) == 1 {
            let lr = self.cols[ci].lastmag as u64;
            let r = self.cm.num(pos.unwrap_or(0) as i64, &[mix(cc, 704), mix(cc, 705 + lr * 8), mix(cc, 706 + (hist as u64 & 3) * 8), mix(ci as u64, 707 + (n.min(40) as u64) * 8)], 42) as usize;
            self.cols[ci].lastmag = lg(r as i64) as u32;
            got = Some(list.remove(n - 1 - r.min(n - 1)));
        }
        self.cols[ci].hist = hist << 1 | got.is_none() as u32;
        let u = match got {
            Some(u) => Some(u),
            None => {
                let ok = u.map_or(false, |x| x >> 76 & 15 == 4 && x >> 62 & 3 == 2);
                if self.cm.bit(ok as u32, &[mix(cc, 708)], 0, 14012, 14013) == 1 {
                    let x = u.unwrap_or(0);
                    let a = self.cm.raw((x >> 80) as u64, 48);
                    let b = self.cm.raw((x >> 64) as u64 & 0xfff, 12);
                    let c = self.cm.raw(x as u64 & ((1 << 62) - 1), 62);
                    Some((a as u128) << 80 | 4u128 << 76 | (b as u128) << 64 | 2u128 << 62 | c as u128)
                } else {
                    None
                }
            }
        };
        match u {
            Some(u) => {
                if C::DEC {
                    fmt_uuid(&u.to_be_bytes(), out);
                }
                let list = self.uuids.get_mut(&(ci as u32)).unwrap();
                if list.len() >= 512 {
                    list.remove(0);
                }
                list.push(u);
            }
            None => {
                let s = self.text(vin, cc, None, None);
                if C::DEC {
                    out.extend_from_slice(&s);
                }
            }
        }
        NOV
    }

    // ---------- route traversal ----------

    /// One name of a list. `r` and `q` are aligned older lists; END closes the list.
    fn name(&mut self, which: u64, wb: Option<&[u8]>, arrs: L, r: &mut Al, q: &mut Al, n1: u32, n2: u32, extra: u32) -> u32 {
        let w = wb.map_or(END, |b| self.strs.peek(b));
        let get = |m: &Self, i: u32| -> u32 {
            if i == NIL {
                return NIL;
            }
            let a = match arrs {
                L::Fix => &m.fix,
                L::Sec => &m.sec,
                L::Cen => &m.cen,
                L::Air => &m.air,
            };
            a.get(i).map_or(NIL, |e| e.name)
        };
        let ca = get(self, r.p);
        let cb = get(self, q.p);
        let cc = if r.p != NIL && r.p < r.e { get(self, r.p + 1) } else { NIL };
        let list = [ca, extra, cb, cc];
        let mut tried = [NIL; 4];
        let mut nt = 0;
        let mut got = NIL;
        for (i, &g) in list.iter().enumerate() {
            if g == NIL || tried[..nt].contains(&g) {
                continue;
            }
            let agree = (g == ca) as u64 | ((g == cb) as u64) << 1 | ((g == extra) as u64) << 2 | ((ca != NIL) as u64) << 3 | ((cb != NIL) as u64) << 4 | (nt as u64) << 5 | ((g == END) as u64) << 7;
            let runs = (r.run.min(7) | q.run.min(7) << 3) as u64;
            let h = [
                mix(which, 801 + agree * 64),
                mix(which, mix(802 + agree, runs)),
                mix(mix(n1 as u64, g as u64), 803 + which),
                mix(mix(n1 as u64, g as u64), mix(804 + which, n2 as u64)),
                mix(which + (i as u64) * 16, 805 + ((self.lh[6] & 15) as u64) * 1024),
            ];
            let b = self.cm.bit((g == w) as u32, &h, 0, 14100 + (which as usize * 256 + agree as usize) % 1200, 15400 + runs as usize);
            self.lh[6] = self.lh[6] << 1 | b;
            tried[nt] = g;
            nt += 1;
            if b == 1 {
                got = g;
                break;
            }
        }
        if got == NIL {
            let e = !tried[..nt].contains(&END) && self.cm.bit((w == END) as u32, &[mix(which, 811), mix(n1 as u64, 812 + which), mix(which, 813 + (n2 == NIL) as u64)], 0, 15500, 15501) == 1;
            got = if e {
                END
            } else {
                let s = self.text(wb.unwrap_or(&[]), 310 + which, None, None);
                self.strs.id(&s)
            };
        }
        // realign the reference list
        let f = |m: &Self, a: &mut Al| {
            if a.p == NIL {
                a.j0 = NIL;
                return;
            }
            if get(m, a.p) == got {
                a.j0 = a.p;
                a.run += 1;
                a.p = if got == END { NIL } else { a.p + 1 };
                return;
            }
            a.run = 0;
            if a.e > 0 {
                if let Some(j) = (a.p + 1..a.e.min(a.p + 24)).find(|&j| get(m, j) == got) {
                    a.j0 = j;
                    a.p = j + 1;
                    return;
                }
            }
            a.j0 = NIL;
        };
        f(self, r);
        f(self, q);
        got
    }

    /// Time of an item given the times of the matched item in an older list.
    fn time(&mut self, which: u64, t: i32, t0: i32, e0: i32, e1: i32, src: u64, dt: i32) -> i32 {
        let ld = lg(dt as i64);
        let st = self.lh[7] as u64;
        let k = which | src << 8;
        let b = self.cm.bit((t == e0) as u32, &[mix(k, 901 + (st & 15) * 16), mix(k, 902 + ld * 16), mix(k, 903 + ((e0 == e1) as u64) * 16 + (st & 3) * 64), mix(k, mix(904, st & 0xff))], 0, 15510 + (which as usize * 8 + src as usize) % 64, 15580 + (st & 15) as usize);
        self.lh[7] = self.lh[7] << 1 | b;
        if b == 1 {
            return e0;
        }
        let lm = (self.lh[7] >> 16) as u64 & 31;
        let _ = lm;
        let r = self.cm.num((t - e1) as i64, &[mix(k, 911), mix(k, 912 + ld * 16), mix(k, 913 + (self.lh[1 + 0] as u64 * 0) + ((st & 3) * 16)), mix(which, 914 + ld * 16)], 16 + which as usize * 4 + (src as usize).min(3));
        let _ = t0;
        e1.wrapping_add(r as i32)
    }

    fn block(&mut self, b: Option<traj::Block>, kid: u32, od: u64, out: &mut Vec<u8>) {
        let live = |t: &Traj| self.wp.live(t.wp.s) && self.fix.live(t.fix.s) && self.sec.live(t.sec.s) && self.cen.live(t.cen.s) && self.air.live(t.air.s);
        let own = self.trajs.get(&kid).copied().filter(|t| kid != 0 && live(t));
        let old = own.or_else(|| self.od.get(&od).copied().filter(live)).unwrap_or_default();
        let osrc = if own.is_some() { 1 } else { 2 };
        let b = b.unwrap_or_default();
        let (fin, sin, cin, ain, win) = (&b.fix[..], &b.sec[..], &b.cen[..], &b.air[..], &b.wp[..]);
        let mut now = Traj::default();

        // ---- fixes
        now.fix.s = self.fix.len();
        let (mut r, mut q) = (Al::at(old.fix), Al::none());
        let (mut n1, mut n2, mut t0) = (NIL, NIL, 0i32);
        let (mut num, mut den) = (0f64, 0f64);
        let mut i = 0;
        loop {
            let c0 = self.cm.cost;
            let w = fin.get(i).map(|f| f.name);
            let (rj, qj) = (r.j0, q.j0);
            let g = self.name(1, w, L::Fix, &mut r, &mut q, n1, n2, NIL);
            self.cat[4].0 += self.cm.cost - c0;
            self.cat[4].1 += 1;
            if g == END {
                break;
            }
            let c0 = self.cm.cost;
            let tin = fin.get(i).and_then(|f| f.t);
            let has = self.cm.bit(tin.is_some() as u32, &[mix((i > 0) as u64, 921), mix((i > 0) as u64 | (g as u64) << 1, 922)], 0, 15600, 15601);
            let mut t = 0;
            if has == 1 {
                let (src, j, j0) = if r.j0 != NIL && rj != NIL { (osrc, r.j0, rj) } else if q.j0 != NIL && qj != NIL { (3, q.j0, qj) } else { (0, NIL, NIL) };
                let (e0, e1, dt);
                if src != 0 {
                    dt = self.fix[j].t - self.fix[j0].t;
                    e0 = t0 + dt;
                    e1 = if den > 0.0 { t0 + (dt as f64 * num / den + 0.5) as i32 } else { e0 };
                } else {
                    let pace = 4.8;
                    let d = match (self.fixpos.get(&n1), self.fixpos.get(&g)) {
                        (Some(a), Some(b)) => dist(a.0, a.1, b.0, b.1) * pace,
                        _ => 0.0,
                    };
                    dt = d as i32;
                    e0 = t0 + dt;
                    e1 = e0;
                }
                t = self.time(1, tin.unwrap_or(0), t0, e0, e1, src, dt);
                if src != 0 && dt > 0 && t > t0 {
                    num = num * 0.4 + (t - t0) as f64;
                    den = den * 0.4 + dt as f64;
                }
                t0 = t;
            }
            self.cat[5].0 += self.cm.cost - c0;
            self.cat[5].1 += 1;
            if C::DEC {
                traj::put_item(out, b"fix", b"elapsedTime=\"", (has == 1).then_some(t), i + 1, self.strs.get(g));
            }
            let id = self.fix.len();
            self.fix.push(Nt { name: g, t, wp: NIL });
            let h = mix(n1 as u64 | (g as u64) << 32, 31);
            if q.p == NIL || q.j0 == NIL {
                let p = self.fixm.get(h);
                if p != NIL && self.fix.live(p) {
                    q = Al { p: p + 1, j0: p, e: 0, run: 0 };
                }
            }
            self.fixm.set(h, id);
            n2 = n1;
            n1 = g;
            i += 1;
        }
        self.fix.push(Nt { name: END, t: 0, wp: NIL });
        now.fix.e = self.fix.len();

        // ---- waypoints
        now.wp.s = self.wp.len();
        let (fs, fe) = (now.fix.s, now.fix.e - 1);
        let mut k = fs; // next fix not reached yet
        let mut r = Al::at(old.wp);
        let mut q = Al::none();
        let (mut p1, mut p2) = ((ENDP, 0), (ENDP, 0));
        let mut t0 = 0i32;
        let (mut num, mut den) = (0f64, 0f64);
        let mut anchor = (NIL, NIL, NIL); // (fix, waypoint of that fix in r's list, in q's list)
        let mut i = 0;
        let mut ph = 0u64;
        loop {
            let c0 = self.cm.cost;
            let w = win.get(i).map_or((ENDP, 0), |w| (w.1, w.2));
            let at = |m: &Self, j: u32| if j == NIL { None } else { m.wp.get(j).map(|w| (w.a, w.o)) };
            let nf = if k < fe { self.fix[k].name } else { NIL };
            let fp = if nf != NIL { self.fixpos.get(&nf).copied() } else { None };
            let ca = at(self, r.p);
            let cb = at(self, q.p);
            let cn = if r.p != NIL && r.p < r.e { at(self, r.p + 1) } else { None };
            let mut tried = [(0, 0); 4];
            let mut nt = 0;
            let mut got = None;
            for (z, g) in [ca, cb, fp, cn].into_iter().enumerate() {
                let Some(g) = g else { continue };
                if tried[..nt].contains(&g) {
                    continue;
                }
                let agree = (ca == Some(g)) as u64 | ((cb == Some(g)) as u64) << 1 | ((fp == Some(g)) as u64) << 2 | (ca.is_some() as u64) << 3 | (cb.is_some() as u64) << 4 | ((g.0 == ENDP) as u64) << 5 | ((k >= fe) as u64) << 6;
                let runs = (r.run.min(7) | q.run.min(7) << 3) as u64;
                let hg = mix(g.0 as u64, g.1 as u64);
                let h = [
                    mix(agree, 1001 + nt as u64 * 8 + (osrc << 8)),
                    mix(runs | agree << 8, 1002 + nt as u64 * 8),
                    mix(mix(p1.0 as u64, p1.1 as u64), mix(hg, 1003)),
                    mix(agree | (z as u64) << 8, 1004 + (ph & 15) * 16),
                    mix(mix(p1.0 as u64, p1.1 as u64), mix(hg, 1005 + nf as u64)),
                ];
                let b = self.cm.bit((g == w) as u32, &h, 0, 15700 + (agree as usize + nt * 128), 16100 + (ph & 15) as usize);
                ph = ph << 1 | b as u64;
                tried[nt] = g;
                nt += 1;
                if b == 1 {
                    got = Some(g);
                    break;
                }
            }
            let g = got.unwrap_or_else(|| {
                let e = !tried[..nt].iter().any(|t| t.0 == ENDP) && self.cm.bit((w.0 == ENDP) as u32, &[mix((k >= fe) as u64, 1011), mix((nf == NIL) as u64 | (n1 as u64) << 1, 1012)], 0, 16120, 16121) == 1;
                if e {
                    return (ENDP, 0);
                }
                // somewhere on the way to the next known point
                let far = fp.or(ca.filter(|c| c.0 != ENDP)).or(cb.filter(|c| c.0 != ENDP));
                let base = if p1.0 == ENDP { far.unwrap_or((3900, -9500)) } else { p1 };
                let (da, dn) = far.map_or((p1.0.wrapping_sub(p2.0), p1.1.wrapping_sub(p2.1)), |f| (f.0 - base.0, f.1 - base.1));
                let (da, dn) = if p1.0 == ENDP || (far.is_none() && p2.0 == ENDP) { (0, 0) } else { (da, dn) };
                let src = far.is_some() as u64 | ((p1.0 == ENDP) as u64) << 1;
                // the longer axis first, then the other one from the slope
                let lon = dn.abs() > da.abs();
                let (m1, m2) = if lon { (dn, da) } else { (da, dn) };
                let (v1, v2) = if lon { (w.1.wrapping_sub(base.1), w.0.wrapping_sub(base.0)) } else { (w.0.wrapping_sub(base.0), w.1.wrapping_sub(base.1)) };
                let s = if m1 < 0 { -1 } else { 1 };
                let k1 = src | lg(m1 as i64) << 4;
                let r1 = self.cm.num((v1 * s) as i64, &[mix(k1, 1021), mix(src, 1022), mix(k1, 1023 + (ph & 3) * 16)], 40) as i32 * s;
                // the great circle from the previous point (routes bend between fixes)
                let a0 = base;
                let big = far.is_some() && p1.0 != ENDP && fp.is_some() && (if lon { (fp.unwrap().1 - a0.1).abs() < 9000 } else { true }) && fp != Some(a0);
                let ex = if big {
                    let b = fp.unwrap();
                    if lon { self.geo.lat_at(a0, b, base.1 + r1) - base.0 } else { self.geo.lon_at(a0, b, base.0 + r1) - base.1 }
                } else if m1 != 0 { let e = r1 as f64 * m2 as f64 / m1 as f64; if e < 0.0 { (e - 0.5) as i32 } else { (e + 0.5) as i32 } } else { 0 };
                let k2 = src | lg(r1 as i64) << 4;
                let r2 = ex.wrapping_add(self.cm.num(v2.wrapping_sub(ex) as i64, &[mix(k2, 1024), mix(src, 1025), mix(k2, 1026 + lg(m1 as i64) * 16)], 41) as i32);
                if lon {
                    (base.0.wrapping_add(r2), base.1.wrapping_add(r1))
                } else {
                    (base.0.wrapping_add(r1), base.1.wrapping_add(r2))
                }
            });
            self.cat[6].0 += self.cm.cost - c0;
            self.cat[6].1 += 1;
            // realign
            let (rj, qj) = (r.j0, q.j0);
            for a in [&mut r, &mut q] {
                if a.p == NIL {
                    a.j0 = NIL;
                } else if at(self, a.p) == Some(g) {
                    a.j0 = a.p;
                    a.run += 1;
                    a.p = if g.0 == ENDP { NIL } else { a.p + 1 };
                } else {
                    a.run = 0;
                    a.j0 = NIL;
                    if a.e > 0 {
                        if let Some(j) = (a.p + 1..a.e.min(a.p + 40)).find(|&j| at(self, j) == Some(g)) {
                            a.j0 = j;
                            a.p = j + 1;
                        }
                    }
                }
            }
            if g.0 == ENDP {
                break;
            }
            // ---- time
            let c0 = self.cm.cost;
            let tin = win.get(i).and_then(|w| w.0);
            let has = self.cm.bit(tin.is_some() as u32, &[mix((i > 0) as u64, 931)], 0, 15602, 15603);
            let mut t = 0;
            let mut isfix = false;
            if has == 1 {
                let tw = tin.unwrap_or(0);
                while k < fe && self.fix[k].t < t0 {
                    k += 1;
                }
                let nf = if k < fe { self.fix[k].name } else { NIL };
                let (src, j, j0) = if r.j0 != NIL && rj != NIL { (osrc, r.j0, rj) } else if q.j0 != NIL && qj != NIL { (3, q.j0, qj) } else { (0, NIL, NIL) };
                if nf != NIL {
                    let rf = if r.j0 != NIL { 1 + (self.wp[r.j0].fix == nf) as u64 } else { 0 };
                    let qf = if q.j0 != NIL { 1 + (self.wp[q.j0].fix == nf) as u64 } else { 0 };
                    let pf = self.fixpos.get(&nf).map_or(0, |p| 1 + (*p == g) as u64);
                    let kk = rf | qf << 2 | pf << 4 | osrc << 6;
                    let near = ((self.fix[k].t - t0) as i64).min(3) as u64;
                    let fb = self.cm.bit((tw == self.fix[k].t) as u32, &[mix(kk, 941), mix(kk | near << 8, 942), mix(mix(g.0 as u64, g.1 as u64), 943 + nf as u64)], 0, 16130 + kk as usize % 250, 16129);
                    if fb == 1 {
                        isfix = true;
                        t = self.fix[k].t;
                    }
                }
                if !isfix {
                    let (mut e0, mut e1, mut dt) = (t0, t0, 0);
                    let mut sc = src;
                    if src != 0 {
                        dt = self.wp[j].t - self.wp[j0].t;
                        e0 = t0 + dt;
                        e1 = if den > 0.0 { t0 + (dt as f64 * num / den + 0.5) as i32 } else { e0 };
                    }
                    if nf != NIL {
                        // between two known times: split the interval the way the older list did
                        let tk = self.fix[k].t;
                        if anchor.0 != k {
                            anchor = (k, NIL, NIL);
                        }
                        let own = src == osrc;
                        let mut jk = if own { anchor.1 } else { anchor.2 };
                        if src != 0 && (jk == NIL || jk < j) {
                            jk = (j..j + 60).take_while(|&z| z < self.wp.len() && self.wp[z].a != ENDP).find(|&z| self.wp[z].fix == nf).unwrap_or(NIL);
                            if own {
                                anchor.1 = jk;
                            } else {
                                anchor.2 = jk;
                            }
                        }
                        if src != 0 && jk != NIL && self.wp[jk].t > self.wp[j0].t {
                            let f = dt as f64 / (self.wp[jk].t - self.wp[j0].t) as f64;
                            e1 = t0 + ((tk - t0) as f64 * f + 0.5) as i32;
                            sc += 4;
                        } else if let Some(p) = self.fixpos.get(&nf) {
                            let (a, ta) = (p1, t0);
                            let (d0, d1) = (if a.0 == ENDP { 0.0 } else { dist(a.0, a.1, g.0, g.1) }, dist(g.0, g.1, p.0, p.1));
                            if d0 + d1 > 0.0 {
                                let e = (ta + ((tk - ta) as f64 * d0 / (d0 + d1) + 0.5) as i32).max(t0);
                                if src == 0 {
                                    dt = e - t0;
                                    e0 = e;
                                    e1 = e;
                                }
                            }
                            sc += if src == 0 { 8 } else { 0 };
                        }
                    } else if src == 0 && p1.0 != ENDP {
                        dt = (dist(p1.0, p1.1, g.0, g.1) * 6.0) as i32;
                        e0 = t0 + dt;
                        e1 = e0;
                    }
                    // the scaled guess is the better one as soon as the pace differs from the old list
                    let changed = den > 0.0 && (num - den > 0.004 * den || den - num > 0.004 * den);
                    if changed || sc >= 4 {
                        e0 = e1;
                    }
                    t = self.time(2, tw, t0, e0, e1, sc, dt);
                }
                if src != 0 {
                    let dt = self.wp[j].t - self.wp[j0].t;
                    if dt > 0 && t > t0 {
                        num = num * 0.5 + (t - t0) as f64;
                        den = den * 0.5 + dt as f64;
                    }
                }
                t0 = t;
            } else if k < fe && self.fix[k].t == 0 {
                isfix = true; // the origin: first fix, first waypoint, no time on either
            }
            let mut fname = NIL;
            if isfix {
                fname = self.fix[k].name;
                self.fix[k].wp = self.wp.len();
                self.fixpos.insert(fname, g);
                k += 1;
            }
            self.cat[7].0 += self.cm.cost - c0;
            self.cat[7].1 += 1;
            if C::DEC {
                traj::put_wp(out, (has == 1).then_some(t), g.0, g.1, i + 1);
            }
            let id = self.wp.len();
            self.wp.push(Wp { a: g.0, o: g.1, t, fix: fname });
            let h = mix(mix(p1.0 as u64, p1.1 as u64), mix(g.0 as u64, g.1 as u64 ^ 0x1234));
            if q.p == NIL || q.j0 == NIL {
                let p = self.wpm.get(h);
                if p != NIL && self.wp.live(p) {
                    q = Al { p: p + 1, j0: p, e: 0, run: 0 };
                }
            }
            self.wpm.set(h, id);
            // for flights seen the first time: where others went from here towards the same fix
            while k < fe && has == 1 && self.fix[k].t < t0 {
                k += 1;
            }
            let nf = if k < fe { self.fix[k].name } else { END };
            let h = mix(mix(g.0 as u64, g.1 as u64), 0x4321 + nf as u64);
            if q.p == NIL || q.j0 == NIL {
                let p = self.wpm.get(h);
                if p != NIL && self.wp.live(p) {
                    q = Al { p: p + 1, j0: p, e: 0, run: 0 };
                }
            }
            self.wpm.set(h, id);
            p2 = p1;
            p1 = g;
            i += 1;
        }
        self.wp.push(Wp { a: ENDP, o: 0, t: 0, fix: NIL });
        now.wp.e = self.wp.len();
        let _ = p2;

        // ---- sectors: entry times are waypoint times
        let mut sl: Vec<(u32, Option<i32>)> = Vec::with_capacity(16);
        now.sec.s = self.sec.len();
        self.entries(3, sin, L::Sec, old.sec, now.wp, osrc, &mut sl, &[]);
        now.sec.e = self.sec.len();
        // ---- centers: follow from the sectors
        let mut cl: Vec<(u32, Option<i32>)> = Vec::with_capacity(8);
        now.cen.s = self.cen.len();
        self.entries(4, cin, L::Cen, old.cen, now.wp, osrc, &mut cl, &sl);
        now.cen.e = self.cen.len();
        // ---- airways
        let c0 = self.cm.cost;
        now.air.s = self.air.len();
        let (mut r, mut q) = (Al::at(old.air), Al::none());
        let (mut n1, mut n2) = (NIL, NIL);
        let mut i = 0;
        loop {
            let w = ain.get(i).map(|f| f.name);
            let g = self.name(5, w, L::Air, &mut r, &mut q, n1, n2, NIL);
            if g == END {
                break;
            }
            if C::DEC {
                traj::put_item(out, b"airway", b"", None, i + 1, self.strs.get(g));
            }
            let id = self.air.len();
            self.air.push(Nt { name: g, t: 0, wp: NIL });
            let h = mix(n1 as u64 | (g as u64) << 32, 35);
            if q.p == NIL || q.j0 == NIL {
                let p = self.airm.get(h);
                if p != NIL && self.air.live(p) {
                    q = Al { p: p + 1, j0: p, e: 0, run: 0 };
                }
            }
            self.airm.set(h, id);
            n2 = n1;
            n1 = g;
            i += 1;
        }
        self.air.push(Nt { name: END, t: 0, wp: NIL });
        now.air.e = self.air.len();
        self.cat[8].0 += self.cm.cost - c0;
        self.cat[8].1 += i as u64;
        if C::DEC {
            for (i, &(n, t)) in cl.iter().enumerate() {
                traj::put_item(out, b"center", b"elapsedEntryTime=\"", t, i + 1, self.strs.get(n));
            }
            for (i, &(n, t)) in sl.iter().enumerate() {
                traj::put_item(out, b"sector", b"elapsedEntryTime=\"", t, i + 1, self.strs.get(n));
            }
        }
        if kid != 0 {
            self.trajs.insert(kid, now);
        }
        self.od.insert(od, now);
    }

    /// Sector or center list. `lead` is the finished sector list when coding centers.
    fn entries(&mut self, which: u64, inp: &[traj::Item], l: L, old: Rng, wr: Rng, osrc: u64, done: &mut Vec<(u32, Option<i32>)>, lead: &[(u32, Option<i32>)]) {
        let cen = which == 4;
        let (cn, ct) = if cen { (11, 12) } else { (9, 10) };
        let (mut r, mut q) = (Al::at(old), Al::none());
        let (mut n1, mut n2) = (NIL, NIL);
        let mut last = wr.s; // waypoint of the previous entry
        let mut li = 0usize;
        let mut i = 0;
        let mut t0 = 0;
        loop {
            let c0 = self.cm.cost;
            let w = inp.get(i).map(|f| f.name);
            // next sector that lies in another center
            let mut extra = NIL;
            let mut et = None;
            if cen {
                let mut j = li;
                while j < lead.len() {
                    let s = lead[j].0;
                    let c = match self.center_of.get(&s) {
                        Some(&c) => c,
                        None => {
                            let t = self.strs.get(s);
                            let t = t[..t.len().min(3)].to_vec();
                            let c = self.strs.id(&t);
                            self.center_of.insert(s, c);
                            c
                        }
                    };
                    if c != n1 {
                        extra = c;
                        et = lead[j].1;
                        break;
                    }
                    j += 1;
                }
                li = j;
                if extra == NIL {
                    extra = END;
                }
            }
            let g = self.name(which, w, l, &mut r, &mut q, n1, n2, extra);
            self.cat[cn].0 += self.cm.cost - c0;
            self.cat[cn].1 += 1;
            if g == END {
                break;
            }
            let c0 = self.cm.cost;
            let tin = inp.get(i).and_then(|f| f.t);
            let has = self.cm.bit(tin.is_some() as u32, &[mix((i > 0) as u64, 951 + which * 2), mix((i > 0) as u64 | (et.is_some() as u64) << 1 | ((g == extra) as u64) << 2, 952 + which * 2)], 0, 15604, 15605);
            let mut t = 0;
            let mut wi = NIL;
            if has == 1 {
                let tw = tin.unwrap_or(0);
                let mut ok = false;
                if g == extra {
                    if let Some(e) = et {
                        if self.cm.bit((e == tw) as u32, &[mix(1, 961)], 0, 15606, 15607) == 1 {
                            t = e;
                            ok = true;
                        }
                    }
                }
                if !ok {
                    let arr = if cen { &self.cen } else { &self.sec };
                    let pos = |a: &Al| if a.j0 != NIL { arr[a.j0].wp } else { NIL };
                    let (pr, pq) = (pos(&r), pos(&q));
                    let pt = |j: u32| if j == NIL || !self.wp.live(j) { (ENDP, 0) } else { (self.wp[j].a, self.wp[j].o) };
                    let (pr, pq) = (pt(pr), pt(pq));
                    let known = (pr.0 != ENDP) as u64 | ((pq.0 != ENDP) as u64) << 1;
                    let mut passed = 0u64;
                    let mut j = last + 1;
                    let mut found = false;
                    while j < wr.e - 1 {
                        let w = self.wp[j];
                        let p = (w.a, w.o);
                        let f = (p == pr) as u64 | ((p == pq) as u64) << 1 | ((w.fix != NIL) as u64) << 2 | known << 3 | (passed & 3) << 5 | osrc << 7;
                        let b = self.cm.bit((w.t == tw) as u32, &[mix(f, 971 + which * 8), mix(mix(p.0 as u64, p.1 as u64), mix(972, (g as u64) << 8 | f & 3)), mix(f, 973 + ((j - last).min(12) as u64) * 64 + which * 8), mix(mix(p.0 as u64, p.1 as u64), 974 + which * 8)], 0, 8192 + 1200 + (f as usize & 511), 8192 + 1800 + (j - last).min(20) as usize);
                        if b == 1 {
                            found = true;
                            break;
                        }
                        passed |= f & 3;
                        j += 1;
                    }
                    if found {
                        wi = j;
                        t = self.wp[j].t;
                    } else {
                        t = t0 + self.cm.num((tw - t0) as i64, &[mix(which, 981)], 45) as i32;
                    }
                }
                if wi == NIL {
                    wi = (last..wr.e - 1).find(|&j| self.wp[j].t == t).unwrap_or(NIL);
                }
                if wi != NIL {
                    last = wi;
                }
                t0 = t;
            }
            self.cat[ct].0 += self.cm.cost - c0;
            self.cat[ct].1 += 1;
            done.push((g, (has == 1).then_some(t)));
            let e = Nt { name: g, t, wp: wi };
            let arr = if cen { &mut self.cen } else { &mut self.sec };
            let id = arr.len();
            arr.push(e);
            if !cen {
                let h = mix(n1 as u64 | (g as u64) << 32, 33);
                if q.p == NIL || q.j0 == NIL {
                    let p = self.secm.get(h);
                    if p != NIL && arr.live(p) {
                        q = Al { p: p + 1, j0: p, e: 0, run: 0 };
                    }
                }
                self.secm.set(h, id);
            }
            n2 = n1;
            n1 = g;
            i += 1;
        }
        let arr = if cen { &mut self.cen } else { &mut self.sec };
        arr.push(Nt { name: END, t: 0, wp: NIL });
    }

    pub fn report(&self) -> String {
        let mut rows: Vec<(f64, u64, String)> = self.cols.iter().map(|c| (c.cost, c.n, c.label.clone())).collect();
        rows.extend(self.cat.iter().zip(CATS).filter(|(c, _)| c.1 > 0).map(|(c, n)| (c.0, c.1, format!("[{n}]"))));
        rows.sort_by(|a, b| b.0.partial_cmp(&a.0).unwrap());
        let tot: f64 = rows.iter().map(|r| r.0).sum();
        let mut s = format!("total {:.0} bytes, {} decisions\n", tot / 8.0, self.cm.n);
        for (c, n, l) in rows.iter().take(70) {
            s.push_str(&format!("{:9.0} {:5.1}% n{:8} {:7.2} b/v  {}\n", c / 8.0, 100.0 * c / tot, n, c / (*n).max(1) as f64, l));
        }
        s
    }
}

#[derive(Clone, Copy)]
enum L {
    Fix,
    Sec,
    Cen,
    Air,
}

struct Ctx {
    refv: i64,
    entity: u64,
    lastv: i64,
    numprev: i64,
    refprev: i64,
    stepprev: i64,
    route: u64,
    mout: u32,
    fac: i64,
    kid: u32,
    recv: i64,
    t1: u32,
}

fn attr<'a>(region: &'a [u8], key: &[u8]) -> Option<&'a [u8]> {
    let s = memmem::find(region, key)? + key.len();
    let e = memchr(b'"', &region[s..])?;
    Some(&region[s..s + e])
}

// ---------- files ----------
//
// A file is one segment: the magic, the id of its group, its position in the group, and one
// arithmetic-coded stream. Segments of a group share one model, so segment k can only be read
// after segments 0..k. A group of one is an ordinary standalone file.

pub struct Packer {
    m: Model<Enc>,
    sum: Sum,
    group: u64,
    index: u64,
    pub raw: u64,
    logical: Vec<u8>,
    scratch: Vec<u8>,
    spans: Vec<Span>,
}

impl Packer {
    pub fn new(group: u64, track: bool) -> Self {
        Packer { m: Model::new(Enc::new(), track), sum: Sum::new(), group, index: 0, raw: 0, logical: Vec::new(), scratch: Vec::new(), spans: Vec::new() }
    }

    /// Add one line, including its newline.
    pub fn line(&mut self, line: &[u8]) {
        let m = &mut self.m;
        self.raw += line.len() as u64;
        self.sum.add(line);
        m.cm.bit(1, &[mix(1, 1)], 0, 0, 0);
        let recv = parse_line(line, &mut self.logical, &mut self.scratch).and_then(|d| parse(T_INT, 0, d, &mut self.scratch));
        // token ids have 16 bits, and byte 1 stands for the separator inside new tokens
        let ok = recv.is_some() && memchr(1, &self.logical).is_none() && lex_blocks(&self.logical, &mut self.spans) && m.toks.len() + self.spans.len() < 65_000;
        m.cm.bit(ok as u32, &[mix(1, 2)], 0, 0, 1);
        if ok {
            m.line(Some(&LineIn { recv: recv.unwrap(), logical: &self.logical, spans: &self.spans }), &mut self.scratch);
        } else {
            m.cm.num(line.len() as i64, &[mix(1, 3)], 0);
            for &b in line {
                m.byte(b);
            }
        }
    }

    /// Close the current segment and return it; the next line starts the group's next one.
    pub fn segment(&mut self) -> Vec<u8> {
        let cm = &mut self.m.cm;
        cm.bit(0, &[mix(1, 1)], 0, 0, 0);
        let c = self.sum.get();
        cm.raw(c >> 32, 32);
        cm.raw(c & 0xffff_ffff, 32);
        let body = std::mem::replace(&mut cm.c, Enc::new()).finish();
        let mut out = MAGIC.to_vec();
        put_var(&mut out, self.group);
        put_var(&mut out, self.index);
        out.extend_from_slice(&body);
        self.index += 1;
        self.sum = Sum::new();
        self.raw = 0;
        out
    }

    pub fn report(&self) -> String {
        self.m.report()
    }
    pub fn clear_report(&mut self) {
        self.m.cat = [(0.0, 0); 24];
        self.m.cm.n = 0;
        for c in &mut self.m.cols {
            c.cost = 0.0;
            c.n = 0;
        }
    }
}

/// One standalone file.
pub fn compress(input: &mut dyn BufRead, out: &mut dyn Write, report: bool) -> std::io::Result<(u64, u64)> {
    let mut p = Packer::new(0, report);
    let mut line = Vec::new();
    while input.read_until(b'\n', &mut line)? > 0 {
        p.line(&line);
        line.clear();
    }
    let raw = p.raw;
    let seg = p.segment();
    if report {
        eprint!("{}", p.report());
    }
    out.write_all(&seg)?;
    out.flush()?;
    Ok((raw, seg.len() as u64))
}

fn stamp(ms: i64) -> String {
    let mut s = Vec::new();
    fmt(T_TS, 0, ms.div_euclid(1000), &mut s);
    let s = String::from_utf8(s).unwrap(); // 2026-12-21T13:30:00Z
    format!("{}{}{}-{}{}", &s[..4], &s[5..7], &s[8..10], &s[11..13], &s[14..16])
}

/// Read lines until end of input and write one segment file per `every` milliseconds of receive
/// time into `dir`. A new group starts at every multiple of `group` periods. Files appear under
/// their final name only when complete and flushed to disk; the name is printed on stdout.
pub fn stream(input: &mut dyn BufRead, dir: &std::path::Path, every: i64, group: i64, verbose: bool) -> std::io::Result<()> {
    let mut p: Option<Packer> = None;
    let (mut slot, mut line) = (i64::MIN, Vec::new());
    let close = |p: &mut Packer, slot: i64| -> std::io::Result<()> {
        let (raw, idx) = (p.raw, p.index);
        let seg = p.segment();
        // a restart inside a period must not overwrite the segment written before it
        let name = (0..)
            .map(|k| if k == 0 { format!("{}.{:02}.swimpack", stamp(slot * every), idx) } else { format!("{}-{}.{:02}.swimpack", stamp(slot * every), k, idx) })
            .find(|n| !dir.join(n).exists())
            .unwrap();
        let tmp = dir.join(format!(".{name}.tmp"));
        let mut f = std::fs::File::create(&tmp)?;
        f.write_all(&seg)?;
        f.sync_all()?;
        std::fs::rename(&tmp, dir.join(&name))?;
        println!("{name}\t{raw}\t{}", seg.len());
        std::io::stdout().flush()?;
        if verbose {
            eprintln!("== {name}: {raw} -> {} bytes\n{}", seg.len(), p.report());
            p.clear_report();
        }
        Ok(())
    };
    loop {
        line.clear();
        if input.read_until(b'\n', &mut line)? == 0 {
            break;
        }
        let ms = line.get(1..).and_then(|l| memchr(b',', l).and_then(|k| std::str::from_utf8(&l[..k]).ok()?.parse::<i64>().ok()));
        let now = ms.map_or(slot, |t| t.div_euclid(every)).max(slot);
        if now != slot {
            if let Some(q) = p.as_mut().filter(|q| q.raw > 0) {
                close(q, slot)?;
            }
            if now.div_euclid(group) != slot.div_euclid(group) {
                p = None;
            }
            slot = now;
        }
        p.get_or_insert_with(|| Packer::new(ms.unwrap_or(0) as u64, verbose)).line(&line);
    }
    if let Some(q) = p.as_mut().filter(|q| q.raw > 0) {
        close(q, slot)?;
    }
    Ok(())
}

impl<C: Coder> Model<C> {
    /// One byte of a line kept verbatim.
    fn byte(&mut self, b: u8) -> u8 {
        let n = self.hist.len();
        let at = |k: usize| if n >= k { self.hist[n - k] as u64 } else { 0 };
        let o = at(1) | at(2) << 8 | at(3) << 16;
        let h = [mix(1, 1101), mix(at(1), 1102), mix(o & 0xffff, 1103), mix(o, 1104), mix(o | at(4) << 24 | at(5) << 32, 1105)];
        let mut node = 1u32;
        for k in (0..8).rev() {
            node = node << 1 | self.cm.bit((b >> k) as u32 & 1, &h, node as u64, 16200, 16201 + k);
        }
        self.hist.push(node as u8);
        node as u8
    }
}

/// Decode the segments of one group, given in order. With `last` only the final one is written.
pub fn decompress(files: &[Vec<u8>], out: &mut dyn Write, last: bool) -> std::io::Result<()> {
    let bad = |s: &str| std::io::Error::new(std::io::ErrorKind::InvalidData, s.to_string());
    let mut m = Model::new(Dec::new(&[]), false);
    let (mut logical, mut line) = (Vec::new(), Vec::new());
    let mut group = 0;
    for (k, f) in files.iter().enumerate() {
        if !f.starts_with(MAGIC) || f.len() < 18 {
            return Err(bad("not a swimpack file"));
        }
        let mut p = 8;
        let (g, i) = (get_var(f, &mut p), get_var(f, &mut p));
        if k == 0 {
            group = g;
        }
        if g != group || i != k as u64 {
            return Err(bad(&format!("segment {i} of group {g} found where segment {k} of group {group} is needed: give all segments of a group in order")));
        }
        m.cm.c = Dec::new(&f[p..]);
        let mut sum = Sum::new();
        while m.cm.bit(0, &[mix(1, 1)], 0, 0, 0) == 1 {
            line.clear();
            if m.cm.bit(0, &[mix(1, 2)], 0, 0, 1) == 1 {
                logical.clear();
                let recv = m.line(None, &mut logical);
                line.push(b'[');
                fmt(T_INT, 0, recv, &mut line);
                line.push(b',');
                let z = memchr(0, &logical).ok_or_else(|| bad("damaged file"))?;
                line.extend_from_slice(&logical[..z]);
                line.extend_from_slice(b",\"");
                json_escape(&logical[z + 1..], &mut line);
                line.extend_from_slice(b"\"]\n");
            } else {
                for _ in 0..m.cm.num(0, &[mix(1, 3)], 0) {
                    let b = m.byte(0);
                    line.push(b);
                }
            }
            if m.cm.c.overrun() {
                return Err(bad("truncated file"));
            }
            sum.add(&line);
            if !last || k + 1 == files.len() {
                out.write_all(&line)?;
            }
        }
        let want = m.cm.raw(0, 32) << 32 | m.cm.raw(0, 32);
        if want != sum.get() {
            return Err(bad("checksum mismatch: the decoded data is not the original"));
        }
    }
    out.flush()
}
