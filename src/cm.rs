//! Context mixing: a binary arithmetic coder driven by hashed adaptive probabilities that are
//! combined by an online-trained logistic mixer.
//!
//! The model code is written once and used by both directions: every coding call takes the
//! symbol (ignored when decoding) and returns the symbol, so encoder and decoder cannot drift.
//! Only + - * / on floats is used, with a fixed summation order and tables built the same way,
//! so files decode identically on any IEEE machine (x86 or ARM).

pub trait Coder {
    const DEC: bool;
    /// `p1` is the probability of a 1 in 1/65536 units, 1..=65535.
    fn code(&mut self, bit: u32, p1: u32) -> u32;
}

pub struct Enc {
    lo: u64,
    hi: u64,
    pub out: Vec<u8>,
}

impl Enc {
    pub fn new() -> Self {
        Enc { lo: 0, hi: u64::MAX, out: Vec::new() }
    }
    pub fn finish(mut self) -> Vec<u8> {
        self.out.extend_from_slice(&self.hi.to_be_bytes());
        self.out
    }
}

#[inline(always)]
fn split(lo: u64, hi: u64, p1: u32) -> u64 {
    let r = hi - lo;
    lo + (r >> 16) * p1 as u64 + (((r & 0xffff) * p1 as u64) >> 16)
}

impl Coder for Enc {
    const DEC: bool = false;
    #[inline(always)]
    fn code(&mut self, bit: u32, p1: u32) -> u32 {
        let mid = split(self.lo, self.hi, p1);
        if bit != 0 {
            self.hi = mid;
        } else {
            self.lo = mid + 1;
        }
        while (self.lo ^ self.hi) >> 56 == 0 {
            self.out.push((self.hi >> 56) as u8);
            self.lo <<= 8;
            self.hi = self.hi << 8 | 255;
        }
        bit
    }
}

pub struct Dec<'a> {
    lo: u64,
    hi: u64,
    x: u64,
    inp: &'a [u8],
    pos: usize,
}

impl<'a> Dec<'a> {
    pub fn new(inp: &'a [u8]) -> Self {
        let mut d = Dec { lo: 0, hi: u64::MAX, x: 0, inp, pos: 0 };
        for _ in 0..8 {
            d.x = d.x << 8 | d.next();
        }
        d
    }
    #[inline]
    fn next(&mut self) -> u64 {
        let b = self.inp.get(self.pos).copied().unwrap_or(0);
        self.pos += 1;
        b as u64
    }
    /// More bytes consumed than exist: the input is truncated or damaged.
    pub fn overrun(&self) -> bool {
        self.pos > self.inp.len() + 8
    }
}

impl<'a> Coder for Dec<'a> {
    const DEC: bool = true;
    #[inline(always)]
    fn code(&mut self, _bit: u32, p1: u32) -> u32 {
        let mid = split(self.lo, self.hi, p1);
        let bit = (self.x <= mid) as u32;
        if bit != 0 {
            self.hi = mid;
        } else {
            self.lo = mid + 1;
        }
        while (self.lo ^ self.hi) >> 56 == 0 {
            self.lo <<= 8;
            self.hi = self.hi << 8 | 255;
            self.x = self.x << 8 | self.next();
        }
        bit
    }
}

// ---------- deterministic exp/ln (basic arithmetic only) ----------

fn exp(x: f64) -> f64 {
    let y = x / 1024.0;
    let mut t = 1.0;
    let mut s = 1.0;
    for k in 1..12 {
        t = t * y / k as f64;
        s += t;
    }
    for _ in 0..10 {
        s = s * s;
    }
    s
}

fn ln(x: f64) -> f64 {
    let mut y = 0.0;
    for _ in 0..60 {
        let e = exp(y);
        y += 2.0 * (x - e) / (x + e);
    }
    y
}

pub const N: usize = 8;
const P_BITS: u32 = 19;
const SQ: usize = 4096;
const LIM: f32 = 11.5;

pub const SEL: usize = 1 << 14;

pub struct Cm<C: Coder> {
    pub c: C,
    t: Vec<u32>,
    shift: u32,
    w1: Vec<[f32; N]>,
    w2: Vec<[f32; N]>,
    st: Vec<f32>,
    sq: Vec<f32>,
    conf: [f32; 64],
    rate: [i64; 64],
    apm: Vec<[u16; 33]>,
    lg: Vec<f32>,
    pub track: bool,
    pub cost: f64,
    pub n: u64,
}

#[inline(always)]
pub fn mix(a: u64, b: u64) -> u64 {
    let x = (a ^ b.wrapping_mul(0x9E37_79B9_7F4A_7C15)).wrapping_mul(0xD6E8_FEB8_6659_FD93);
    x ^ (x >> 32)
}

impl<C: Coder> Cm<C> {
    pub fn new(c: C, bits: u32, track: bool) -> Self {
        let st = (0..4096).map(|i| { let p = (i as f64 + 0.5) / 4096.0; ln(p / (1.0 - p)) as f32 }).collect();
        let sq: Vec<f32> = (0..=SQ + 1)
            .map(|i| { let x = i as f64 * (24.0 / SQ as f64) - 12.0; (1.0 / (1.0 + exp(-x))) as f32 })
            .collect();
        let mut conf = [0f32; 64];
        let mut rate = [0i64; 64];
        for n in 0..64 {
            conf[n] = if n == 0 { 0.0 } else { (n as f64 / (n as f64 + 0.6)) as f32 };
            rate[n] = (65536.0 / (n as f64 + 1.6)) as i64;
        }
        let mut row = [0u16; 33];
        for (i, r) in row.iter_mut().enumerate() {
            let x = (i as f64 - 16.0) * 0.75;
            *r = ((1.0 / (1.0 + exp(-x))) * 65535.0) as u16;
        }
        let lg = (0..4097).map(|i| (-ln((i as f64).max(0.05) / 4096.0) / ln(2.0)) as f32).collect();
        Cm {
            c,
            t: vec![1 << (P_BITS - 1) << 13; 1 << bits],
            shift: 64 - bits,
            w1: vec![[0.16; N]; SEL],
            w2: vec![[0.16; N]; SEL],
            st,
            sq,
            conf,
            rate,
            apm: vec![row; SEL],
            lg,
            track,
            cost: 0.0,
            n: 0,
        }
    }

    /// Code one binary decision. `h` are hashed contexts (at most N-1), `node` distinguishes
    /// the decisions inside one symbol, `s1`/`s2` pick the mixer weight sets.
    #[inline]
    pub fn bit(&mut self, bit: u32, h: &[u64], node: u64, s1: usize, s2: usize) -> u32 {
        let mut idx = [0usize; N];
        let mut x = [0f32; N];
        let k = h.len();
        debug_assert!(k < N);
        for i in 0..k {
            let z = (h[i].wrapping_add(node.wrapping_mul(0xA24B_AED4_963E_E407))).wrapping_mul(0x9FB2_1C65_1E98_DF25);
            let z = (z ^ (z >> 29)).wrapping_mul(0xD6E8_FEB8_6659_FD93);
            let ix = (z >> self.shift) as usize;
            let chk = (z & 127) as u32;
            let mut s = self.t[ix];
            if s & 127 != chk {
                s = 1 << (P_BITS - 1) << 13 | chk;
                self.t[ix] = s;
            }
            idx[i] = ix;
            x[i] = self.st[(s >> 20) as usize] * self.conf[(s >> 7 & 63) as usize];
        }
        x[N - 1] = 0.35;
        let (a, b) = (s1 & (SEL - 1), s2 & (SEL - 1));
        let (wa, wb) = (&self.w1[a], &self.w2[b]);
        let mut l = [0f32; N];
        for i in 0..N {
            l[i] = x[i] * (wa[i] + wb[i]);
        }
        let d = ((l[0] + l[4]) + (l[1] + l[5])) + ((l[2] + l[6]) + (l[3] + l[7]));
        let d = if d > LIM { LIM } else if d < -LIM { -LIM } else { d };
        let f = (d + 12.0) * (SQ as f32 / 24.0);
        let j = f as usize;
        let fr = f - j as f32;
        let p = self.sq[j] + (self.sq[j + 1] - self.sq[j]) * fr;
        // secondary estimation: correct the mixed probability by what happened before at this level
        let g = d * (1.0 / 0.75) + 16.0;
        let gi = (g as usize).min(31);
        let gf = g - gi as f32;
        let row = &mut self.apm[a];
        let q = (row[gi] as f32 * (1.0 - gf) + row[gi + 1] as f32 * gf) * (1.0 / 65536.0);
        let pf = p * 0.6 + q * 0.4;
        let p16 = ((pf * 65536.0) as u32).clamp(1, 65535);
        let bit = self.c.code(bit, p16);
        if self.track {
            let q = if bit != 0 { p16 } else { 65536 - p16 };
            self.cost += if q >= 61440 { (65536 - q) as f64 / 65536.0 * 1.4427 } else { self.lg[(q >> 4) as usize] as f64 };
            self.n += 1;
        }
        // learn
        let near = if gf > 0.5 { gi + 1 } else { gi };
        let tgt = if bit != 0 { 65535i32 } else { 0 };
        row[near] = (row[near] as i32 + (tgt - row[near] as i32) / 64) as u16;
        let err = (bit as f32 - p) * 0.006;
        let (wa, wb) = (&mut self.w1[a], &mut self.w2[b]);
        for i in 0..N {
            let e = err * x[i];
            wa[i] += e;
            wb[i] += e;
        }
        for i in 0..k {
            let s = self.t[idx[i]];
            let n = s >> 7 & 63;
            let p = (s >> 13) as i64;
            let tg = if bit != 0 { (1i64 << P_BITS) - 1 } else { 0 };
            let p = p + ((tg - p) * self.rate[n as usize] >> 16);
            self.t[idx[i]] = (p as u32) << 13 | (if n < 63 { n + 1 } else { n }) << 7 | s & 127;
        }
        bit
    }

    /// `nb` bits that carry no pattern (random identifiers), one half-probability each.
    pub fn raw(&mut self, v: u64, nb: u32) -> u64 {
        let mut r = 0;
        for i in (0..nb).rev() {
            r = r << 1 | self.c.code((v >> i & 1) as u32, 32768) as u64;
        }
        if self.track {
            self.cost += nb as f64;
        }
        r
    }

    /// A signed integer: magnitude class in unary, sign, then the bits below the leading one.
    pub fn num(&mut self, v: i64, h: &[u64], sel: usize) -> i64 {
        let m = v.unsigned_abs();
        let nb = 64 - m.leading_zeros();
        let mut k = 0u32;
        while k < 64 {
            if self.bit((nb > k) as u32, h, k as u64, sel * 64 + k as usize, 8192 + k as usize) == 0 {
                break;
            }
            k += 1;
        }
        if k == 0 {
            return 0;
        }
        let neg = self.bit((v < 0) as u32, h, 100 + k.min(4) as u64, sel * 64 + 63, 8192 + 64 + k as usize);
        let mut x = 1u64;
        for i in (0..k - 1).rev() {
            let b = (m >> i & 1) as u32;
            let depth = k - 2 - i;
            let node = if depth < 4 { 1000 + ((k as u64) << 8) + x } else { 200_000 + ((k as u64) << 8) + i as u64 };
            let b = if depth < 7 { self.bit(b, h, node, sel * 64 + 40 + depth as usize, 8192 + 192 + (k as usize) * 8 + depth as usize) } else { self.raw(b as u64, 1) as u32 };
            x = x << 1 | b as u64;
        }
        if neg != 0 {
            (x as i64).wrapping_neg()
        } else {
            x as i64
        }
    }
}
