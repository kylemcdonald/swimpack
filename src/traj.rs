//! The `flightTraversalData2` block: fixes, waypoints, airways, centers and sectors of a route.
//! A strict parser turns the canonical text into a `Block`; `write` turns it back. Text that is
//! not canonical is refused and takes the generic path.

pub struct Item<'a> {
    pub t: Option<i32>,
    pub name: &'a [u8],
}

#[derive(Default)]
pub struct Block<'a> {
    pub fix: Vec<Item<'a>>,
    pub wp: Vec<(Option<i32>, i32, i32)>,
    pub air: Vec<Item<'a>>,
    pub cen: Vec<Item<'a>>,
    pub sec: Vec<Item<'a>>,
}

pub const OPEN: &[u8] = b"<nxcm:flightTraversalData2>";

struct P<'a> {
    b: &'a [u8],
    i: usize,
}

impl<'a> P<'a> {
    #[inline]
    fn lit(&mut self, s: &[u8]) -> bool {
        if self.b[self.i..].starts_with(s) {
            self.i += s.len();
            true
        } else {
            false
        }
    }
    #[inline]
    fn uint(&mut self) -> Option<i32> {
        let s = self.i;
        let mut v = 0i32;
        while let Some(d) = self.b.get(self.i).filter(|d| d.is_ascii_digit()) {
            v = v * 10 + (d - b'0') as i32;
            self.i += 1;
            if self.i - s > 8 {
                return None;
            }
        }
        if self.i == s || (self.i - s > 1 && self.b[s] == b'0') {
            None
        } else {
            Some(v)
        }
    }
    fn dec2(&mut self) -> Option<i32> {
        let neg = self.lit(b"-");
        let a = self.uint()?;
        let f = self.b.get(self.i..self.i + 3)?;
        if a > 999 || f[0] != b'.' || !f[1].is_ascii_digit() || !f[2].is_ascii_digit() {
            return None;
        }
        self.i += 3;
        let v = a * 100 + (f[1] - b'0') as i32 * 10 + (f[2] - b'0') as i32;
        if neg && v == 0 {
            return None;
        }
        Some(if neg { -v } else { v })
    }
    fn seq(&mut self, n: usize) -> Option<()> {
        (self.uint()? as usize == n).then_some(())
    }
    fn list(&mut self, open: &[u8], time: &[u8], close: &[u8], out: &mut Vec<Item<'a>>) -> Option<()> {
        while self.lit(open) {
            let t = if !time.is_empty() && self.lit(time) {
                let t = self.uint()?;
                self.lit(b"\" ").then_some(())?;
                Some(t)
            } else {
                None
            };
            self.lit(b"sequenceNumber=\"").then_some(())?;
            self.seq(out.len() + 1)?;
            self.lit(b"\">").then_some(())?;
            let e = self.i + memchr::memchr(b'<', &self.b[self.i..])?;
            let name = &self.b[self.i..e];
            if name.is_empty() || name.len() > 64 {
                return None;
            }
            self.i = e;
            self.lit(close).then_some(())?;
            out.push(Item { t, name });
        }
        Some(())
    }
}

/// Parse from just after `OPEN`; returns the block and its length in bytes.
pub fn parse(b: &[u8]) -> Option<(Block<'_>, usize)> {
    let mut p = P { b, i: 0 };
    let mut k = Block::default();
    p.list(b"<nxce:fix ", b"elapsedTime=\"", b"</nxce:fix>", &mut k.fix)?;
    while p.lit(b"<nxce:waypoint ") {
        let t = if p.lit(b"elapsedTime=\"") {
            let t = p.uint()?;
            p.lit(b"\" ").then_some(())?;
            Some(t)
        } else {
            None
        };
        p.lit(b"latitudeDecimal=\"").then_some(())?;
        let a = p.dec2()?;
        p.lit(b"\" longitudeDecimal=\"").then_some(())?;
        let o = p.dec2()?;
        p.lit(b"\" sequenceNumber=\"").then_some(())?;
        p.seq(k.wp.len() + 1)?;
        p.lit(b"\"/>").then_some(())?;
        k.wp.push((t, a, o));
    }
    p.list(b"<nxce:airway ", b"", b"</nxce:airway>", &mut k.air)?;
    p.list(b"<nxce:center ", b"elapsedEntryTime=\"", b"</nxce:center>", &mut k.cen)?;
    p.list(b"<nxce:sector ", b"elapsedEntryTime=\"", b"</nxce:sector>", &mut k.sec)?;
    if p.i == 0 || !b[p.i..].starts_with(b"</nxcm:flightTraversalData2>") {
        return None;
    }
    Some((k, p.i))
}

pub fn put_uint(out: &mut Vec<u8>, v: u32) {
    let mut buf = [0u8; 10];
    let mut i = 10;
    let mut x = v;
    loop {
        i -= 1;
        buf[i] = b'0' + (x % 10) as u8;
        x /= 10;
        if x == 0 {
            break;
        }
    }
    out.extend_from_slice(&buf[i..]);
}

pub fn put_dec2(out: &mut Vec<u8>, v: i32) {
    if v < 0 {
        out.push(b'-');
    }
    let m = v.unsigned_abs();
    put_uint(out, m / 100);
    out.extend_from_slice(&[b'.', b'0' + (m / 10 % 10) as u8, b'0' + (m % 10) as u8]);
}

pub fn put_item(out: &mut Vec<u8>, tag: &[u8], time: &[u8], t: Option<i32>, seq: usize, name: &[u8]) {
    out.extend_from_slice(b"<nxce:");
    out.extend_from_slice(tag);
    out.push(b' ');
    if let Some(t) = t {
        out.extend_from_slice(time);
        put_uint(out, t as u32);
        out.extend_from_slice(b"\" ");
    }
    out.extend_from_slice(b"sequenceNumber=\"");
    put_uint(out, seq as u32);
    out.extend_from_slice(b"\">");
    out.extend_from_slice(name);
    out.extend_from_slice(b"</nxce:");
    out.extend_from_slice(tag);
    out.push(b'>');
}

pub fn put_wp(out: &mut Vec<u8>, t: Option<i32>, a: i32, o: i32, seq: usize) {
    out.extend_from_slice(b"<nxce:waypoint ");
    if let Some(t) = t {
        out.extend_from_slice(b"elapsedTime=\"");
        put_uint(out, t as u32);
        out.extend_from_slice(b"\" ");
    }
    out.extend_from_slice(b"latitudeDecimal=\"");
    put_dec2(out, a);
    out.extend_from_slice(b"\" longitudeDecimal=\"");
    put_dec2(out, o);
    out.extend_from_slice(b"\" sequenceNumber=\"");
    put_uint(out, seq as u32);
    out.extend_from_slice(b"\"/>");
}
