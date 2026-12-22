//! Small helpers: varints, JSON string escaping, and typed value parsing/formatting.

pub fn put_var(v: &mut Vec<u8>, mut x: u64) {
    while x >= 0x80 {
        v.push((x as u8) | 0x80);
        x >>= 7;
    }
    v.push(x as u8);
}

#[inline]
pub fn get_var(b: &[u8], p: &mut usize) -> u64 {
    let mut x = 0u64;
    let mut s = 0;
    loop {
        let c = b[*p];
        *p += 1;
        x |= ((c & 0x7f) as u64) << s;
        if c < 0x80 {
            return x;
        }
        s += 7;
    }
}

// ---------- JSON string content <-> bytes, matching JSON.stringify ----------

/// Unescape the content of a JSON string. Returns false on anything unexpected
/// (an unescaped quote, a bad escape, a surrogate), in which case the caller keeps the line verbatim.
pub fn json_unescape(s: &[u8], out: &mut Vec<u8>) -> bool {
    let mut i = 0;
    while i < s.len() {
        match memchr::memchr2(b'\\', b'"', &s[i..]) {
            None => {
                out.extend_from_slice(&s[i..]);
                return true;
            }
            Some(k) => {
                out.extend_from_slice(&s[i..i + k]);
                i += k;
                if s[i] == b'"' || i + 1 >= s.len() {
                    return false;
                }
                let c = s[i + 1];
                i += 2;
                match c {
                    b'"' => out.push(b'"'),
                    b'\\' => out.push(b'\\'),
                    b'n' => out.push(b'\n'),
                    b'r' => out.push(b'\r'),
                    b't' => out.push(b'\t'),
                    b'b' => out.push(8),
                    b'f' => out.push(12),
                    b'u' => {
                        if i + 4 > s.len() {
                            return false;
                        }
                        let mut v = 0u32;
                        for &h in &s[i..i + 4] {
                            let d = match h {
                                b'0'..=b'9' => h - b'0',
                                b'a'..=b'f' => h - b'a' + 10,
                                _ => return false,
                            };
                            v = v * 16 + d as u32;
                        }
                        i += 4;
                        if v >= 0x20 {
                            return false; // JSON.stringify only uses \u for control characters
                        }
                        out.push(v as u8);
                    }
                    _ => return false,
                }
            }
        }
    }
    true
}

const fn esc_table() -> [u8; 256] {
    let mut t = [0u8; 256];
    let mut i = 0;
    while i < 0x20 {
        t[i] = 1;
        i += 1;
    }
    t[b'"' as usize] = 1;
    t[b'\\' as usize] = 1;
    t
}
static ESC: [u8; 256] = esc_table();

/// Escape bytes the way JSON.stringify does inside a string.
pub fn json_escape(s: &[u8], out: &mut Vec<u8>) {
    let mut start = 0;
    for (i, &c) in s.iter().enumerate() {
        if ESC[c as usize] != 0 {
            out.extend_from_slice(&s[start..i]);
            start = i + 1;
            match c {
                b'"' => out.extend_from_slice(b"\\\""),
                b'\\' => out.extend_from_slice(b"\\\\"),
                b'\n' => out.extend_from_slice(b"\\n"),
                b'\r' => out.extend_from_slice(b"\\r"),
                b'\t' => out.extend_from_slice(b"\\t"),
                8 => out.extend_from_slice(b"\\b"),
                12 => out.extend_from_slice(b"\\f"),
                _ => {
                    const H: &[u8; 16] = b"0123456789abcdef";
                    out.extend_from_slice(b"\\u00");
                    out.push(H[(c >> 4) as usize]);
                    out.push(H[(c & 15) as usize]);
                }
            }
        }
    }
    out.extend_from_slice(&s[start..]);
}

// ---------- typed values ----------

pub const T_STR: u8 = 0; // text
pub const T_INT: u8 = 1; // canonical decimal integer
pub const T_INTW: u8 = 2; // zero-padded integer of fixed width (param)
pub const T_DEC: u8 = 3; // decimal with a fixed number of fraction digits (param)
pub const T_TS: u8 = 4; // 2026-12-21T05:35:01Z
pub const T_TSMS: u8 = 9; // 2026-12-21T05:35:01.123Z

fn canon_digits(b: &[u8]) -> Option<i64> {
    if b.is_empty() || b.len() > 18 || (b.len() > 1 && b[0] == b'0') {
        return None;
    }
    let mut v = 0i64;
    for &c in b {
        if !c.is_ascii_digit() {
            return None;
        }
        v = v * 10 + (c - b'0') as i64;
    }
    Some(v)
}

fn digits(b: &[u8]) -> Option<i64> {
    let mut v = 0i64;
    for &c in b {
        if !c.is_ascii_digit() {
            return None;
        }
        v = v * 10 + (c - b'0') as i64;
    }
    Some(v)
}

fn days_from_civil(y: i64, m: i64, d: i64) -> i64 {
    let y = if m <= 2 { y - 1 } else { y };
    let era = if y >= 0 { y } else { y - 399 } / 400;
    let yoe = y - era * 400;
    let doy = (153 * (if m > 2 { m - 3 } else { m + 9 }) + 2) / 5 + d - 1;
    let doe = yoe * 365 + yoe / 4 - yoe / 100 + doy;
    era * 146097 + doe - 719468
}

fn civil_from_days(z: i64) -> (i64, i64, i64) {
    let z = z + 719468;
    let era = if z >= 0 { z } else { z - 146096 } / 146097;
    let doe = z - era * 146097;
    let yoe = (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365;
    let y = yoe + era * 400;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let d = doy - (153 * mp + 2) / 5 + 1;
    let m = if mp < 10 { mp + 3 } else { mp - 9 };
    (if m <= 2 { y + 1 } else { y }, m, d)
}

fn parse_ts(b: &[u8]) -> Option<i64> {
    if b.len() < 20 || b[4] != b'-' || b[7] != b'-' || b[10] != b'T' || b[13] != b':' || b[16] != b':' {
        return None;
    }
    let (y, mo, d) = (digits(&b[0..4])?, digits(&b[5..7])?, digits(&b[8..10])?);
    let (h, mi, s) = (digits(&b[11..13])?, digits(&b[14..16])?, digits(&b[17..19])?);
    Some(days_from_civil(y, mo, d) * 86400 + h * 3600 + mi * 60 + s)
}

fn push_num(out: &mut Vec<u8>, v: i64, width: usize) {
    let mut buf = [b'0'; 20];
    let mut i = 20;
    let mut x = v as u64;
    loop {
        i -= 1;
        buf[i] = b'0' + (x % 10) as u8;
        x /= 10;
        if x == 0 {
            break;
        }
    }
    let have = 20 - i;
    if have < width {
        i = 20 - width;
    }
    out.extend_from_slice(&buf[i..]);
}

fn fmt_ts(v: i64, out: &mut Vec<u8>) {
    let days = v.div_euclid(86400);
    let s = v.rem_euclid(86400);
    let (y, m, d) = civil_from_days(days);
    push_num(out, y, 4);
    out.push(b'-');
    push_num(out, m, 2);
    out.push(b'-');
    push_num(out, d, 2);
    out.push(b'T');
    push_num(out, s / 3600, 2);
    out.push(b':');
    push_num(out, s / 60 % 60, 2);
    out.push(b':');
    push_num(out, s % 60, 2);
}

const P10: [i64; 10] = [1, 10, 100, 1000, 10000, 100000, 1000000, 10000000, 100000000, 1000000000];

/// Parse without checking that formatting reproduces the input; `parse` does that.
fn parse_raw(ty: u8, param: u8, b: &[u8]) -> Option<i64> {
    match ty {
        T_INT => {
            if b.first() == Some(&b'-') {
                let v = canon_digits(&b[1..])?;
                if v == 0 {
                    None
                } else {
                    Some(-v)
                }
            } else {
                canon_digits(b)
            }
        }
        T_INTW => {
            if b.len() != param as usize || b.len() > 18 {
                None
            } else {
                digits(b)
            }
        }
        T_DEC => {
            let d = param as usize;
            let neg = b.first() == Some(&b'-');
            let body = if neg { &b[1..] } else { b };
            if body.len() < d + 2 || body.len() > d + 13 {
                return None;
            }
            let dot = body.len() - d - 1;
            if body[dot] != b'.' || dot + d > 17 {
                return None;
            }
            let ip = canon_digits(&body[..dot])?;
            let fp = digits(&body[dot + 1..])?;
            let mag = ip * P10[d] + fp;
            if neg {
                if mag == 0 {
                    None
                } else {
                    Some(-mag)
                }
            } else {
                Some(mag)
            }
        }
        T_TS => {
            if b.len() == 20 && b[19] == b'Z' {
                parse_ts(b)
            } else {
                None
            }
        }
        T_TSMS => {
            if b.len() == 24 && b[19] == b'.' && b[23] == b'Z' {
                Some(parse_ts(b)? * 1000 + digits(&b[20..23])?)
            } else {
                None
            }
        }
        _ => None,
    }
}

pub fn fmt(ty: u8, param: u8, v: i64, out: &mut Vec<u8>) {
    match ty {
        T_INT => {
            if v < 0 {
                out.push(b'-');
            }
            push_num(out, v.wrapping_abs(), 1);
        }
        T_INTW => push_num(out, v, param as usize),
        T_DEC => {
            if v < 0 {
                out.push(b'-');
            }
            let m = v.wrapping_abs();
            let p = P10[param as usize];
            push_num(out, m / p, 1);
            out.push(b'.');
            push_num(out, m % p, param as usize);
        }
        T_TS => {
            fmt_ts(v, out);
            out.push(b'Z');
        }
        T_TSMS => {
            fmt_ts(v.div_euclid(1000), out);
            out.push(b'.');
            push_num(out, v.rem_euclid(1000), 3);
            out.push(b'Z');
        }
        _ => unreachable!(),
    }
}

/// Parse a value as the given type; only succeeds when formatting gives back the exact bytes.
pub fn parse(ty: u8, param: u8, b: &[u8], scratch: &mut Vec<u8>) -> Option<i64> {
    let v = parse_raw(ty, param, b)?;
    scratch.clear();
    fmt(ty, param, v, scratch);
    if scratch.as_slice() == b {
        Some(v)
    } else {
        None
    }
}

/// Guess (type, param) for one value; used on a sample to pick a container's type.
pub fn guess(b: &[u8]) -> Option<(u8, u8)> {
    let mut s = Vec::new();
    if parse(T_TS, 0, b, &mut s).is_some() {
        return Some((T_TS, 0));
    }
    if parse(T_TSMS, 0, b, &mut s).is_some() {
        return Some((T_TSMS, 0));
    }
    if parse(T_INT, 0, b, &mut s).is_some() {
        return Some((T_INT, 0));
    }
    if b.len() <= 18 && !b.is_empty() && b.iter().all(|c| c.is_ascii_digit()) {
        return Some((T_INTW, b.len() as u8));
    }
    if let Some(dot) = memchr::memchr(b'.', b) {
        let d = b.len() - dot - 1;
        if (1..=9).contains(&d) && parse(T_DEC, d as u8, b, &mut s).is_some() {
            return Some((T_DEC, d as u8));
        }
    }
    None
}

pub fn parse_uuid(b: &[u8]) -> Option<[u8; 16]> {
    if b.len() != 36 {
        return None;
    }
    let mut out = [0u8; 16];
    let mut k = 0;
    let mut i = 0;
    while i < 36 {
        if i == 8 || i == 13 || i == 18 || i == 23 {
            if b[i] != b'-' {
                return None;
            }
            i += 1;
            continue;
        }
        let h = |c: u8| match c {
            b'0'..=b'9' => Some(c - b'0'),
            b'a'..=b'f' => Some(c - b'a' + 10),
            _ => None,
        };
        out[k] = h(b[i])? << 4 | h(b[i + 1])?;
        k += 1;
        i += 2;
    }
    Some(out)
}

pub fn fmt_uuid(u: &[u8], out: &mut Vec<u8>) {
    const H: &[u8; 16] = b"0123456789abcdef";
    for (k, &c) in u.iter().enumerate() {
        if k == 4 || k == 6 || k == 8 || k == 10 {
            out.push(b'-');
        }
        out.push(H[(c >> 4) as usize]);
        out.push(H[(c & 15) as usize]);
    }
}

/// Split a value into a text head and a canonical trailing integer.
pub fn split_tail(b: &[u8]) -> Option<(&[u8], i64)> {
    let mut i = b.len();
    while i > 0 && b[i - 1].is_ascii_digit() && b.len() - i < 18 {
        i -= 1;
    }
    if i == b.len() {
        return None;
    }
    while b.len() - i > 1 && b[i] == b'0' {
        i += 1;
    }
    Some((&b[..i], canon_digits(&b[i..])?))
}
