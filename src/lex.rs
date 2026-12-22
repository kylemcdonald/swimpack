//! Cuts an archived line into markup and values.
//!
//! A line is `[receiveMs,{properties},"<xml...>"]`. Lines of any other shape are left to the
//! caller, which stores them as they are.

use crate::traj;
use crate::util::{json_escape, json_unescape};
use memchr::{memchr, memchr2, memchr3, memmem};

/// Split `[recv,{props},"xml"]\n` and build props + 0x00 + unescaped xml in `logical`.
/// Returns the receive time and its digits, or None when the line must be kept verbatim.
pub fn parse_line<'a>(line: &'a [u8], logical: &mut Vec<u8>, scratch: &mut Vec<u8>) -> Option<&'a [u8]> {
    if line.len() < 12 || line[0] != b'[' || !line.ends_with(b"\"]\n") {
        return None;
    }
    let c = memchr(b',', line)?;
    let recv = &line[1..c];
    if recv.is_empty() || recv.len() > 15 || recv[0] == b'0' || !recv.iter().all(|d| d.is_ascii_digit()) {
        return None;
    }
    if line[c + 1] != b'{' {
        return None;
    }
    let (mut i, mut depth, mut in_str) = (c + 1, 0i32, false);
    let end = line.len() - 3;
    loop {
        if i >= end {
            return None;
        }
        let b = line[i];
        if in_str {
            if b == b'\\' {
                i += 1;
            } else if b == b'"' {
                in_str = false;
            }
        } else if b == b'"' {
            in_str = true;
        } else if b == b'{' {
            depth += 1;
        } else if b == b'}' {
            depth -= 1;
            if depth == 0 {
                break;
            }
        }
        i += 1;
    }
    if i + 3 > end || &line[i + 1..i + 3] != b",\"" {
        return None;
    }
    let props = &line[c + 1..i + 1];
    let xml = &line[i + 3..end];
    if memchr(0, props).is_some() {
        return None;
    }
    logical.clear();
    logical.extend_from_slice(props);
    logical.push(0);
    let x0 = logical.len();
    if !json_unescape(xml, logical) || memchr(0, &logical[x0..]).is_some() {
        return None;
    }
    scratch.clear();
    json_escape(&logical[x0..], scratch);
    if scratch.as_slice() != xml {
        return None;
    }
    Some(recv)
}

/// Find the value spans in a logical line; everything between them is markup.
fn lex(x: &[u8], vals: &mut Vec<(u32, u32)>) {
    vals.clear();
    let sep = memchr(0, x).unwrap();
    // properties: JSON object of strings and numbers
    let mut i = 0;
    while i < sep {
        let Some(k) = memmem::find(&x[i..sep], b"\":") else { break };
        let j = i + k + 2;
        if j >= sep {
            break;
        }
        if x[j] == b'"' {
            let mut e = j + 1;
            loop {
                match memchr2(b'"', b'\\', &x[e..sep]) {
                    None => {
                        e = sep;
                        break;
                    }
                    Some(q) => {
                        e += q;
                        if x[e] == b'\\' {
                            e = (e + 2).min(sep);
                        } else {
                            break;
                        }
                    }
                }
            }
            vals.push(((j + 1) as u32, e as u32));
            i = (e + 1).min(sep);
        } else if x[j].is_ascii_digit() || x[j] == b'-' {
            let mut e = j;
            while e < sep && x[e] != b',' && x[e] != b'}' {
                e += 1;
            }
            vals.push((j as u32, e as u32));
            i = e;
        } else {
            i = j;
        }
    }
    lex_xml(x, sep + 1, vals);
}

/// XML part of `lex`: attribute values and non-blank text nodes from `i` on.
fn lex_xml(x: &[u8], mut i: usize, vals: &mut Vec<(u32, u32)>) {
    let n = x.len();
    loop {
        let j = memchr(b'<', &x[i..]).map_or(n, |k| i + k);
        if j > i && !x[i..j].iter().all(|c| c.is_ascii_whitespace()) {
            vals.push((i as u32, j as u32));
        }
        if j >= n {
            break;
        }
        let special = j + 1 < n && (x[j + 1] == b'?' || x[j + 1] == b'!');
        i = j + 1;
        loop {
            match memchr3(b'"', b'\'', b'>', &x[i..]) {
                None => {
                    i = n;
                    break;
                }
                Some(k) => {
                    let p = i + k;
                    if x[p] == b'>' {
                        i = p + 1;
                        break;
                    }
                    let e = memchr(x[p], &x[p + 1..]).map_or(n, |t| p + 1 + t);
                    if !special && e < n && x[p - 1] == b'=' {
                        let mut s = p - 1;
                        while s > j && !x[s - 1].is_ascii_whitespace() {
                            s -= 1;
                        }
                        let name = &x[s..p - 1];
                        if !name.starts_with(b"xmlns") && name != b"xsi:schemaLocation" {
                            vals.push(((p + 1) as u32, e as u32));
                        }
                    }
                    i = (e + 1).min(n);
                }
            }
        }
        if i >= n {
            break;
        }
    }
}

#[derive(Clone, Copy)]
pub struct Span {
    pub s: u32,
    pub e: u32,
}

/// Like `lex`, but a canonical route traversal block becomes a single span. Returns false when
/// the line cannot be told apart from one with such a block (then it is stored verbatim).
pub fn lex_blocks(x: &[u8], out: &mut Vec<Span>) -> bool {
    out.clear();
    let mut vals = Vec::new();
    let mut from = 0;
    let sep = memchr(0, x).unwrap();
    if memmem::find(&x[..sep], traj::OPEN).is_some() {
        return false; // a traversal tag among the properties
    }
    let mut hits = memmem::find_iter(&x[..], traj::OPEN);
    loop {
        // lex up to and including the next traversal tag, then take the block whole
        let open = hits.next().map(|k| k + traj::OPEN.len());
        let end = open.unwrap_or(x.len());
        if from == 0 {
            lex(&x[..end], &mut vals);
        } else {
            lex_xml(&x[..end], from, &mut vals);
        }
        out.extend(vals.iter().map(|&(s, e)| Span { s, e }));
        vals.clear();
        let Some(o) = open else { return true };
        match traj::parse(&x[o..]) {
            Some((_, n)) => {
                out.push(Span { s: o as u32, e: (o + n) as u32 });
                from = o + n;
            }
            None => return false,
        }
    }
}
