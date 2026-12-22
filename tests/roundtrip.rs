//! Runs the program on made-up messages, plain and damaged, and checks every byte comes back.

use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

const BIN: &str = env!("CARGO_BIN_EXE_swimpack");

struct Rng(u64);
impl Rng {
    fn below(&mut self, n: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 >> 11) as usize % n
    }
}

fn dir(name: &str) -> PathBuf {
    let d = Path::new(env!("CARGO_TARGET_TMPDIR")).join(name);
    let _ = std::fs::remove_dir_all(&d);
    std::fs::create_dir_all(&d).unwrap();
    d
}

/// Flights that send positions and predicted routes, `step` ms apart.
fn feed(n: usize, start: i64, step: i64) -> Vec<u8> {
    let mut r = Rng(0x9E37_79B9_7F4A_7C15);
    let mut out = Vec::new();
    for k in 0..n {
        let (ms, f) = (start + k as i64 * step, r.below(40));
        let (lat, lon) = (3000 + f as i64 * 37 + k as i64 / 9, -12000 + f as i64 * 111 + k as i64 / 5);
        let sec = ms / 1000 % 60;
        let mut x = format!(
            "<?xml version=\\\"1.0\\\" encoding=\\\"UTF-8\\\"?><ds:tfmDataService><fltdOutput><fdm:fltdMessage acid=\\\"TST{f}\\\" airline=\\\"TST\\\" arrArpt=\\\"KBBB\\\" depArpt=\\\"KAAA\\\" flightRef=\\\"{}\\\" msgType=\\\"trackInformation\\\" sourceFacility=\\\"KZZ{}\\\" sourceTimeStamp=\\\"2026-01-01T00:00:{sec:02}Z\\\"><nxce:speed>{}</nxce:speed>",
            1000 + f,
            f % 5,
            400 + r.below(9)
        );
        if r.below(3) == 0 {
            x.push_str("<nxcm:flightTraversalData2>");
            for i in 1..=4 {
                x.push_str(&format!("<nxce:fix elapsedTime=\\\"{}\\\" sequenceNumber=\\\"{i}\\\">FIX{}</nxce:fix>", i * 300, f + i));
            }
            for i in 1..=4i64 {
                let (a, o) = (lat + i * 20, -(lon + i * 31));
                x.push_str(&format!("<nxce:waypoint elapsedTime=\\\"{}\\\" latitudeDecimal=\\\"{}.{:02}\\\" longitudeDecimal=\\\"-{}.{:02}\\\" sequenceNumber=\\\"{i}\\\"/>", i * 300, a / 100, a % 100, o / 100, o % 100));
            }
            x.push_str("<nxce:center elapsedEntryTime=\\\"300\\\" sequenceNumber=\\\"1\\\">ZZZ</nxce:center></nxcm:flightTraversalData2>");
        }
        x.push_str("</fdm:fltdMessage></fltdOutput></ds:tfmDataService>");
        out.extend_from_slice(format!("[{ms},{{\"TFMDataClass\":\"Flight\",\"JMSXDeliveryCount\":1,\"UUID\":\"{:08x}-0000-4000-8000-{:012x}\"}},\"{x}\"]\n", r.below(1 << 32), r.below(1 << 40)).as_bytes());
    }
    out
}

fn damage(input: &[u8], seed: u64) -> Vec<u8> {
    let mut r = Rng(seed.wrapping_mul(0x2545_F491_4F6C_DD1D) | 1);
    let bits: [&[u8]; 14] = [b"\"", b"<", b">", b"\\", b"\\u0001", b"\\u0000", b"\x01", b"\x00", b"99999999999999999999", b"<nxcm:flightTraversalData2>", b"</nxcm:flightTraversalData2>", b"\xff\xfe", b"\n", b"-0.00"];
    let mut out = Vec::new();
    for l in input.split_inclusive(|&b| b == b'\n') {
        let mut l = l.to_vec();
        if r.below(3) == 0 {
            for _ in 0..1 + r.below(4) {
                let i = r.below(l.len());
                match r.below(4) {
                    0 => l[i] = r.below(256) as u8,
                    1 => drop(l.drain(i..(i + 1 + r.below(40)).min(l.len()))),
                    2 => drop(l.splice(i..i, bits[r.below(bits.len())].iter().copied())),
                    _ => l[i..].iter_mut().filter(|b| b.is_ascii_digit()).take(60).for_each(|b| *b = b'0' + r.below(10) as u8),
                }
                if l.is_empty() {
                    break;
                }
            }
        }
        out.extend_from_slice(&l);
    }
    out
}

fn round_trip(d: &Path, input: &[u8]) -> usize {
    let (a, b, c) = (d.join("in"), d.join("packed"), d.join("out"));
    std::fs::write(&a, input).unwrap();
    assert!(Command::new(BIN).arg("c").args([&a, &b]).status().unwrap().success());
    assert!(Command::new(BIN).arg("d").args([&b, &c]).status().unwrap().success());
    assert!(std::fs::read(&c).unwrap() == input, "output differs from input");
    std::fs::metadata(&b).unwrap().len() as usize
}

#[test]
fn messages() {
    let input = feed(4000, 1_767_225_600_000, 100);
    let n = round_trip(&dir("messages"), &input);
    assert!(n * 20 < input.len(), "{} -> {n}", input.len());
}

#[test]
fn odd_input() {
    let d = dir("odd");
    for x in [&b""[..], b"\n", b"x", b"[1,{},\"\"]\n", b"[1,{},\"<a>\"]", b"\x00\xff\n\n[", b"[12345678901234,{\"a\":\"b\"},\"<a b=\\\"c\\\">d</a>\"]\n"] {
        round_trip(&d, x);
    }
}

#[test]
fn damaged_messages() {
    let (d, clean) = (dir("damaged"), feed(300, 1_767_225_600_000, 100));
    for seed in 1..=12 {
        round_trip(&d, &damage(&clean, seed));
    }
}

fn segments(d: &Path, group: &str, input: &[u8]) -> Vec<PathBuf> {
    use std::io::Write;
    let mut p = Command::new(BIN).args(["stream", "--group", group]).arg(d).stdin(Stdio::piped()).stdout(Stdio::null()).spawn().unwrap();
    p.stdin.take().unwrap().write_all(input).unwrap();
    assert!(p.wait().unwrap().success());
    let mut v: Vec<_> = std::fs::read_dir(d).unwrap().map(|e| e.unwrap().path()).collect();
    v.sort();
    v
}

#[test]
fn stream_segments() {
    let input = feed(900, 1_767_225_600_000, 6000); // 90 minutes
    let grouped = segments(&dir("grouped"), "12", &input);
    assert_eq!(grouped.len(), 3);
    let out = Command::new(BIN).arg("d").args(&grouped).arg("-").output().unwrap();
    assert!(out.status.success() && out.stdout == input);
    assert!(!Command::new(BIN).arg("d").arg(&grouped[1]).arg("-").output().unwrap().status.success(), "a later segment needs the earlier ones");

    let mut all = Vec::new();
    for s in segments(&dir("alone"), "1", &input) {
        let out = Command::new(BIN).arg("d").arg(&s).arg("-").output().unwrap();
        assert!(out.status.success());
        all.extend(out.stdout);
    }
    assert!(all == input);
}

#[test]
fn damaged_file_is_reported() {
    let d = dir("broken");
    round_trip(&d, &feed(500, 1_767_225_600_000, 100));
    let mut b = std::fs::read(d.join("packed")).unwrap();
    let mid = b.len() / 2;
    b[mid] ^= 0x40;
    std::fs::write(d.join("bad"), &b).unwrap();
    let r = Command::new("timeout").arg("60").arg(BIN).arg("d").arg(d.join("bad")).arg("-").output().unwrap();
    assert!(!r.status.success());
}
