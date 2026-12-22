//! swimpack: a lossless compressor for archived FAA SWIM TFMS messages.
//!
//! Input: lines of `[receiveMs,{properties},"<xml...>"]`. See `model` for how they are coded.

mod cm;
mod lex;
mod model;
mod traj;
mod util;

use std::fs::File;
use std::io::{self, BufReader, BufWriter, Read, Write};
use std::path::Path;

const USAGE: &str = "usage: swimpack c [-v] IN OUT                               compress one file
       swimpack d [--last] IN... OUT                       decompress (several: all segments of one group, in order)
       swimpack stream [--minutes 30] [--group 12] [-v] DIR   lines on stdin, one .swimpack segment per period
       swimpack --version
IN and OUT of c, and OUT of d, can be - for stdin or stdout";

fn usage() -> ! {
    eprintln!("{USAGE}");
    std::process::exit(2)
}

fn open_out(p: &str) -> io::Result<Box<dyn Write>> {
    Ok(if p == "-" { Box::new(BufWriter::with_capacity(1 << 20, io::stdout())) } else { Box::new(BufWriter::with_capacity(1 << 20, File::create(p)?)) })
}

fn run() -> io::Result<()> {
    let (mut verbose, mut last, mut minutes, mut group) = (false, false, 30i64, 12i64);
    let mut rest: Vec<String> = Vec::new();
    let mut args = std::env::args().skip(1);
    while let Some(a) = args.next() {
        let mut num = || args.next().and_then(|v| v.parse::<i64>().ok()).filter(|&v| v > 0).unwrap_or_else(|| usage());
        match a.as_str() {
            "--minutes" => minutes = num(),
            "--group" => group = num(),
            "--last" => last = true,
            "-v" => verbose = true,
            "--version" => {
                println!("swimpack {}", env!("CARGO_PKG_VERSION"));
                return Ok(());
            }
            s if s.starts_with('-') && s != "-" => usage(),
            _ => rest.push(a),
        }
    }
    let rest: Vec<&str> = rest.iter().map(|s| s.as_str()).collect();
    match rest[..] {
        ["c", inp, out] => {
            let f: Box<dyn Read> = if inp == "-" { Box::new(io::stdin()) } else { Box::new(File::open(inp)?) };
            let (raw, packed) = model::compress(&mut BufReader::with_capacity(1 << 20, f), &mut *open_out(out)?, verbose)?;
            if verbose {
                eprintln!("{raw} -> {packed} bytes ({:.1}x)", raw as f64 / packed as f64);
            }
            Ok(())
        }
        ["d", ref inp @ .., out] if !inp.is_empty() => {
            let files = inp.iter().map(std::fs::read).collect::<io::Result<Vec<_>>>()?;
            model::decompress(&files, &mut *open_out(out)?, last)
        }
        ["stream", dir] => model::stream(&mut BufReader::with_capacity(1 << 20, io::stdin()), Path::new(dir), minutes * 60_000, group, verbose),
        _ => usage(),
    }
}

fn main() {
    if let Err(e) = run() {
        eprintln!("swimpack: {e}");
        std::process::exit(1);
    }
}
