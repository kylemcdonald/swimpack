# swimpack

A lossless compressor for archived FAA SWIM messages (the TFMS R14 flight and flow feeds). It knows the messages are XML about flights and predicts each one from what came before, which makes files four to six times smaller than the best general-purpose compressors manage.

Measured on half-hour files from a 24-hour capture of the feed. The two tables cover different half hours, so compare within a table.

Each file on its own (6 half hours, mean 1,197 MB):

| Compressor | Mean file | Ratio |
|---|---|---|
| gzip -6 | 115.9 MB | 10× |
| xz -9e | 32.1 MB | 37× |
| zstd -19 --long=31 | 28.3 MB | 42× |
| **swimpack** | **6.5 MB** | **185×** |

In six-hour groups, where each file continues from the one before (36 half hours, mean 1,251 MB):

| Compressor | Mean file | Ratio |
|---|---|---|
| gzip -6 | 120.7 MB | 10× |
| xz -9e | 33.4 MB | 37× |
| zstd -19 --long=31 | 30.1 MB | 42× |
| **swimpack stream** | **5.3 MB** | **236×** |

It uses one thread, 0.5 to 1.3 GB of memory, and about as long to decompress as to compress: roughly 30 to 50 MB/s of messages on a desktop CPU, so a busy half hour takes about a minute. Every file above restored byte for byte.

## Install

Download the static Linux x86-64 binary from [Releases](https://github.com/kylemcdonald/swimpack/releases), or build it with `cargo build --release`.

## Use

```
swimpack c IN.jsonl OUT.swimpack            # one standalone file
swimpack d OUT.swimpack BACK.jsonl
zcat raw/*.jsonl.gz | swimpack stream DIR   # one segment per 30 minutes of receive time
swimpack d DIR/20261221-*.swimpack BACK.jsonl       # all segments of one group, in order
swimpack d --last A.00.swimpack A.01.swimpack OUT   # decode both, write only the last
```

`-` stands for stdin or stdout. `-v` prints what every field costs.

`stream` takes `--minutes` (30) and `--group` (12, so a new group every six hours of UTC). With `--group 1` every segment is a standalone file.

## Input format

One delivery per line, as a JSON array of receive time in milliseconds, the JMS properties, and the XML body:

```
[1797831298152,{"JMSMessageID":"…","MessageUUID":"…"},"<?xml version=\"1.0\" …"]
```

A line that does not have this shape is stored as it is, so any input restores exactly. The gain depends on the lines being TFMS messages.

## How it works

One pass in document order, with bounded history.

1. **Markup and values are separated.** Markup is guessed from the same flight's previous message of the same kind and from the preceding markup.
2. **Each value is first compared with a few candidates**: this flight's last value of the field, what followed the previous value last time, a copy of another field in the message, the previous number plus the usual step. It is spelled out only when all of them miss.
3. **Positions come from dead reckoning**, kept separately for each reporting facility.
4. **Predicted routes have their own model.** A list of fixes, waypoints, airways, centers and sectors is aligned with this flight's last route, or with another flight that went the same way.
5. **Every remaining decision goes through context mixing**: hashed adaptive probabilities, a logistic mixer and a binary arithmetic coder. Compressor and decompressor run the same model code.

The source follows the same split: `lex.rs` (lines to values), `model.rs` (prediction and files), `traj.rs` (routes), `cm.rs` (coder and mixer), `util.rs` (typed values).

## Segments and groups

Segments of a group share one model. To read segment k you need segments 0 to k of its group, and losing one loses the rest of the group. Standalone files avoid that and are about a third larger.

Files get their final name only once they are complete and synced to disk. If `stream` stops early, the lines since the last finished segment are lost unless the writer kept them, so keep the raw lines until their segment is stored safely.

Each segment ends with a checksum of the original bytes, which the decompressor verifies.

## Limits

- Only `+ - * /` and `sqrt` are used on floating-point numbers, so files should not depend on the machine, but this has been run on x86-64 only.
- It was developed against one day of the R14 feeds. Other SWIM products will compress, but less well.

## License

MIT
