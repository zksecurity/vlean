//! Ordered parallel decoding of an export stream.
use crate::{parse_line, Record, Validation};
use std::{
    io::Read,
    num::NonZeroUsize,
    sync::{
        mpsc::{sync_channel, Receiver},
        Arc,
    },
    thread,
};

/// Text handed to one decoder at a time. A longer row travels alone.
const CHUNK: usize = 1 << 20;
/// Chunks waiting at each decoder, before and after decoding. This bounds the text and records
/// in memory when a consumer is slower than the input.
const QUEUE: usize = 2;
const MAX_DECODERS: usize = 8;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RecordError {
    pub line: u64,
    pub cause: String,
}
impl RecordError {
    pub fn new(line: u64, cause: impl Into<String>) -> Self {
        Self {
            line,
            cause: cause.into(),
        }
    }
}
impl std::fmt::Display for RecordError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "line {}: {}", self.line, self.cause)
    }
}
impl std::error::Error for RecordError {}

/// Consecutive rows of the export.
#[derive(Debug, Default)]
pub struct Batch {
    pub records: Vec<Record>,
    /// Input lines read, including blank ones and the line of `error`.
    lines: u64,
    /// Offsets of the blank lines among them, in order.
    blank: Vec<u64>,
    /// The error after the last record. It ends the stream.
    error: Option<String>,
}

impl Batch {
    /// Validate the records and pass each to `accept` with the canonical positions of its
    /// recursors. `lines` counts the input lines before the batch and is advanced past it.
    pub fn validate(
        &self,
        validation: &mut Validation,
        lines: &mut u64,
        mut accept: impl FnMut(&Record, Vec<usize>),
    ) -> Result<(), RecordError> {
        for (i, record) in self.records.iter().enumerate() {
            match validation.observe(record) {
                Ok(recursors) => accept(record, recursors),
                Err(cause) => return Err(RecordError::new(*lines + self.line(i) + 1, cause)),
            }
        }
        *lines += self.lines;
        match &self.error {
            Some(cause) => Err(RecordError::new(*lines, cause.clone())),
            None => Ok(()),
        }
    }

    /// The offset in this batch of the line that holds record `index`, counted from zero.
    fn line(&self, index: usize) -> u64 {
        let mut line = index as u64;
        for &blank in &self.blank {
            if blank > line {
                break;
            }
            line += 1;
        }
        line
    }
}

/// Batches in input order.
pub struct Batches {
    decoders: Vec<Receiver<Batch>>,
    next: usize,
}
impl Iterator for Batches {
    type Item = Batch;
    fn next(&mut self) -> Option<Batch> {
        let batch = self.decoders[self.next].recv().ok()?;
        self.next = (self.next + 1) % self.decoders.len();
        Some(batch)
    }
}

struct Chunk {
    text: Arc<Vec<u8>>,
    /// A read failure after this text.
    error: Option<String>,
}

/// Decode `reader` on several threads. `consume` receives the batches in input order on its own
/// thread, and `observe` receives the raw input on another. The stream stops early when `consume`
/// returns.
pub fn stream<T: Send>(
    mut reader: impl Read,
    mut observe: impl FnMut(&[u8]) + Send,
    consume: impl FnOnce(Batches) -> T + Send,
) -> T {
    let decoders = thread::available_parallelism()
        .map_or(1, NonZeroUsize::get)
        .clamp(1, MAX_DECODERS);
    thread::scope(|scope| {
        let mut chunks = Vec::new();
        let mut batches = Vec::new();
        for _ in 0..decoders {
            let (send, receive) = sync_channel::<Chunk>(QUEUE);
            let (decoded, batch) = sync_channel(QUEUE);
            scope.spawn(move || {
                for chunk in receive {
                    if decoded.send(decode(&chunk)).is_err() {
                        break;
                    }
                }
            });
            chunks.push(send);
            batches.push(batch);
        }
        let (raw, observed) = sync_channel::<Arc<Vec<u8>>>(QUEUE * decoders);
        scope.spawn(move || {
            for text in observed {
                observe(&text);
            }
        });
        let consumer = scope.spawn(move || {
            consume(Batches {
                decoders: batches,
                next: 0,
            })
        });

        let mut rest = Vec::new();
        for send in chunks.iter().cycle() {
            let (chunk, last) = read_chunk(&mut reader, &mut rest);
            // A closed queue means that the consumer returned.
            if raw.send(chunk.text.clone()).is_err() || send.send(chunk).is_err() || last {
                break;
            }
        }
        drop((chunks, raw));
        consumer
            .join()
            .unwrap_or_else(|panic| std::panic::resume_unwind(panic))
    })
}

/// Read complete lines, starting with the partial line left by the previous call.
fn read_chunk(reader: &mut impl Read, rest: &mut Vec<u8>) -> (Chunk, bool) {
    let mut text = Vec::with_capacity(CHUNK + rest.len());
    text.append(rest);
    loop {
        let start = text.len();
        let read = reader.by_ref().take(CHUNK as u64).read_to_end(&mut text);
        let end = text[start..]
            .iter()
            .rposition(|&b| b == b'\n')
            .map(|i| start + i + 1);
        let (last, error) = match read {
            // The line that the failure interrupts is lost.
            Err(e) => {
                text.truncate(end.unwrap_or(0));
                (true, Some(e.to_string()))
            }
            Ok(n) if n < CHUNK => (true, None),
            Ok(_) => {
                let Some(end) = end else { continue };
                rest.extend_from_slice(&text[end..]);
                text.truncate(end);
                (false, None)
            }
        };
        let text = Arc::new(text);
        return (Chunk { text, error }, last);
    }
}

fn decode(chunk: &Chunk) -> Batch {
    let mut batch = Batch {
        // Rows of a real export average about 50 bytes.
        records: Vec::with_capacity(chunk.text.len() / 40),
        ..Default::default()
    };
    // Checking the whole chunk at once is much faster than checking each line.
    let whole = std::str::from_utf8(&chunk.text).ok();
    let mut at = 0;
    while at < chunk.text.len() {
        let bytes = &chunk.text[at..];
        let len = line_length(bytes);
        let line = match whole {
            Some(text) => Ok(&text[at..at + len]),
            None => std::str::from_utf8(&bytes[..len])
                .map_err(|_| "stream did not contain valid UTF-8".to_owned()),
        };
        at += len + 1;
        batch.lines += 1;
        let record = line.and_then(|line| {
            let line = line.strip_suffix('\r').unwrap_or(line);
            if line.trim().is_empty() {
                Ok(None)
            } else {
                parse_line(line).map(Some).map_err(|e| describe(&e))
            }
        });
        match record {
            Ok(Some(record)) => batch.records.push(record),
            Ok(None) => batch.blank.push(batch.lines - 1),
            Err(cause) => {
                batch.error = Some(cause);
                return batch;
            }
        }
    }
    if let Some(cause) = &chunk.error {
        batch.lines += 1;
        batch.error = Some(cause.clone());
    }
    batch
}

/// Bytes before the next line feed. Rows are short, so this reads words instead of calling
/// a general search.
fn line_length(bytes: &[u8]) -> usize {
    const LOW: u64 = 0x0101_0101_0101_0101;
    let (words, tail) = bytes.as_chunks::<8>();
    for (i, word) in words.iter().enumerate() {
        let word = u64::from_le_bytes(*word) ^ (LOW * u64::from(b'\n'));
        let zero = word.wrapping_sub(LOW) & !word & (LOW << 7);
        if zero != 0 {
            return 8 * i + zero.trailing_zeros() as usize / 8;
        }
    }
    let len = tail.iter().position(|&b| b == b'\n').unwrap_or(tail.len());
    8 * words.len() + len
}

fn describe(error: &eyre::Report) -> String {
    let Some(json) = error.downcast_ref::<serde_json::Error>() else {
        return format!("{error:#}");
    };
    // Nested export objects are decoded from their own text, so a cause can
    // carry an inner position; the column is the one in this line.
    let detail = json.to_string();
    let reason = detail
        .split_once(" at line ")
        .map_or(detail.as_str(), |(msg, _)| msg);
    if json.line() == 0 {
        reason.to_owned()
    } else {
        format!("{reason} (column {})", json.column())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::io::{self, Cursor};

    fn read(reader: impl Read) -> (Vec<Record>, Result<u64, RecordError>, Vec<u8>) {
        let (mut records, mut raw) = (Vec::new(), Vec::new());
        let result = stream(
            reader,
            |bytes| raw.extend_from_slice(bytes),
            |batches| {
                let (mut validation, mut lines) = (Validation::default(), 0);
                for batch in batches {
                    batch.validate(&mut validation, &mut lines, |record, _| {
                        records.push(record.clone());
                    })?;
                }
                Ok(lines)
            },
        );
        (records, result, raw)
    }

    /// Enough rows for several chunks, with blank lines and one row longer than a chunk.
    fn export() -> String {
        let mut text = String::from("{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\r\n\n");
        for i in 0..120_000 {
            text.push_str(&format!("{{\"bvar\":{i},\"ie\":{i}}}\n"));
            if i % 1000 == 0 {
                text.push_str(" \n");
            }
        }
        text.push_str(&format!(
            "{{\"ie\":120000,\"strVal\":\"{}\"}}\n",
            "é".repeat(3 << 19)
        ));
        text.push_str("{\"bvar\":0,\"ie\":120001}");
        text
    }

    #[test]
    fn chunks_keep_the_order_and_the_line_numbers() {
        let text = export();
        let (records, lines, raw) = read(Cursor::new(&text));
        assert_eq!(lines, Ok(text.lines().count() as u64));
        assert_eq!(raw, text.as_bytes());
        let expected: Vec<_> = text
            .lines()
            .filter(|l| !l.trim().is_empty())
            .map(|l| parse_line(l).unwrap())
            .collect();
        assert!(records == expected);
    }

    #[test]
    fn errors_name_the_first_bad_line() {
        let text = export();
        for (at, damaged, cause) in [
            (
                5,
                "{\"bvar\":0,\"ie\":0,\"ie\":1}",
                "duplicate export field",
            ),
            (
                90_000,
                "{\"bvar\":0,\"ie\":1}",
                "duplicate expression index",
            ),
            (90_001, "{\"unknown\":1}", "unknown export record"),
            (90_002, "{\"bvar\":", "EOF"),
        ] {
            let mut lines: Vec<_> = text.split('\n').collect();
            lines[at] = damaged;
            // A later error must not win.
            lines[at + 1] = "?";
            let (_, result, _) = read(Cursor::new(lines.join("\n")));
            let error = result.unwrap_err();
            assert_eq!(error.line, at as u64 + 1);
            assert!(error.cause.contains(cause), "{error}");
        }
    }

    #[test]
    fn invalid_utf8_and_read_failures_are_errors_at_their_line() {
        let header = b"{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n";
        let text = [&header[..], b"\n{\"ie\":0,\"strVal\":\"\xff\"}\n"].concat();
        let (records, result, _) = read(Cursor::new(text));
        assert_eq!(records.len(), 1);
        assert_eq!(
            result.unwrap_err().to_string(),
            "line 3: stream did not contain valid UTF-8"
        );

        struct Broken;
        impl Read for Broken {
            fn read(&mut self, _: &mut [u8]) -> io::Result<usize> {
                Err(io::Error::other("broken pipe"))
            }
        }
        let text = [&header[..], b"{\"bvar\":0,\"ie\":0}\n{\"bvar\""].concat();
        let (records, result, _) = read(Cursor::new(text).chain(Broken));
        assert_eq!(records.len(), 2);
        assert_eq!(result.unwrap_err().to_string(), "line 3: broken pipe");
    }

    #[test]
    fn an_empty_input_has_no_batch_with_records() {
        let (records, lines, raw) = read(io::empty());
        assert!(records.is_empty() && raw.is_empty());
        assert_eq!(lines, Ok(0));
    }
}
