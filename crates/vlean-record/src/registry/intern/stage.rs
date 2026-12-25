//! Records on their way from the recording threads to the final file. Handles
//! stand for IDs until all units are known, so a record is written here once
//! by each unit that looked like its first user at the time.
//!
//! A segment belongs to one unit. Large units have several, so that later
//! passes can divide them between threads.
use super::super::index::{release, unnamed_file};
use eyre::{ensure, eyre, OptionExt, Result, WrapErr};
use std::{
    fs::File,
    os::unix::fs::FileExt,
    path::Path,
    sync::{
        atomic::{AtomicU64, Ordering},
        Mutex,
    },
};

/// Bytes that a thread collects before writing.
const BUFFER: usize = 1 << 22;

pub fn varint(out: &mut Vec<u8>, mut value: u64) {
    while value >= 0x80 {
        out.push(value as u8 | 0x80);
        value >>= 7;
    }
    out.push(value as u8);
}

pub fn parse(bytes: &mut &[u8]) -> Result<u64> {
    let mut value = 0;
    for shift in (0..64).step_by(7) {
        let (&byte, rest) = bytes.split_first().ok_or_eyre("truncated scratch file")?;
        *bytes = rest;
        value |= u64::from(byte & 0x7f) << shift;
        if byte < 0x80 {
            return Ok(value);
        }
    }
    eyre::bail!("invalid integer in scratch file")
}

/// The difference to the previous value, small for neighbours in either
/// direction.
pub fn delta(out: &mut Vec<u8>, last: &mut u64, value: u64) {
    let d = value.wrapping_sub(*last) as i64;
    varint(out, ((d << 1) ^ (d >> 63)) as u64);
    *last = value;
}

pub fn parse_delta(bytes: &mut &[u8], last: &mut u64) -> Result<u64> {
    let d = parse(bytes)?;
    *last = last.wrapping_add((d >> 1) ^ (d & 1).wrapping_neg());
    Ok(*last)
}

/// In the order in which the segments of a unit are used.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Part {
    /// Everything about the unit itself except its nodes.
    Unit,
    /// Some of its nodes, in recorded order.
    Nodes,
    /// Records that the unit may be the first to use.
    Records,
    /// The same for lists, which are numbered on their own.
    Lists,
}

#[derive(Clone, Copy, Debug)]
pub struct Segment {
    pub unit: u64,
    pub part: Part,
    /// Position in the unit of the first record or node.
    pub first: u64,
    at: u64,
    /// The size of the head, which describes the body.
    head: usize,
    body: usize,
    region: usize,
}

impl Segment {
    pub fn len(&self) -> usize {
        self.head + self.body
    }
}

/// Bytes written at once. Their space is free when all segments were used.
struct Region {
    start: u64,
    end: u64,
    left: AtomicU64,
}

#[derive(Default)]
struct Written {
    segments: Vec<Segment>,
    regions: Vec<Region>,
    end: u64,
}

pub struct Stage {
    file: File,
    written: Mutex<Written>,
}

impl Stage {
    pub fn new(dir: &Path) -> Result<Self> {
        Ok(Self {
            file: unnamed_file(dir)?,
            written: Mutex::default(),
        })
    }

    /// All segments in final order.
    pub fn close(self) -> Result<Staged> {
        let mut written = self
            .written
            .into_inner()
            .map_err(|_| eyre!("another registry worker panicked"))?;
        written
            .segments
            .sort_unstable_by_key(|s| (s.unit, s.part, s.first));
        Ok(Staged {
            file: self.file,
            segments: written.segments,
            regions: written.regions,
            bytes: written.end,
        })
    }
}

/// One thread's segments that are not written yet.
#[derive(Default)]
pub struct Buffer {
    bytes: Vec<u8>,
    segments: Vec<Segment>,
}

impl Buffer {
    /// Take over the contents of `head` and `body`.
    pub fn add(
        &mut self,
        stage: &Stage,
        (unit, part, first): (u64, Part, u64),
        head: &mut Vec<u8>,
        body: &mut Vec<u8>,
    ) -> Result<()> {
        self.segments.push(Segment {
            unit,
            part,
            first,
            at: self.bytes.len() as u64,
            head: head.len(),
            body: body.len(),
            region: 0,
        });
        self.bytes.append(head);
        self.bytes.append(body);
        if self.bytes.len() >= BUFFER {
            self.flush(stage)?;
        }
        Ok(())
    }

    pub fn flush(&mut self, stage: &Stage) -> Result<()> {
        if self.segments.is_empty() {
            return Ok(());
        }
        let len = self.bytes.len() as u64;
        let mut written = stage
            .written
            .lock()
            .map_err(|_| eyre!("another registry worker panicked"))?;
        let start = written.end;
        written.end += len;
        let region = written.regions.len();
        written.regions.push(Region {
            start,
            end: start + len,
            left: AtomicU64::new(len),
        });
        written
            .segments
            .extend(self.segments.drain(..).map(|segment| Segment {
                at: start + segment.at,
                region,
                ..segment
            }));
        drop(written);
        // A failure here ends the export, so nothing reads the gap.
        stage
            .file
            .write_all_at(&self.bytes, start)
            .wrap_err("cannot write the scratch file")?;
        self.bytes.clear();
        self.bytes.shrink_to(2 * BUFFER);
        Ok(())
    }
}

/// The segments of all threads.
pub struct Staged {
    file: File,
    pub segments: Vec<Segment>,
    regions: Vec<Region>,
    pub bytes: u64,
}

impl Staged {
    /// The number of units, which must be the first ones without gaps.
    pub fn units(&self) -> Result<u64> {
        let mut count = 0;
        for segment in &self.segments {
            if segment.part == Part::Unit {
                ensure!(
                    segment.unit == count,
                    "unit {count} is missing or unit {} was added twice",
                    segment.unit
                );
                count += 1;
            }
            // The unit's own part comes first.
            ensure!(segment.unit + 1 == count, "unit {count} is incomplete");
        }
        Ok(count)
    }

    pub fn head<'a>(&self, segment: &Segment, buffer: &'a mut Vec<u8>) -> Result<&'a [u8]> {
        buffer.resize(segment.head, 0);
        self.file.read_exact_at(buffer, segment.at)?;
        Ok(buffer)
    }

    /// Head and body.
    pub fn read<'a>(
        &self,
        segment: &Segment,
        buffer: &'a mut Vec<u8>,
    ) -> Result<(&'a [u8], &'a [u8])> {
        buffer.resize(segment.len(), 0);
        self.file.read_exact_at(buffer, segment.at)?;
        Ok(buffer.split_at(segment.head))
    }

    /// Give back the space of a segment that is not needed any more, once that
    /// holds for its whole region. Scratch and output together then stay close
    /// to the size of the larger one.
    pub fn release(&self, segment: &Segment) {
        let region = &self.regions[segment.region];
        let len = segment.len() as u64;
        if region.left.fetch_sub(len, Ordering::Relaxed) == len {
            release(&self.file, region.start, region.end);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn integers_round_trip() -> Result<()> {
        let mut bytes = Vec::new();
        let values = [0, 1, 127, 128, 1 << 35, 5, u64::MAX, 0, 1 << 63];
        let mut last = 0;
        for value in values {
            varint(&mut bytes, value);
            delta(&mut bytes, &mut last, value);
        }
        let mut rest = &bytes[..];
        last = 0;
        for value in values {
            assert_eq!(parse(&mut rest)?, value);
            assert_eq!(parse_delta(&mut rest, &mut last)?, value);
        }
        assert!(rest.is_empty() && parse(&mut rest).is_err());
        assert!(parse(&mut &[0xff; 11][..]).is_err());
        Ok(())
    }

    #[test]
    fn segments_return_in_unit_order() -> Result<()> {
        let stage = Stage::new(&std::env::temp_dir())?;
        let mut buffers = [Buffer::default(), Buffer::default()];
        for unit in (0..4u64).rev() {
            let buffer = &mut buffers[unit as usize % 2];
            for part in [Part::Records, Part::Unit] {
                let mut body = vec![unit as u8; BUFFER / 3];
                buffer.add(&stage, (unit, part, 0), &mut vec![7], &mut body)?;
                assert!(body.is_empty());
            }
        }
        for buffer in &mut buffers {
            buffer.flush(&stage)?;
            buffer.flush(&stage)?;
        }
        let staged = stage.close()?;
        assert_eq!(staged.units()?, 4);
        let mut bytes = Vec::new();
        for (i, segment) in staged.segments.iter().enumerate() {
            assert_eq!(segment.unit, i as u64 / 2);
            let (head, body) = staged.read(segment, &mut bytes)?;
            assert_eq!((head, body.len()), (&[7][..], BUFFER / 3));
            assert!(body.iter().all(|&b| u64::from(b) == segment.unit));
            staged.release(segment);
        }
        Ok(())
    }

    #[test]
    fn missing_and_repeated_units_are_errors() -> Result<()> {
        let units = |units: &[(u64, Part)]| -> Result<u64> {
            let stage = Stage::new(&std::env::temp_dir())?;
            let mut buffer = Buffer::default();
            for &(unit, part) in units {
                buffer.add(&stage, (unit, part, 0), &mut vec![], &mut vec![])?;
            }
            buffer.flush(&stage)?;
            stage.close()?.units()
        };
        assert_eq!(units(&[(1, Part::Unit), (0, Part::Unit)])?, 2);
        assert!(units(&[(1, Part::Unit)]).is_err());
        assert!(units(&[(0, Part::Unit), (0, Part::Unit)]).is_err());
        assert!(units(&[(0, Part::Unit), (1, Part::Records)]).is_err());
        Ok(())
    }
}
