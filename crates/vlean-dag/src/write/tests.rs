use super::*;
use std::path::PathBuf;

struct Temp(PathBuf);

impl Temp {
    fn new(name: &str) -> Self {
        let name = format!("vlean-dag-{name}-{}", std::process::id());
        let path = std::env::temp_dir().join(name);
        let _ = std::fs::remove_file(&path);
        Self(path)
    }
}

impl Drop for Temp {
    fn drop(&mut self) {
        let _ = std::fs::remove_file(&self.0);
    }
}

const TEXTS: u64 = 40_000;
const SHAPES: usize = 300;

fn text(i: u64) -> [u8; 3] {
    [i as u8, (i >> 8) as u8, 7]
}

fn row(shape: usize, i: u64) -> [u64; 3] {
    [i * 1000, 0, shape as u64 + i]
}

/// Texts, their bytes, and `count` rows of each shape.
fn specs(count: u64) -> Vec<TableSpec> {
    let mut specs: Vec<_> = Table::ALL
        .iter()
        .map(|table| TableSpec {
            count: 0,
            max: vec![0; table.fields().len()],
        })
        .collect();
    let spec = |count, max: &[u64]| TableSpec {
        count,
        max: max.to_vec(),
    };
    specs[Table::Texts as usize] = spec(TEXTS + 1, &[3 * TEXTS]);
    specs[Table::TextBytes as usize] = spec(3 * TEXTS, &[255]);
    specs.extend((0..SHAPES).map(|_| spec(count, &[1000 * count, 0, SHAPES as u64 + count])));
    specs
}

fn writer(temp: &Temp, count: u64) -> Result<Writer> {
    Writer::new(Writer::create(&temp.0)?, [9; 32], &specs(count))
}

#[test]
fn sections_in_any_order_give_the_serial_file() -> Result<()> {
    const ROWS: u64 = 1000;
    let [serial, parallel] = [Temp::new("serial"), Temp::new("parallel")];
    let mut out = writer(&serial, ROWS)?;
    for i in 0..TEXTS {
        out.push(Table::Texts, &[3 * i])?;
        out.push_bytes(&text(i))?;
    }
    out.push(Table::Texts, &[3 * TEXTS])?;
    for i in 0..ROWS {
        for shape in 0..SHAPES {
            out.push(TableId::Rows(shape), &row(shape, i))?;
        }
    }
    let expected = out.finish()?;

    const PARTS: u64 = 20;
    let mut out = writer(&parallel, ROWS)?;
    out.push(TableId::Rows(0), &row(0, 0))?;
    let shared = &out;
    std::thread::scope(|scope| {
        let threads: Vec<_> = (0..4)
            .map(|thread| {
                scope.spawn(move || -> Result<()> {
                    for part in (0..PARTS).rev().filter(|part| part % 4 == thread) {
                        let part_of = |n: u64| n / PARTS * part..n / PARTS * (part + 1);
                        let (texts, rows) = (part_of(TEXTS), part_of(ROWS));
                        let last = u64::from(part == PARTS - 1);
                        let mut ranges = vec![
                            (Table::Texts.into(), texts.start..texts.end + last),
                            (Table::TextBytes.into(), 3 * texts.start..3 * texts.end),
                        ];
                        ranges.extend((1..SHAPES).map(|s| (TableId::Rows(s), rows.clone())));
                        let mut section = shared.section(ranges)?;
                        for i in texts {
                            section.push(Table::Texts, &[3 * i])?;
                            section.push_bytes(&text(i))?;
                        }
                        if last == 1 {
                            section.push(Table::Texts, &[3 * TEXTS])?;
                        }
                        for i in rows {
                            for shape in 1..SHAPES {
                                section.push(TableId::Rows(shape), &row(shape, i))?;
                                assert!(section.outputs.held < HELD);
                            }
                        }
                        section.finish()?;
                    }
                    Ok(())
                })
            })
            .collect();
        threads.into_iter().try_for_each(|t| t.join().unwrap())
    })?;
    for i in 1..ROWS {
        out.push(TableId::Rows(0), &row(0, i))?;
    }
    assert!(out.claims()?.iter().all(|claims| claims.runs.len() <= 1));
    assert_eq!(out.finish()?, expected);
    assert!(std::fs::read(&serial.0)? == std::fs::read(&parallel.0)?);
    Ok(())
}

#[test]
fn buffers_of_many_tables_stay_bounded() -> Result<()> {
    let temp = Temp::new("bounded");
    let out = writer(&temp, 20_000)?;
    let mut section = out.section((0..SHAPES).map(|s| (TableId::Rows(s), 0..20_000)))?;
    let mut spills = 0;
    let mut held = 0;
    for i in 0..20_000 {
        for shape in 0..SHAPES {
            section.push(TableId::Rows(shape), &row(shape, i))?;
            let now = section.outputs.held;
            let real: usize = match i % 5000 {
                0 => section
                    .outputs
                    .tables
                    .iter()
                    .map(|t| t.buffer.capacity())
                    .sum(),
                _ => now,
            };
            assert!(now < HELD && real == now);
            spills += u64::from(now < held);
            held = now;
        }
    }
    assert!(spills > 0);
    section.finish()
}

#[test]
fn every_record_has_one_owner() -> Result<()> {
    let temp = Temp::new("owners");
    let mut out = writer(&temp, 10)?;
    let rows = TableId::Rows(0);
    let kept = out.section([(rows, 3..6)])?;
    for range in [3..6, 0..4, 5..7, 4..5, 0..10] {
        assert!(out.section([(rows, range.clone())]).is_err(), "{range:?}");
    }
    #[allow(clippy::reversed_empty_ranges)]
    for range in [9..11, 11..11, 2..1] {
        assert!(out.section([(rows, range.clone())]).is_err(), "{range:?}");
    }
    assert!(out.section([(TableId::Rows(SHAPES), 0..0)]).is_err());
    assert!(out.section([(rows, 0..1), (rows, 1..2)]).is_err());
    // Neighbors and empty ranges are free.
    out.section([(rows, 1..3), (TableId::Rows(1), 4..4)])?;
    out.section([(rows, 6..10)])?;
    drop(kept);
    assert_eq!(out.claims()?[rows.index()].runs, BTreeMap::from([(0, 10)]));
    // A table with sections has no room for serial records.
    assert!(out.push(rows, &row(0, 0)).is_err());
    Ok(())
}

#[test]
fn incomplete_or_wrong_sections_are_refused() -> Result<()> {
    let temp = Temp::new("incomplete");
    let mut specs = specs(0);
    specs[Table::Texts as usize].count = 0;
    specs[Table::TextBytes as usize].count = 0;
    specs[FIXED_TABLES].count = 2;
    specs[FIXED_TABLES].max = vec![255, 0, 255];
    let rows = TableId::Rows(0);
    let new = || {
        let _ = std::fs::remove_file(&temp.0);
        Writer::new(Writer::create(&temp.0)?, [0; 32], &specs)
    };

    let out = new()?;
    let mut section = out.section([(rows, 0..2)])?;
    assert!(section.push(rows, &[256, 0, 0]).is_err());
    assert!(section.push(rows, &[0, 1, 0]).is_err());
    assert!(section.push(rows, &[0, 0]).is_err());
    assert!(section.push(TableId::Rows(1), &[0, 0, 0]).is_err());
    assert!(section.push(TableId::Rows(SHAPES), &[0]).is_err());
    assert!(section.push_bytes(b"a").is_err());
    section.push(rows, &[1, 0, 2])?;
    assert!(section.finish().is_err());
    assert!(out.finish().is_err());

    // Filled, but dropped instead of finished.
    let out = new()?;
    let mut section = out.section([(rows, 0..2)])?;
    section.push(rows, &[1, 0, 2])?;
    section.push(rows, &[1, 0, 2])?;
    assert!(section.push(rows, &[1, 0, 2]).is_err());
    drop(section);
    assert!(out.finish().is_err());

    // Never claimed.
    assert!(new()?.finish().is_err());
    let mut out = new()?;
    out.push(rows, &[1, 0, 2])?;
    assert!(out.finish().is_err());
    Ok(())
}

#[test]
fn reading_ahead_keeps_the_order() -> Result<()> {
    let temp = Temp::new("checksum");
    let file = Writer::create(&temp.0)?;
    let len = 9 * BLOCK as usize + 123;
    let bytes: Vec<u8> = (0..len as u64)
        .map(|i| (i.wrapping_mul(0x9e37_79b9_7f4a_7c15) >> 56) as u8)
        .collect();
    file.write_all_at(&bytes, 0)?;
    let block = BLOCK as usize;
    for len in [0, 1, block, block + 1, 4 * block, 5 * block - 1, len] {
        let expected: [u8; 32] = Sha256::digest(&bytes[..len]).into();
        assert_eq!(checksum(&file, 0, len as u64)?, expected, "{len}");
    }
    // A short file is an error and does not leave a thread waiting.
    for extra in [1, 3 * BLOCK, 40 * BLOCK] {
        assert!(checksum(&file, 0, len as u64 + extra).is_err());
    }
    Ok(())
}
