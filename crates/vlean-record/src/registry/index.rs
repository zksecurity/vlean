//! Scratch index only. Equality always compares the complete encoded bytes
//! in the output file, even on a hash hit. The index is not part of the file.
use eyre::Result;
use rusqlite::{Connection, OptionalExtension};
use rustc_hash::FxHashMap;

pub(super) enum Index {
    Memory(FxHashMap<u64, u64>),
    Disk(Connection),
}

impl Index {
    pub fn new() -> Self {
        Self::Memory(FxHashMap::default())
    }

    pub fn get(&self, hash: u64) -> Result<Option<u64>> {
        match self {
            Self::Memory(map) => Ok(map.get(&hash).copied()),
            Self::Disk(db) => Ok(db
                .prepare_cached("SELECT pos FROM offsets WHERE hash=?")?
                .query_row([hash as i64], |r| r.get::<_, i64>(0).map(|p| p as u64))
                .optional()?),
        }
    }

    pub fn insert(&mut self, hash: u64, pos: u64) -> Result<()> {
        const INSERT: &str = "INSERT INTO offsets VALUES (?,?)";
        match self {
            Self::Memory(map) => {
                map.insert(hash, pos);
                if map.len() >= 1 << 23 {
                    self.spill()?;
                }
            }
            Self::Disk(db) => {
                db.prepare_cached(INSERT)?
                    .execute((hash as i64, i64::try_from(pos)?))?;
            }
        }
        Ok(())
    }

    pub(super) fn spill(&mut self) -> Result<()> {
        let Self::Memory(map) = self else {
            return Ok(());
        };
        // SQLite deletes the temporary database on close. It never has to
        // survive a crash. Only a completed registry is reusable.
        let db = Connection::open("")?;
        db.execute_batch(
            "PRAGMA journal_mode=OFF;
             PRAGMA synchronous=OFF;
             PRAGMA cache_size=-131072;
             CREATE TABLE offsets(hash INTEGER PRIMARY KEY, pos INTEGER NOT NULL);
             BEGIN;",
        )?;
        {
            let mut stmt = db.prepare("INSERT INTO offsets VALUES (?,?)")?;
            // Populate in B-tree order so the initial copy writes each
            // page once even when the map exceeds the SQLite cache.
            let mut rows: Vec<_> = std::mem::take(map)
                .into_iter()
                .map(|(hash, pos)| (hash as i64, pos))
                .collect();
            rows.sort_unstable_by_key(|&(hash, _)| hash);
            for (hash, offset) in rows {
                stmt.execute((hash, i64::try_from(offset)?))?;
            }
        }
        *self = Self::Disk(db);
        Ok(())
    }
}
