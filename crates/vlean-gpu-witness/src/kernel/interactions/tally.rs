//! Message counts without an allocation or a second hash per message.
//!
//! Each worker counts into its own [`Tally`], which keeps the messages in flat arrays and their
//! hashes. Tallies are split by hash, so that they merge in parallel. Only the distinct messages of
//! the merged counts are allocated one by one, as the public map requires.

use std::hash::BuildHasher;

use openvm_stark_backend::{interaction::BusIndex, p3_maybe_rayon::prelude::*};
use p3_field::PrimeCharacteristicRing;
use rustc_hash::FxBuildHasher;
use vlean_hash::F;

use super::LookupCounts;

const SHARDS: usize = 1 << 6;

/// The public map takes its bucket from the low bits of the same hash. Bits 12 to 17 give a shard
/// runs of 4096 adjacent buckets, so that filling and draining the map stay within the cache.
fn shard(hash: u64) -> usize {
    (hash >> 12) as usize % SHARDS
}

struct Entry {
    hash: u64,
    start: usize,
    len: usize,
    count: F,
    bus: BusIndex,
}

#[derive(Default)]
struct Shard {
    /// One more than an index in `entries`, zero for a free slot. The length is a power of two,
    /// and the high bits of the hash, which the shard leaves free, choose the slot.
    slots: Vec<u32>,
    entries: Vec<Entry>,
    limbs: Vec<F>,
}

impl Shard {
    fn slot(&self, hash: u64) -> usize {
        (hash >> (u64::BITS - self.slots.len().ilog2())) as usize
    }

    fn message(&self, entry: &Entry) -> &[F] {
        &self.limbs[entry.start..entry.start + entry.len]
    }

    fn add(&mut self, hash: u64, bus: BusIndex, message: &[F], count: F) {
        if 2 * self.entries.len() >= self.slots.len() {
            self.grow();
        }
        let mask = self.slots.len() - 1;
        let mut slot = self.slot(hash);
        while self.slots[slot] != 0 {
            let index = self.slots[slot] as usize - 1;
            let entry = &self.entries[index];
            if entry.hash == hash && entry.bus == bus && self.message(entry) == message {
                self.entries[index].count += count;
                return;
            }
            slot = (slot + 1) & mask;
        }
        self.entries.push(Entry {
            hash,
            start: self.limbs.len(),
            len: message.len(),
            count,
            bus,
        });
        self.limbs.extend_from_slice(message);
        self.slots[slot] = u32::try_from(self.entries.len()).expect("too many lookup messages");
    }

    fn grow(&mut self) {
        let len = (2 * self.slots.len()).max(16);
        self.slots.clear();
        self.slots.resize(len, 0);
        for (i, entry) in self.entries.iter().enumerate() {
            let mut slot = self.slot(entry.hash);
            while self.slots[slot] != 0 {
                slot = (slot + 1) & (len - 1);
            }
            self.slots[slot] = i as u32 + 1;
        }
    }

    fn absorb(&mut self, other: &Self) {
        for entry in &other.entries {
            self.add(entry.hash, entry.bus, other.message(entry), entry.count);
        }
    }
}

pub(super) struct Tally(Vec<Shard>);

impl Default for Tally {
    fn default() -> Self {
        Self((0..SHARDS).map(|_| Shard::default()).collect())
    }
}

impl Tally {
    /// A message stays present when its counts sum to zero.
    pub fn add(&mut self, bus: BusIndex, message: &[F], count: F) {
        let hash = FxBuildHasher.hash_one((bus, message));
        self.0[shard(hash)].add(hash, bus, message, count);
    }
}

/// Add every tally to `counts`.
pub(super) fn add_all(tallies: Vec<Tally>, counts: &mut LookupCounts) {
    let mut shards: Vec<Vec<Shard>> = (0..SHARDS).map(|_| Vec::new()).collect();
    for tally in tallies {
        for (parts, part) in shards.iter_mut().zip(tally.0) {
            if !part.entries.is_empty() {
                parts.push(part);
            }
        }
    }
    let merged: Vec<Vec<_>> = shards
        .into_par_iter()
        .map(|mut parts| {
            let largest = (0..parts.len()).max_by_key(|&i| parts[i].entries.len());
            let mut all = largest.map_or_else(Shard::default, |i| parts.swap_remove(i));
            for part in parts {
                all.absorb(&part);
            }
            all.entries
                .iter()
                .map(|entry| ((entry.bus, all.message(entry).to_vec()), entry.count))
                .collect()
        })
        .collect();
    if counts.is_empty() {
        // The generated tables add few new messages. Leave room for them: growing the map would hash
        // every message again.
        let messages: usize = merged.iter().map(Vec::len).sum();
        counts.reserve(messages + messages / 256);
    }
    for (key, count) in merged.into_iter().flatten() {
        *counts.entry(key).or_insert(F::ZERO) += count;
    }
}
