//! Batch proposals from the overlap recorded in a derivation registry.
//!
//! A node identifies a rule together with the providers of its premises.
//! The union of node IDs estimates the rows needed in a proof. Large graphs
//! are sampled and some rows are specific to an admission interval. Replay
//! and trace sizing on the assembled certificate decide whether it fits.
use super::{Budget, Selection, Source, Unit, Work};
use crate::{h, Words};
use eyre::{ensure, Result, WrapErr};
use std::{
    cmp::Reverse,
    collections::{BTreeMap, BinaryHeap, HashMap, HashSet},
    path::Path,
};
use vlean_record::{members, Registry};

/// The sampled IDs of one partition fit in the planning coordinator.
const SAMPLE_LIMIT: u64 = 1 << 23;
/// Encoded bytes of the root directory and of one unit's row list.
const DIRECTORY_LIMIT: u64 = 1 << 30;
pub(super) const TERM_LIMIT: u64 = 4 << 30;
/// A row used by more units than this says little about which belong together.
/// It counts towards sizes without being followed to its users.
const FOLLOWED_USERS: usize = 256;
/// Candidates that do not fit before a batch is closed.
const MISSES: usize = 64;
/// Percentage of the estimated capacity to fill. Trace heights are padded to
/// powers of two, so a batch close to the row budget often exceeds the memory
/// budget and has to be split in half.
const FILL: u64 = 80;

/// Sampled rows by unit, and the units using each shared row.
pub(super) struct Overlap {
    /// Rows represented by one sample.
    stride: u64,
    /// Sampled rows that no other unit uses.
    private: Vec<u32>,
    rows: Table,
    users: Table,
}

/// A list of numbers for each index.
struct Table {
    starts: Vec<usize>,
    values: Vec<u32>,
}

impl Table {
    fn get(&self, i: usize) -> &[u32] {
        &self.values[self.starts[i]..self.starts[i + 1]]
    }
}

fn sampled(id: u64, bits: u32) -> bool {
    let mut x = id.wrapping_add(0x9e37_79b9_7f4a_7c15);
    x = (x ^ (x >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    x = (x ^ (x >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    (x ^ (x >> 31)).trailing_zeros() >= bits
}

impl Overlap {
    /// Keep the same IDs in every unit, so that unions can be compared.
    fn read(registry: &mut Registry, range: std::ops::Range<usize>) -> Result<Self> {
        // The IDs are untrusted and need not be spread evenly.
        let mut room = 2 * SAMPLE_LIMIT;
        let total = registry.roots()[range.clone()]
            .iter()
            .fold(0u64, |sum, root| sum.saturating_add(root.rows));
        let bits = total
            .div_ceil(SAMPLE_LIMIT)
            .max(1)
            .next_power_of_two()
            .trailing_zeros();
        let units = range
            .map(|i| {
                let mut ids = Vec::new();
                registry
                    .visit_node_ids(i, TERM_LIMIT, |id| {
                        if sampled(id, bits) {
                            if room > 0 {
                                ids.push(id);
                            }
                            room = room.saturating_sub(1);
                        }
                    })
                    .wrap_err_with(|| format!("read registry unit {i}"))?;
                ensure!(room > 0, "too many sampled rule IDs in the registry");
                ids.sort_unstable();
                ids.dedup();
                ids.shrink_to_fit();
                Ok(ids)
            })
            .collect::<Result<Vec<_>>>()?;
        Ok(Self::new(&units, 1 << bits))
    }

    /// `units` holds distinct IDs in ascending order.
    fn new(units: &[Vec<u64>], stride: u64) -> Self {
        let mut ids: Vec<_> = units.iter().flatten().copied().collect();
        ids.sort_unstable();
        let shared: Vec<_> = ids
            .chunk_by(|a, b| a == b)
            .filter(|same| same.len() > 1)
            .map(|same| same[0])
            .collect();
        drop(ids);
        let mut private = Vec::with_capacity(units.len());
        let mut rows = Table {
            starts: vec![0],
            values: Vec::new(),
        };
        let mut counts = vec![0; shared.len() + 1];
        for ids in units {
            let before = rows.values.len();
            for id in ids {
                if let Ok(row) = shared.binary_search(id) {
                    counts[row + 1] += 1;
                    rows.values.push(row as u32);
                }
            }
            private.push((ids.len() - (rows.values.len() - before)) as u32);
            rows.starts.push(rows.values.len());
        }
        for i in 1..counts.len() {
            counts[i] += counts[i - 1];
        }
        let mut users = Table {
            values: vec![0; rows.values.len()],
            starts: counts.clone(),
        };
        for unit in 0..units.len() {
            for &row in rows.get(unit) {
                let at = &mut counts[row as usize];
                users.values[*at] = unit as u32;
                *at += 1;
            }
        }
        Self {
            stride,
            private,
            rows,
            users,
        }
    }
}

/// The estimated union of the units in one batch.
struct Union<'a> {
    overlap: &'a Overlap,
    batch: u32,
    /// The last batch to use each row.
    seen: Vec<u32>,
    samples: u64,
}

impl<'a> Union<'a> {
    fn new(overlap: &'a Overlap) -> Self {
        Self {
            overlap,
            batch: 0,
            seen: vec![0; overlap.users.starts.len() - 1],
            samples: 0,
        }
    }

    fn clear(&mut self) {
        self.batch += 1;
        self.samples = 0;
    }

    fn rows(&self) -> u64 {
        self.samples.saturating_mul(self.overlap.stride)
    }

    /// The estimate after adding `unit`.
    fn with(&self, unit: usize) -> u64 {
        let new = self
            .overlap
            .rows
            .get(unit)
            .iter()
            .filter(|&&row| self.seen[row as usize] != self.batch)
            .count() as u64;
        (self.samples + u64::from(self.overlap.private[unit]) + new)
            .saturating_mul(self.overlap.stride)
    }

    fn add(&mut self, unit: usize, mut new: impl FnMut(u32)) {
        self.samples += u64::from(self.overlap.private[unit]);
        for &row in self.overlap.rows.get(unit) {
            if self.seen[row as usize] != self.batch {
                self.seen[row as usize] = self.batch;
                self.samples += 1;
                new(row);
            }
        }
    }
}

/// What a proposal is expected to cost once oversized groups are halved.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, serde::Serialize)]
pub(super) struct Estimate {
    pub batches: usize,
    pub rows: u64,
}

impl Estimate {
    /// Whether to leave `other` for this. A smaller difference is within the
    /// error of the estimate, and new boundaries can cost more padding.
    fn improves(self, other: Self) -> bool {
        self.batches <= other.batches
            && self.rows < other.rows
            && self.rows.saturating_mul(100) <= other.rows.saturating_mul(98)
    }
}

fn estimate(overlap: &Overlap, groups: impl Iterator<Item = Vec<usize>>, limit: u64) -> Estimate {
    let mut union = Union::new(overlap);
    let mut total = Estimate::default();
    let mut pending: Vec<_> = groups.collect();
    while let Some(mut group) = pending.pop() {
        if group.is_empty() {
            continue;
        }
        union.clear();
        for &unit in &group {
            union.add(unit, |_| {});
        }
        if union.rows() > limit && group.len() > 1 {
            pending.push(group.split_off(group.len() / 2));
            pending.push(group);
        } else {
            total.batches += 1;
            total.rows += union.rows();
        }
    }
    total
}

/// Close each contiguous range where the estimate reaches `limit`.
fn contiguous(overlap: &Overlap, present: &[bool], limit: u64) -> Vec<Vec<usize>> {
    let mut union = Union::new(overlap);
    let mut groups: Vec<Vec<usize>> = Vec::new();
    for unit in (0..present.len()).filter(|&unit| !present[unit]) {
        if groups.is_empty() || union.with(unit) > limit {
            groups.push(Vec::new());
            union.clear();
        }
        groups.last_mut().unwrap().push(unit);
        union.add(unit, |_| {});
    }
    groups
}

#[derive(Clone, Copy)]
enum Direction {
    Providers,
    Consumers,
}

fn consumers(providers: &[Vec<usize>], present: &[bool]) -> Vec<Vec<usize>> {
    let mut users = vec![Vec::new(); providers.len()];
    for (unit, deps) in providers.iter().enumerate() {
        if !present[unit] {
            for &dep in deps {
                users[dep].push(unit);
            }
        }
    }
    users
}

/// Fill a batch with the ready unit that already shares the largest fraction
/// of its non-private rows with it. Building from the end lets consumers with
/// a common derivation choose one another before placing their providers.
/// Either way the result is in dependency order, with export order within a
/// group. Present units take no part in either direction.
fn pack(
    overlap: &Overlap,
    providers: &[Vec<usize>],
    consumers: &[Vec<usize>],
    present: &[bool],
    limit: u64,
    direction: Direction,
) -> Vec<Vec<usize>> {
    let count = providers.len();
    let (required, dependents) = match direction {
        Direction::Providers => (providers, consumers),
        Direction::Consumers => (consumers, providers),
    };
    // Visit ready units and break ties in the same direction. This permutation
    // is its own inverse, so the heap can store priority instead of unit ID.
    let index = |i| match direction {
        Direction::Providers => i,
        Direction::Consumers => count - 1 - i,
    };
    let mut missing: Vec<_> = required
        .iter()
        .map(|deps| deps.iter().filter(|&&dep| !present[dep]).count())
        .collect();
    let mut union = Union::new(overlap);
    let mut placed = present.to_vec();
    // The batch each unit was last found in, and the rows it shares with it.
    let mut common = vec![(0u32, 0u64); count];
    // The last unit to touch each unit, to queue it once.
    let mut by = vec![usize::MAX; count];
    let mut touched = Vec::new();
    let mut groups = Vec::new();
    let mut first = 0;
    loop {
        while first < count && placed[index(first)] {
            first += 1;
        }
        if first == count {
            if matches!(direction, Direction::Consumers) {
                groups.reverse();
            }
            return groups;
        }
        union.clear();
        let batch = union.batch;
        let score = |unit: usize, common: &[(u32, u64)]| {
            let (at, shared) = common[unit];
            if at == batch {
                (shared << 32) / overlap.rows.get(unit).len() as u64
            } else {
                0
            }
        };
        let mut group = Vec::new();
        let mut ranked = BinaryHeap::new();
        let mut misses = 0;
        let mut next = first;
        let mut unit = index(first);
        loop {
            placed[unit] = true;
            group.push(unit);
            union.add(unit, |row| {
                let users = overlap.users.get(row as usize);
                if users.len() > FOLLOWED_USERS {
                    return;
                }
                for &user in users {
                    let user = user as usize;
                    if !placed[user] {
                        let entry = &mut common[user];
                        if entry.0 != batch {
                            *entry = (batch, 0);
                        }
                        entry.1 += 1;
                        if std::mem::replace(&mut by[user], unit) != unit {
                            touched.push(user);
                        }
                    }
                }
            });
            for &dependent in &dependents[unit] {
                if present[dependent] {
                    continue;
                }
                missing[dependent] -= 1;
                if missing[dependent] == 0 && by[dependent] != unit {
                    touched.push(dependent);
                }
            }
            for user in touched.drain(..) {
                let score = score(user, &common);
                if missing[user] == 0 && score > 0 {
                    ranked.push((score, Reverse(index(user))));
                }
            }
            let candidate = loop {
                if misses >= MISSES {
                    break None;
                }
                let candidate = if let Some((rank, Reverse(candidate))) = ranked.pop() {
                    // More overlap was found since, under another entry.
                    let candidate = index(candidate);
                    if placed[candidate] || rank != score(candidate, &common) {
                        continue;
                    }
                    candidate
                } else {
                    while next < count && placed[index(next)] {
                        next += 1;
                    }
                    if next == count {
                        break None;
                    }
                    next += 1;
                    if missing[index(next - 1)] != 0 {
                        misses += 1;
                        continue;
                    }
                    index(next - 1)
                };
                if union.with(candidate) <= limit {
                    break Some(candidate);
                }
                misses += 1;
            };
            match candidate {
                Some(candidate) => unit = candidate,
                None => break,
            }
        }
        group.sort_unstable();
        groups.push(group);
    }
}

/// Greedy packing only sees one group at a time. Once all groups exist, a
/// provider can often move to the group that needs its whole derivation.
/// Visit consumers first, then providers first, so that either end of a
/// dependency chain can follow the other. Keep both passes bounded by the
/// same fan-out limit as packing.
fn regroup(
    overlap: &Overlap,
    providers: &[Vec<usize>],
    consumers: &[Vec<usize>],
    groups: &[Vec<usize>],
    limit: u64,
) -> Vec<Vec<usize>> {
    let n = groups.len();
    if n < 2 {
        return groups.to_vec();
    }
    let mut at = vec![usize::MAX; providers.len()];
    let mut sizes = Vec::with_capacity(n);
    let mut union = Union::new(overlap);
    for (batch, group) in groups.iter().enumerate() {
        union.clear();
        for &unit in group {
            at[unit] = batch;
            union.add(unit, |_| {});
        }
        sizes.push(union.samples);
    }
    drop(union);

    // Score only groups reached from a row of this unit. Even if several
    // other members use that row, moving the unit there saves it only once.
    let mut seen = vec![0; n];
    let mut stamp = 0usize;
    let mut common = vec![0u64; n];
    let mut touched = Vec::new();
    let count = at.len();
    for unit in (0..count).rev().chain(0..count) {
        let from = at[unit];
        if from == usize::MAX {
            continue;
        }
        let first = providers[unit]
            .iter()
            .map(|&p| at[p])
            .filter(|&b| b != usize::MAX)
            .max()
            .unwrap_or(0);
        let last = consumers[unit]
            .iter()
            .map(|&c| at[c])
            .min()
            .unwrap_or(n - 1);
        if first == last {
            continue;
        }

        let rows = overlap.rows.get(unit);
        let mut skipped = 0;
        for &row in rows {
            let users = overlap.users.get(row as usize);
            if users.len() > FOLLOWED_USERS {
                skipped += 1;
                continue;
            }
            stamp += 1;
            for &other in users {
                let batch = at[other as usize];
                if other as usize == unit
                    || !(first..=last).contains(&batch)
                    || seen[batch] == stamp
                {
                    continue;
                }
                seen[batch] = stamp;
                if common[batch] == 0 {
                    touched.push(batch);
                }
                common[batch] += 1;
            }
        }

        // Rows shared with the source stay behind. Only move if even more
        // are shared with the destination. For size accounting assume all
        // skipped rows stay behind and none exist at the destination.
        let samples = u64::from(overlap.private[unit]) + rows.len() as u64;
        let mut to = from;
        for &batch in &touched {
            if common[batch] > common[to]
                && sizes[batch] + samples - common[batch] <= limit / overlap.stride
            {
                to = batch;
            }
        }
        if to != from {
            sizes[from] -= samples - common[from] - skipped;
            sizes[to] += samples - common[to];
            at[unit] = to;
        }
        for batch in touched.drain(..) {
            common[batch] = 0;
        }
    }

    let mut result = vec![Vec::new(); n];
    for (unit, batch) in at.into_iter().enumerate() {
        if batch != usize::MAX {
            result[batch].push(unit);
        }
    }
    result.retain(|group| !group.is_empty());
    result
}

pub(super) fn open(path: &Path, expected: Option<[u8; 32]>, src: &Source) -> Result<Registry> {
    let registry = Registry::open(path, DIRECTORY_LIMIT)
        .wrap_err_with(|| format!("open registry {}", path.display()))?;
    ensure!(
        expected.is_none_or(|expected| registry.checksum() == expected),
        "registry {} changed since the plan was requested",
        path.display()
    );
    check(&registry, src).wrap_err_with(|| format!("registry {}", path.display()))?;
    Ok(registry)
}

/// The registry must describe these units in this order.
fn check(registry: &Registry, src: &Source) -> Result<()> {
    ensure!(
        registry.input_sha256() == src.recorder.input_sha256(),
        "registry was recorded from another export"
    );
    let declarations = src.recorder.declarations();
    ensure!(
        registry.roots().len() == declarations.len(),
        "registry has {} units, the export has {}",
        registry.roots().len(),
        declarations.len()
    );
    for (i, (root, d)) in registry.roots().iter().zip(declarations).enumerate() {
        let names = members(d).into_iter().map(|c| src.recorder.name(c));
        ensure!(
            names.eq(root.names.iter().cloned()),
            "registry unit {i} has other members than the export"
        );
    }
    Ok(())
}

/// Rows that fit the budget along with their usual share of expressions.
fn capacity(budget: Budget) -> u64 {
    let (mut low, mut high) = (0, budget.rows);
    while low < high {
        let rows = low + (high - low).div_ceil(2);
        if Work::new(rows, rows.div_ceil(2)).fits(budget) {
            low = rows;
        } else {
            high = rows - 1;
        }
    }
    low
}

/// Literals are recorded with constants that the declaration does not
/// mention. Keep every unit after the reserved declarations that precede it.
fn providers(units: &[Unit]) -> Vec<Vec<usize>> {
    let reserved: HashSet<Words> = h::reserved::reserved_names()
        .iter()
        .map(|entry| h::to_u32s(&entry.address))
        .collect();
    let by_core: HashMap<_, _> = units
        .iter()
        .enumerate()
        .flat_map(|(i, u)| u.cores.iter().map(move |core| (*core, i)))
        .collect();
    let mut last_reserved = None;
    units
        .iter()
        .enumerate()
        .map(|(i, unit)| {
            let mut providers: Vec<_> = unit
                .deps
                .iter()
                .filter_map(|core| by_core.get(core).copied())
                .filter(|&provider| provider < i)
                .chain(last_reserved)
                .collect();
            providers.sort_unstable();
            providers.dedup();
            if unit.entries.iter().any(|e| reserved.contains(&e.address)) {
                last_reserved = Some(i);
            }
            providers
        })
        .collect()
}

/// Regroup the units to share more rows, unless the proposed `ranges` look as
/// good. Isolated units are separated afterwards, so that isolating one unit
/// leaves the other batches alone.
pub(super) fn groups(
    registry: &mut Registry,
    selection: &Selection,
    units: &[Unit],
    base: &HashSet<Words>,
    budget: Budget,
    ranges: &[Vec<usize>],
) -> Result<Option<Vec<Vec<usize>>>> {
    // Graph IDs and the overlap sample live in one partition at a time.
    // Earlier admissions remain available as imports through the usual
    // dependency checks when the coordinator accepts each group.
    let mut changed = false;
    let mut result = Vec::new();
    let mut rest = ranges;
    let size = registry.partition_size();
    for (number, units) in units.chunks(size).enumerate() {
        let start = number * size;
        let end = start + units.len();
        let (ranges, tail) = rest.split_at(rest.partition_point(|g| g[0] < end));
        rest = tail;
        let overlap = Overlap::read(registry, start..end)?;
        if let Some(groups) = regroup_partition(overlap, units, base, budget, ranges, start) {
            changed = true;
            for group in groups {
                let global = group.into_iter().map(|i| start + i).collect();
                result.extend(separate(global, &selection.isolated));
            }
        } else {
            result.extend_from_slice(ranges);
        }
    }
    crate::cut::trim_heap();
    Ok(changed.then_some(result))
}

fn regroup_partition(
    overlap: Overlap,
    units: &[Unit],
    base: &HashSet<Words>,
    budget: Budget,
    ranges: &[Vec<usize>],
    start: usize,
) -> Option<Vec<Vec<usize>>> {
    let present: Vec<_> = units
        .iter()
        .map(|unit| unit.cores.iter().all(|core| base.contains(core)))
        .collect();
    let capacity = capacity(budget);
    // A partition that fits as a whole needs no import edges between its
    // units. Try it before reserving padding for a multi-batch proposal.
    // The recorder still measures the exact shape and retries oversized groups.
    if budget.cuda_mib.is_some() {
        let groups = contiguous(&overlap, &present, capacity);
        if groups.len() == 1 {
            let covered = (0..units.len()).filter(|&i| present[i]).collect();
            return Some(std::iter::once(covered).chain(groups).collect());
        }
    }
    let limit = capacity * FILL / 100;
    let proposed = ranges.iter().map(|range| {
        let units = range.iter().map(|i| i - start);
        units.filter(|&unit| !present[unit]).collect()
    });
    let mut best = ("ranges", estimate(&overlap, proposed, capacity), None);
    let mut estimates = vec![(best.0, best.1)];
    let links = providers(units);
    let users = consumers(&links, &present);
    for (name, direction) in [
        ("contiguous", None),
        ("overlap", Some(Direction::Providers)),
        ("consumers", Some(Direction::Consumers)),
    ] {
        let groups = match direction {
            None => contiguous(&overlap, &present, limit),
            Some(direction) => {
                let groups = pack(&overlap, &links, &users, &present, limit, direction);
                if matches!(direction, Direction::Consumers) {
                    // Let a move spend a quarter of the padding reserve.
                    let room = limit + (capacity - limit) / 4;
                    regroup(&overlap, &links, &users, &groups, room)
                } else {
                    groups
                }
            }
        };
        let expected = estimate(&overlap, groups.iter().cloned(), capacity);
        estimates.push((name, expected));
        if expected.improves(best.1) {
            best = (name, expected, Some(groups));
        }
    }
    drop((links, users));
    eprintln!(
        "{}",
        serde_json::json!({
            "event": "plan_packing",
            "first_unit": start,
            "units": units.len(),
            "sampled_one_in": overlap.stride,
            "estimates": estimates.into_iter().collect::<BTreeMap<_, _>>(),
            "used": best.0,
        })
    );
    best.2.map(|groups| {
        let present = (0..units.len()).filter(|&unit| present[unit]).collect();
        std::iter::once(present).chain(groups).collect()
    })
}

/// Split a group around its isolated units, which keeps its export order.
fn separate(group: Vec<usize>, isolated: &HashSet<usize>) -> Vec<Vec<usize>> {
    group
        .chunk_by(|a, b| !isolated.contains(a) && !isolated.contains(b))
        .map(<[_]>::to_vec)
        .collect()
}

#[cfg(test)]
mod tests;
