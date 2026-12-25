//! The read-only index of the imported expressions. It stores identifiers and compares them
//! against the node arena, which takes less than half the memory of a map with the nodes as keys.
use crate::expr::{ExprNode, E};
use std::{
    num::NonZeroUsize,
    sync::{
        atomic::{AtomicUsize, Ordering::Relaxed},
        Mutex,
    },
    thread,
};

/// Independent tables, selected by the top bits of the hash. Threads build them in parallel.
const PARTS: usize = 64;
const EMPTY: E = E::MAX;

/// Hash bits and identifier. A table is ordered by hash bits up to collisions.
type Slot = (u32, E);

#[derive(Clone, Default)]
pub(crate) struct NodeIndex {
    parts: Vec<Box<[Slot]>>,
}

/// Mix two words into 64 well distributed bits.
#[inline(always)]
pub(crate) fn mix(a: u64, b: u64) -> u64 {
    let product = u128::from(a ^ 0x9e37_79b9_7f4a_7c15) * u128::from(b ^ 0xd1b5_4a32_d192_ed03);
    (product as u64) ^ (product >> 64) as u64
}

#[inline(always)]
fn hash(node: &ExprNode) -> u64 {
    let (tag, a, b, c) = match *node {
        ExprNode::BVar(i) => (0, i, 0, 0),
        ExprNode::FVar(i) => (1, i, 0, 0),
        ExprNode::Sort(l) => (2, l, 0, 0),
        ExprNode::Const(n, ls) => (3, n, ls, 0),
        ExprNode::App(f, a) => (4, f, a, 0),
        ExprNode::Lam(t, b) => (5, t, b, 0),
        ExprNode::Pi(t, b) => (6, t, b, 0),
        ExprNode::Let(t, v, b) => (7, t, v, b),
        ExprNode::Proj(s, i, e) => (8, s, e, i),
        ExprNode::NatLit(i) => (9, i, 0, 0),
        ExprNode::StrLit(i) => (10, i, 0, 0),
    };
    mix(u64::from(a) | u64::from(b) << 32, u64::from(c) | tag << 32)
}

/// The table and the hash bits kept in it.
#[inline(always)]
fn place(node: &ExprNode) -> (usize, u32) {
    let h = hash(node);
    ((h >> 58) as usize, (h >> 26) as u32)
}

/// The first slot to probe in a table of `len` slots.
#[inline(always)]
pub(crate) fn slot(bits: u32, len: usize) -> usize {
    ((u64::from(bits) * len as u64) >> 32) as usize
}

impl NodeIndex {
    /// Index distinct nodes by their positions.
    pub(crate) fn new(nodes: &[ExprNode]) -> Self {
        let threads = thread::available_parallelism()
            .map_or(1, NonZeroUsize::get)
            .min(nodes.len() / (1 << 14))
            .clamp(1, PARTS);
        // Every thread sorts a range of the nodes by table. Then every thread builds whole tables.
        let range = nodes.len().div_ceil(threads).max(1);
        let scatter = |(i, nodes): (usize, &[ExprNode])| {
            let mut parts: Vec<Vec<Slot>> = (0..PARTS)
                .map(|_| Vec::with_capacity(nodes.len() / PARTS * 17 / 16))
                .collect();
            for (j, node) in nodes.iter().enumerate() {
                let (part, bits) = place(node);
                parts[part].push((bits, (i * range + j) as E));
            }
            parts
        };
        let ranges: Vec<Vec<Mutex<Vec<Slot>>>> = thread::scope(|scope| {
            let mut ranges = nodes.chunks(range).enumerate();
            let first = ranges.next();
            let rest: Vec<_> = ranges.map(|r| scope.spawn(move || scatter(r))).collect();
            let first = first.map(scatter);
            first
                .into_iter()
                .chain(rest.into_iter().map(|t| t.join().unwrap()))
                .map(|parts| parts.into_iter().map(Mutex::new).collect())
                .collect()
        });
        let next = AtomicUsize::new(0);
        let build = || {
            let mut built = Vec::new();
            loop {
                let part = next.fetch_add(1, Relaxed);
                if part >= PARTS {
                    return built;
                }
                let slots: Vec<Vec<Slot>> = ranges
                    .iter()
                    .map(|parts| std::mem::take(&mut *parts[part].lock().unwrap()))
                    .collect();
                let len = slots.iter().map(Vec::len).sum::<usize>();
                // An empty slot ends every probe.
                let mut table = vec![(0, EMPTY); len + len / 2 + 1].into_boxed_slice();
                for (bits, e) in slots.into_iter().flatten() {
                    insert(&mut table, bits, e);
                }
                built.push((part, table));
            }
        };
        let mut parts = thread::scope(|scope| {
            let rest: Vec<_> = (1..threads).map(|_| scope.spawn(build)).collect();
            let mut parts = build();
            parts.extend(rest.into_iter().flat_map(|t| t.join().unwrap()));
            parts
        });
        parts.sort_unstable_by_key(|(part, _)| *part);
        Self {
            parts: parts.into_iter().map(|(_, table)| table).collect(),
        }
    }

    /// The position in `nodes`, the arena that this index was built from, of an equal node.
    #[inline]
    pub(crate) fn get(&self, node: &ExprNode, nodes: &[ExprNode]) -> Option<E> {
        let (part, bits) = place(node);
        let table = self.parts.get(part)?;
        let mut at = slot(bits, table.len());
        loop {
            let (found, e) = table[at];
            if e == EMPTY {
                return None;
            }
            if found == bits && nodes[e as usize] == *node {
                return Some(e);
            }
            at += 1;
            if at == table.len() {
                at = 0;
            }
        }
    }
}

/// Insert an entry that the table does not hold. It must have an empty slot.
#[inline(always)]
pub(crate) fn insert(table: &mut [Slot], bits: u32, e: E) {
    let mut at = slot(bits, table.len());
    while table[at].1 != EMPTY {
        at += 1;
        if at == table.len() {
            at = 0;
        }
    }
    table[at] = (bits, e);
}

/// Interns nodes in input order. Its hash is structural: it uses the hashes of the children
/// instead of their identifiers, so a caller can compute it for many nodes ahead and prefetch.
pub(crate) struct Interner {
    table: Vec<Slot>,
    len: usize,
}

impl Interner {
    pub(crate) fn new() -> Self {
        Self {
            table: vec![(0, EMPTY); 1 << 12],
            len: 0,
        }
    }

    /// Load the slot of a later `find_or_insert` into the cache.
    #[inline(always)]
    pub(crate) fn prefetch(&self, bits: u32) {
        prefetch(&self.table[slot(bits, self.table.len())]);
    }

    /// Append `node` to `nodes` unless it is there. `bits` is a function of the node.
    #[inline(always)]
    pub(crate) fn find_or_insert(
        &mut self,
        bits: u32,
        node: ExprNode,
        nodes: &mut Vec<ExprNode>,
    ) -> (E, bool) {
        let mut at = slot(bits, self.table.len());
        loop {
            let (found, e) = self.table[at];
            if e == EMPTY {
                break;
            }
            if found == bits && nodes[e as usize] == node {
                return (e, false);
            }
            at += 1;
            if at == self.table.len() {
                at = 0;
            }
        }
        let e = E::try_from(nodes.len())
            .ok()
            .filter(|&e| e != EMPTY)
            .expect("recorder expression index exceeds u32");
        nodes.push(node);
        self.table[at] = (bits, e);
        self.len += 1;
        if self.len > self.table.len() / 4 * 3 {
            self.grow();
        }
        (e, true)
    }

    #[cold]
    fn grow(&mut self) {
        // Slots follow the order of the hash bits, so this reads and writes sequentially.
        let mut table = vec![(0, EMPTY); self.table.len() * 2];
        for &(bits, e) in &self.table {
            if e != EMPTY {
                insert(&mut table, bits, e);
            }
        }
        self.table = table;
    }
}

#[inline(always)]
fn prefetch<T>(value: &T) {
    #[cfg(target_arch = "x86_64")]
    // SAFETY: SSE is part of the x86_64 baseline, and a prefetch does not access memory.
    unsafe {
        use std::arch::x86_64::{_mm_prefetch, _MM_HINT_T0};
        _mm_prefetch(std::ptr::from_ref(value).cast(), _MM_HINT_T0);
    }
    #[cfg(not(target_arch = "x86_64"))]
    let _ = value;
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_index_finds_exactly_its_nodes() {
        for len in [0, 1, 5, 200_000] {
            let nodes: Vec<_> = (0..len)
                .map(|i| match i % 5 {
                    0 => ExprNode::App(i, i / 2),
                    1 => ExprNode::App(i / 2, i),
                    2 => ExprNode::Lam(i, i / 2),
                    3 => ExprNode::Let(i, 0, 1),
                    _ => ExprNode::Proj(1, i, 7),
                })
                .collect();
            let index = NodeIndex::new(&nodes);
            for (i, node) in nodes.iter().enumerate() {
                assert_eq!(index.get(node, &nodes), Some(i as E));
            }
            for i in 0..len {
                assert_eq!(index.get(&ExprNode::Pi(i, i / 2), &nodes), None);
                assert_eq!(index.get(&ExprNode::Let(i, 1, 0), &nodes), None);
            }
            assert_eq!(index.get(&ExprNode::BVar(0), &nodes), None);
        }
        assert_eq!(NodeIndex::default().get(&ExprNode::BVar(0), &[]), None);
    }

    #[test]
    fn interning_compares_nodes_when_hashes_collide() {
        let (mut interner, mut nodes) = (Interner::new(), Vec::new());
        for round in 0..2 {
            for i in 0..20_000 {
                let found = interner.find_or_insert((i / 3) << 7, ExprNode::BVar(i), &mut nodes);
                assert_eq!(found, (i, round == 0));
            }
        }
    }
}
