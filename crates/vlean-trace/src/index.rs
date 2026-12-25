//! Bulk construction of the expression store: equal nodes of an export, and the read-only index
//! of the distinct ones. Both split their work by the top bits of a hash.
use crate::expr::{ExprNode, E};
use vlean_import::parallel;

/// Independent tables. The tables of a large export fit in a core's cache while they are built.
const PARTS: usize = 512;
/// Nodes that one thread handles at a time.
pub(crate) const RANGE: usize = 1 << 19;
const EMPTY: u32 = u32::MAX;

/// Hash bits and position of a node.
type Slot = (u32, u32);

/// Mix two words into 64 well distributed bits.
#[inline(always)]
pub(crate) fn mix(a: u64, b: u64) -> u64 {
    let product = u128::from(a ^ 0x9e37_79b9_7f4a_7c15) * u128::from(b ^ 0xd1b5_4a32_d192_ed03);
    (product as u64) ^ (product >> 64) as u64
}

/// The table and the hash bits kept in it.
#[inline(always)]
fn place(hash: u64) -> (usize, u32) {
    ((hash >> 55) as usize, (hash >> 23) as u32)
}

/// The first slot to probe.
#[inline(always)]
fn first(bits: u32, table: &[Slot]) -> usize {
    ((u64::from(bits) * table.len() as u64) >> 32) as usize
}

/// The slot of an entry that satisfies `equal`, or the empty slot where it belongs.
#[inline(always)]
fn probe(table: &[Slot], bits: u32, mut equal: impl FnMut(u32) -> bool) -> usize {
    let mut at = first(bits, table);
    loop {
        let (found, position) = table[at];
        if position == EMPTY || found == bits && equal(position) {
            return at;
        }
        at += 1;
        if at == table.len() {
            at = 0;
        }
    }
}

/// Group the positions below `len` by table, then call `build` for every table with an empty
/// table of sufficient size and its entries in ascending order.
fn by_part<T: Send>(
    len: usize,
    hash: impl Fn(usize) -> Option<u64> + Sync,
    build: impl Fn(Box<[Slot]>, &mut dyn Iterator<Item = Slot>) -> T + Sync,
) -> Vec<T> {
    assert!(
        len < EMPTY as usize,
        "recorder expression index exceeds u32"
    );
    let ranges = parallel::each((0..len).step_by(RANGE).collect(), |start| {
        let end = len.min(start + RANGE);
        let part = || Vec::with_capacity((end - start) / PARTS * 9 / 8);
        let mut parts: Vec<_> = (0..PARTS).map(|_| part()).collect();
        for i in start..end {
            if let Some(hash) = hash(i) {
                let (part, bits) = place(hash);
                parts[part].push((bits, i as u32));
            }
        }
        parts
    });
    let mut parts: Vec<Vec<Vec<Slot>>> = (0..PARTS).map(|_| Vec::new()).collect();
    for range in ranges {
        for (part, slots) in parts.iter_mut().zip(range) {
            part.push(slots);
        }
    }
    parallel::each(parts, |part| {
        let len = part.iter().map(Vec::len).sum::<usize>();
        // An empty slot ends every probe.
        let table = vec![(0, EMPTY); len + len / 2 + 1].into_boxed_slice();
        build(table, &mut part.into_iter().flatten())
    })
}

/// The positions whose hash is that of an earlier position, each with the first such position,
/// ascending. Positions without a hash are ignored.
pub(crate) fn repeated(len: usize, hash: impl Fn(usize) -> Option<u64> + Sync) -> Vec<(u32, u32)> {
    let mut repeated: Vec<_> = by_part(len, &hash, |mut table, entries| {
        let mut repeated = Vec::new();
        for (bits, i) in entries {
            let at = probe(&table, bits, |j| hash(j as usize) == hash(i as usize));
            match table[at].1 {
                EMPTY => table[at] = (bits, i),
                j => repeated.push((i, j)),
            }
        }
        repeated
    })
    .into_iter()
    .flatten()
    .collect();
    repeated.sort_unstable();
    repeated
}

/// Finds an imported node. The index stores positions and compares them with the node arena,
/// which takes less than half the memory of a map with the nodes as keys.
#[derive(Clone, Default)]
pub(crate) struct NodeIndex {
    parts: Vec<Box<[Slot]>>,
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

impl NodeIndex {
    /// Index distinct nodes by their positions.
    pub(crate) fn new(nodes: &[ExprNode]) -> Self {
        let parts = by_part(
            nodes.len(),
            |i| Some(hash(&nodes[i])),
            |mut table, entries| {
                for (bits, i) in entries {
                    let at = probe(&table, bits, |_| false);
                    table[at] = (bits, i);
                }
                table
            },
        );
        Self { parts }
    }

    /// The position in `nodes`, the arena that this index was built from, of an equal node.
    #[inline]
    pub(crate) fn get(&self, node: &ExprNode, nodes: &[ExprNode]) -> Option<E> {
        let (part, bits) = place(hash(node));
        let table = self.parts.get(part)?;
        let at = probe(table, bits, |i| nodes[i as usize] == *node);
        Some(table[at].1).filter(|&i| i != EMPTY)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_index_finds_exactly_its_nodes() {
        for len in [0, 1, 5, 1_200_000] {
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
    fn repeated_hashes_point_to_the_first_position() {
        // Hashes that share a table and its kept bits must still be told apart.
        let hash = |i: usize| {
            let node = (i % 400_000) as u64;
            (i % 7 > 2).then_some((mix(node / 4, 0) & !3) | (node % 4))
        };
        let expected: Vec<_> = (0..1_000_000)
            .filter_map(|i| {
                let first = (i % 400_000..i)
                    .step_by(400_000)
                    .find(|&j| hash(j).is_some())?;
                hash(i).map(|_| (i as u32, first as u32))
            })
            .collect();
        assert_eq!(repeated(1_000_000, hash), expected);
    }
}
