//! Many node hashes at once, one per SIMD lane. The hash is `vlean_hash::hash`: the tests compare
//! the two, and `docs/hashing.md` specifies it.
use p3_field::{Field, PackedValue};
use p3_symmetric::Permutation;
use vlean_hash::{self as vh, Digest, F};

type Lanes = <F as Field>::Packing;

/// A node whose payload is `R` digests computed before it.
#[derive(Clone, Copy)]
pub(crate) struct Node<const R: usize> {
    pub out: u32,
    /// The hash state after the header.
    pub start: Digest,
    pub payload: [u32; R],
}

/// Hash `nodes`, reading payloads from `digests` and writing results to it.
pub(crate) fn hash_nodes<const R: usize>(nodes: &[Node<R>], digests: &mut [Digest]) {
    let permutation = vh::permutation();
    for group in nodes.chunks(Lanes::WIDTH) {
        // A partial group repeats its last node.
        let node = |lane: usize| &group[lane.min(group.len() - 1)];
        let mut state: [Lanes; 8] =
            std::array::from_fn(|i| Lanes::from_fn(|lane| node(lane).start[i]));
        for round in 0..R {
            let mut block: [Lanes; 16] = std::array::from_fn(|i| {
                if i < 8 {
                    state[i]
                } else {
                    Lanes::from_fn(|lane| digests[node(lane).payload[round] as usize][i - 8])
                }
            });
            permutation.permute_mut(&mut block);
            state = std::array::from_fn(|i| block[i] + state[i]);
        }
        for (lane, node) in group.iter().enumerate() {
            digests[node.out as usize] = std::array::from_fn(|i| state[i].as_slice()[lane]);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn lanes_compute_the_specified_hash() {
        let leaves: Vec<Digest> = (0..5).map(|i| vh::expr_bvar(i).unwrap()).collect();
        let start = |tag| vh::hash(&vh::header(tag, &[]).unwrap(), &[]);
        for count in 1..40u32 {
            let mut digests = leaves.clone();
            digests.resize(5 + 2 * count as usize, vh::ZERO);
            let pairs: Vec<_> = (0..count)
                .map(|i| Node {
                    out: 5 + i,
                    start: start([vh::tag::EXPR_APP, vh::tag::EXPR_PI][i as usize % 2]),
                    payload: [i % 5, i / 5 % 5],
                })
                .collect();
            hash_nodes(&pairs, &mut digests);
            let lets: Vec<_> = (0..count)
                .map(|i| Node {
                    out: 5 + count + i,
                    start: start(vh::tag::EXPR_LET),
                    payload: [i % 5, 5 + i, i / 5 % 5],
                })
                .collect();
            hash_nodes(&lets, &mut digests);
            for i in 0..count as usize {
                let (a, b) = (&leaves[i % 5], &leaves[i / 5 % 5]);
                let pair = [vh::expr_app, vh::expr_pi][i % 2](a, b);
                assert_eq!(digests[5 + i], pair);
                assert_eq!(digests[5 + count as usize + i], vh::expr_let(a, &pair, b));
            }
        }
    }
}
