//! Rows of a term with every provider before its consumers. The recorded order
//! does not have this property: structural facts can be used before their row,
//! and a consumer names the first of several equal providers.
//!
//! The facts of an accepted term are not circular, but a row can provide
//! several of them. The rows that publish a nested inductive block use one
//! another's facts, so they can only be placed together.
use super::{Premises, Provider};
use eyre::{ensure, Result};

/// A partition of the rows into groups, providers first. Rows are in one group
/// exactly if they depend on each other.
pub(super) struct Groups {
    rows: Vec<usize>,
    ends: Vec<usize>,
}

impl Groups {
    /// Rows of each group in certificate order.
    pub fn iter(&self) -> impl Iterator<Item = &[usize]> {
        let mut start = 0;
        self.ends.iter().map(move |&end| {
            let group = &self.rows[start..end];
            start = end;
            group
        })
    }
}

/// Strongly connected components, by Tarjan's algorithm. The result only
/// depends on the certificate.
pub(super) fn groups(premises: &Premises) -> Result<Groups> {
    /// The row is already in a group.
    const PLACED: usize = usize::MAX;
    let count = premises.len();
    // The earliest row, by visiting time from one, that each row leads to.
    let mut low = vec![0; count];
    let mut time = 0;
    let mut out = Groups {
        rows: Vec::with_capacity(count),
        ends: Vec::with_capacity(count),
    };
    let mut open = Vec::new();
    // Rows whose providers are being placed, with the next one to look at.
    let mut stack: Vec<(usize, usize, usize)> = Vec::new();
    let mut enter = |row: usize, low: &mut [usize], open: &mut Vec<usize>| {
        time += 1;
        low[row] = time;
        open.push(row);
        (row, time, 0)
    };
    for start in 0..count {
        if low[start] != 0 {
            continue;
        }
        stack.push(enter(start, &mut low, &mut open));
        while let Some((row, visited, next)) = stack.last_mut() {
            let (row, visited) = (*row, *visited);
            if let Some(premise) = premises.row(row).get(*next) {
                *next += 1;
                if let Provider::Row(provider) = premise.provider {
                    ensure!(provider < count, "premise outside the term");
                    match low[provider] {
                        0 => stack.push(enter(provider, &mut low, &mut open)),
                        PLACED => (),
                        time => low[row] = low[row].min(time),
                    }
                }
                continue;
            }
            stack.pop();
            if low[row] == visited {
                let first = out.rows.len();
                while let Some(member) = open.pop() {
                    low[member] = PLACED;
                    out.rows.push(member);
                    if member == row {
                        break;
                    }
                }
                out.rows[first..].sort_unstable();
                out.ends.push(out.rows.len());
            } else if let Some(&(parent, ..)) = stack.last() {
                low[parent] = low[parent].min(low[row]);
            }
        }
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::registry::Premise;
    use vlean_dag::Slot;

    fn placed(rows: &[&[usize]]) -> Result<Vec<Vec<usize>>> {
        let premises = Premises::new(rows.iter().map(|row| {
            row.iter().map(|&provider| Premise {
                slot: Slot::Structural,
                provider: Provider::Row(provider),
            })
        }));
        Ok(groups(&premises)?.iter().map(<[_]>::to_vec).collect())
    }

    #[test]
    fn providers_come_first_and_cycles_stay_together() -> Result<()> {
        let order = placed(&[&[], &[3, 0], &[1, 1], &[4], &[0], &[]])?;
        assert_eq!(order, [[0], [4], [3], [1], [2], [5]]);
        let order = placed(&[&[1], &[2, 4], &[3], &[1], &[], &[5], &[2]])?;
        assert_eq!(order, [&[4][..], &[1, 2, 3], &[0], &[5], &[6]]);
        assert!(placed(&[&[7]]).is_err());
        Ok(())
    }

    #[test]
    fn random_graphs_agree_with_reachability() -> Result<()> {
        let mut random = 7u64;
        let mut below = |n: usize| {
            random = random.wrapping_mul(6364136223846793005).wrapping_add(1);
            (random >> 33) as usize % n
        };
        for _ in 0..500 {
            let n = 1 + below(12);
            let edges: Vec<Vec<usize>> = (0..n)
                .map(|_| (0..below(4)).map(|_| below(n)).collect())
                .collect();
            let mut reach = vec![vec![false; n]; n];
            for (row, providers) in edges.iter().enumerate() {
                reach[row][row] = true;
                providers.iter().for_each(|&p| reach[row][p] = true);
            }
            for k in 0..n {
                for i in 0..n {
                    for j in 0..n {
                        reach[i][j] |= reach[i][k] && reach[k][j];
                    }
                }
            }
            let rows: Vec<_> = edges.iter().map(Vec::as_slice).collect();
            let groups = placed(&rows)?;
            assert_eq!(groups.iter().map(Vec::len).sum::<usize>(), n);
            for (i, group) in groups.iter().enumerate() {
                for &a in group {
                    for &b in group {
                        assert!(reach[a][b]);
                    }
                    for &later in groups[i + 1..].iter().flatten() {
                        assert!(!reach[a][later]);
                    }
                }
            }
        }
        Ok(())
    }
}
