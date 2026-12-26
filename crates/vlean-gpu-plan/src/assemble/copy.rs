//! Copy large certificates on several threads.
use std::{
    mem::MaybeUninit,
    num::NonZero,
    sync::{Mutex, PoisonError},
    thread,
};
use vlean_cert::{Certificate, Store, Stores};

/// More threads than this wait for memory instead of copying.
const WORKERS: usize = 8;
/// Rows copied at a time, about 10 MiB of rules.
const CHUNK: usize = 1 << 14;
/// Below this many rows, starting threads costs more than it saves.
const SMALL: usize = 4 * CHUNK;

type Job<'a> = Box<dyn FnOnce() + Send + 'a>;

/// The same value as `cert.clone()`.
pub(super) fn certificate(cert: &Certificate) -> Certificate {
    let rows = cert.rules.len() + cert.stores.expressions.rows.len();
    let workers = thread::available_parallelism().map_or(1, NonZero::get);
    if rows < SMALL || workers == 1 {
        return cert.clone();
    }
    copy(cert, workers.min(WORKERS))
}

fn copy(cert: &Certificate, workers: usize) -> Certificate {
    // Named in full, so that a new field does not compile until it is copied here.
    let Certificate {
        stores,
        slots,
        imports,
        exports,
        rules,
        boundary,
    } = cert;
    let Stores {
        expressions,
        levels,
        expression_arrays,
        level_arrays,
        axiom_sets,
    } = stores;

    let mut new_rules = Vec::with_capacity(rules.len());
    let mut new_expressions = Vec::with_capacity(expressions.rows.len());
    let mut new_arrays = Vec::with_capacity(expression_arrays.rows.len());
    let mut jobs = Vec::new();
    split(rules, &mut new_rules, &mut jobs);
    split(&expressions.rows, &mut new_expressions, &mut jobs);
    split(&expression_arrays.rows, &mut new_arrays, &mut jobs);

    let jobs = Mutex::new(jobs.into_iter());
    let work = || loop {
        // Release the lock before the job runs.
        let job = jobs.lock().unwrap_or_else(PoisonError::into_inner).next();
        let Some(job) = job else { break };
        job();
    };
    let rest = thread::scope(|scope| {
        for _ in 1..workers {
            // Without another thread, this one does its share. A row clones without recursion,
            // so the default stack is enough.
            let _ = thread::Builder::new().spawn_scoped(scope, work);
        }
        let rest = (
            levels.clone(),
            level_arrays.clone(),
            axiom_sets.clone(),
            slots.clone(),
            imports.clone(),
            exports.clone(),
            boundary.clone(),
        );
        work();
        rest
    });
    drop(jobs);
    // SAFETY: the scope panics if a worker does, so every job has finished, and the jobs of a
    // vector write each of its first `len` elements.
    unsafe {
        new_rules.set_len(rules.len());
        new_expressions.set_len(expressions.rows.len());
        new_arrays.set_len(expression_arrays.rows.len());
    }

    let (levels, level_arrays, axiom_sets, slots, imports, exports, boundary) = rest;
    Certificate {
        stores: Stores {
            expressions: Store {
                providers: expressions.providers,
                rows: new_expressions,
            },
            levels,
            expression_arrays: Store {
                providers: expression_arrays.providers,
                rows: new_arrays,
            },
            level_arrays,
            axiom_sets,
        },
        slots,
        imports,
        exports,
        rules: new_rules,
        boundary,
    }
}

/// Add jobs that together write a clone of `from` to the spare capacity of the empty `to`.
fn split<'a, T: Clone + Send + Sync>(from: &'a [T], to: &'a mut Vec<T>, jobs: &mut Vec<Job<'a>>) {
    let to = &mut to.spare_capacity_mut()[..from.len()];
    for (from, to) in from.chunks(CHUNK).zip(to.chunks_mut(CHUNK)) {
        jobs.push(Box::new(move || fill(from, to)));
    }
}

fn fill<T: Clone>(from: &[T], to: &mut [MaybeUninit<T>]) {
    for (from, to) in from.iter().zip(to) {
        to.write(from.clone());
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use vlean_cert::{
        ArrayNode, ExprNode, Expression, ExpressionArray, Field, Fields, MixedBoundary, Row,
        RuleInstance,
    };

    fn rows<T>(len: usize, node: impl Fn(u64) -> T) -> Store<T> {
        let row = |seq| Row {
            seq,
            tag: 1,
            node: node(seq),
        };
        Store {
            providers: 3,
            rows: (0..len as u64).map(row).collect(),
        }
    }

    /// Row counts at and around the ends of a chunk, with owned data in every row.
    #[test]
    fn copies_every_row() {
        for (rules, expressions, arrays) in [
            (0, 0, 0),
            (1, CHUNK, CHUNK + 1),
            (2 * CHUNK + 7, CHUNK - 1, 0),
        ] {
            let cert = Certificate {
                stores: Stores {
                    expressions: rows(expressions, |i| Expression {
                        node: ExprNode::Str {
                            value: i.to_string(),
                        },
                        lbr: i,
                        fvb: 0,
                        lpb: 0,
                        ax: 0,
                    }),
                    levels: rows(0, |_| unreachable!()),
                    expression_arrays: rows(arrays, |i| ExpressionArray {
                        node: ArrayNode::Nil,
                        len: i,
                        lbr: 0,
                        fvb: 0,
                    }),
                    level_arrays: rows(0, |_| unreachable!()),
                    axiom_sets: vec![],
                },
                slots: rows(0, |_| unreachable!()),
                imports: vec![],
                exports: vec![],
                rules: (0..rules as u64)
                    .map(|i| RuleInstance {
                        rule: format!("rule{i}"),
                        fields: Fields::from([
                            ("e".into(), Field::Integer(i)),
                            ("d".into(), Field::Digests(vec![[i as u32; 8]; 2])),
                        ]),
                        rank: Some(i),
                    })
                    .collect(),
                boundary: Some(MixedBoundary {
                    imports: vec![],
                    exports: vec![vlean_cert::ExportEntry::Declaration(4)],
                }),
            };
            for workers in [1, 3] {
                assert!(copy(&cert, workers) == cert);
            }
            assert!(certificate(&cert) == cert);
        }
    }
}
