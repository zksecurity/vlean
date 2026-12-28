//! Use the same thread pool as the packed witness. Indexed collection keeps
//! certificate order and writes the rows directly into their final allocation.
use openvm_stark_backend::p3_maybe_rayon::prelude::*;
use vlean_cert::{Certificate, Store, Stores};

const CHUNK: usize = 1 << 14;

pub(crate) fn certificate(cert: &Certificate) -> Certificate {
    if cert.rules.len() + cert.stores.expressions.rows.len() < 4 * CHUNK {
        cert.clone()
    } else {
        copy(cert)
    }
}

fn rows<T: Clone + Send + Sync>(from: &[T]) -> Vec<T> {
    from.par_iter().with_min_len(CHUNK).cloned().collect()
}

fn copy(cert: &Certificate) -> Certificate {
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

    Certificate {
        stores: Stores {
            expressions: Store {
                providers: expressions.providers,
                rows: rows(&expressions.rows),
            },
            levels: levels.clone(),
            expression_arrays: Store {
                providers: expression_arrays.providers,
                rows: rows(&expression_arrays.rows),
            },
            level_arrays: level_arrays.clone(),
            axiom_sets: axiom_sets.clone(),
        },
        slots: slots.clone(),
        imports: imports.clone(),
        exports: exports.clone(),
        rules: rows(rules),
        boundary: boundary.clone(),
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
            (4 * CHUNK + 7, CHUNK - 1, 0),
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
            assert!(copy(&cert) == cert);
            assert!(certificate(&cert) == cert);
        }
    }
}
