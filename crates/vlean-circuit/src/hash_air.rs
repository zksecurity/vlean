use vlean_hash::tag;

use crate::air::{c, zeros, Bus, Spec};
use crate::store::*;

pub(crate) fn expression_hash(kind: u32) -> Spec {
    let mut s = Spec::new(format!("digest-expression-{kind}"), 0);
    let g = s.valid.clone();
    let id = s.input("id");
    let row = expression(&mut s, &g, id.clone());
    s.eq(g.clone(), row.kind, c(kind));
    let [x, y, z] = row.fields;
    let (tag, scalars, children) = match kind {
        BVAR => (tag::EXPR_BVAR, vec![x], vec![]),
        SORT => (
            tag::EXPR_SORT,
            vec![],
            vec![s.record(Bus::LevelHash, x, &g)],
        ),
        CONST => (
            tag::EXPR_CONST,
            vec![],
            vec![
                s.record(Bus::Address, x, &g),
                s.record(Bus::LevelsHash, y, &g),
            ],
        ),
        APP | LAM | PI | LET => {
            let mut children = vec![
                s.record(Bus::ExprHash, x, &g),
                s.record(Bus::ExprHash, y, &g),
            ];
            if kind == LET {
                children.push(s.record(Bus::ExprHash, z, &g));
            }
            let tag = match kind {
                APP => tag::EXPR_APP,
                LAM => tag::EXPR_LAM,
                PI => tag::EXPR_PI,
                _ => tag::EXPR_LET,
            };
            (tag, vec![], children)
        }
        _ => unreachable!(),
    };
    let hash = s.tagged(&g, tag, &scalars, &children);
    s.provide(Bus::ExprHash, std::iter::once(id).chain(hash), g);
    s
}

pub(crate) fn level_hash(kind: u32) -> Spec {
    let mut s = Spec::new(format!("digest-level-{kind}"), 0);
    let g = s.valid.clone();
    let id = s.input("id");
    let row = level(&mut s, &g, id.clone());
    s.eq(g.clone(), row.kind, c(kind));
    let [x, y] = row.fields;
    let (tag, scalars, children) = match kind {
        ZERO => (tag::LEVEL_ZERO, vec![], vec![]),
        PARAM => (tag::LEVEL_PARAM, vec![x], vec![]),
        SUCC => (
            tag::LEVEL_SUCC,
            vec![],
            vec![s.record(Bus::LevelHash, x, &g)],
        ),
        MAX | IMAX => (
            if kind == MAX {
                tag::LEVEL_MAX
            } else {
                tag::LEVEL_IMAX
            },
            vec![],
            vec![
                s.record(Bus::LevelHash, x, &g),
                s.record(Bus::LevelHash, y, &g),
            ],
        ),
        _ => unreachable!(),
    };
    let hash = s.tagged(&g, tag, &scalars, &children);
    s.provide(Bus::LevelHash, std::iter::once(id).chain(hash), g);
    s
}

pub(crate) fn level_list() -> Spec {
    let mut s = Spec::new("digest-level-list", 0);
    let g = s.valid.clone();
    let id = s.input("id");
    let [snoc, prefix, entry, len, _] = s.record(Bus::LevelArray, id.clone(), &g);
    let nonempty = s.and(g.clone(), snoc);
    let has_prefix = s.is_zero(&nonempty, len.clone() - c(1));
    let more = s.and(nonempty.clone(), c(1) - has_prefix);
    let child = s.record(Bus::LevelHash, entry, &nonempty);
    let prev = s.record(Bus::LevelChain, prefix, &more);
    let together = s.compress(&more, prev, child.clone());
    let chain = s.digest("chain");
    s.digest_eq(&(g.clone() - nonempty.clone()), &chain, &zeros());
    s.digest_eq(&(nonempty - more.clone()), &chain, &child);
    s.digest_eq(&more, &chain, &together);
    let out = s.tagged(&g, tag::LEVEL_LIST, &[len], std::slice::from_ref(&chain));
    s.provide(
        Bus::LevelChain,
        std::iter::once(id.clone()).chain(chain),
        g.clone(),
    );
    s.provide(Bus::LevelsHash, std::iter::once(id).chain(out), g);
    s
}

/// Copies a requested digest from the per-node providers, including unused wire claims.
pub(crate) fn digest_claim(name: &str, bus: Bus) -> Spec {
    let mut s = Spec::new(name, 0);
    let g = s.valid.clone();
    let id = s.input("id");
    let digest = s.digest("D");
    s.lookup(bus, std::iter::once(id).chain(digest), g);
    s
}
