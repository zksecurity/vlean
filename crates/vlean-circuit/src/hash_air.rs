use vlean_hash::tag;

use crate::air::{c, Bus, Spec, E};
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
        PROJ => (
            tag::EXPR_PROJ,
            vec![y],
            vec![
                s.record(Bus::Address, x, &g),
                s.record(Bus::ExprHash, z, &g),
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

/// A prefix is meaningful only under its original block header. A decreasing
/// range-checked index grounds the terminal lookup at that header.
pub(crate) fn block_spec_prefix() -> Spec {
    let mut s = Spec::new("block-spec-prefix", 0);
    let g = s.valid.clone();
    let fields = ["u", "params", "count"].map(|name| s.input(name));
    let index = s.input("index");
    s.range(&g, index.clone());
    let base = s.is_zero(&g, index.clone());
    let base = s.and(g.clone(), base);
    let step = g.clone() - base.clone();
    let state = s.digest("state");
    s.digest_eq(&base, &state, &crate::air::header(tag::ADDR_BLOCK, &fields));
    let previous = s.digest("previous");
    s.lookup(
        Bus::BlockSpecPrefix,
        fields
            .clone()
            .into_iter()
            .chain([index.clone() - c(1)])
            .chain(previous.clone()),
        step.clone(),
    );
    let item = s.digest("spec");
    let next = s.compress(&step, previous, item);
    s.digest_eq(&step, &next, &state);
    s.provide(
        Bus::BlockSpecPrefix,
        fields.into_iter().chain([index]).chain(state),
        g,
    );
    s
}

pub(crate) fn level_list() -> Spec {
    let mut s = Spec::new("digest-level-list", 0);
    let g = s.valid.clone();
    let id = s.input("id");
    let [snoc, prefix, entry, len, _] = s.record(Bus::LevelArray, id.clone(), &g);
    let nonempty = s.and(g.clone(), snoc);
    let total = s.input("total");
    let terminal = s.is_zero(&g, total.clone() - len);
    let terminal = s.and(g.clone(), terminal);
    let nil = g.clone() - nonempty.clone();
    let empty_list = s.and(nil.clone(), terminal.clone());
    let initial = crate::air::header(tag::LEVEL_LIST, std::slice::from_ref(&total));
    let chain = s.digest("chain");
    s.digest_eq(&(nil - empty_list.clone()), &chain, &initial);
    s.digest_eq(
        &empty_list,
        &chain,
        &vlean_hash::level_list(&[]).unwrap().map(E::constant),
    );
    let child = s.record(Bus::LevelHash, entry, &nonempty);
    let prev = s.digest("previous");
    s.lookup(
        Bus::LevelChain,
        [prefix, total.clone()].into_iter().chain(prev.clone()),
        nonempty.clone(),
    );
    let next = s.compress(&nonempty, prev, child);
    s.digest_eq(&nonempty, &chain, &next);
    s.provide(
        Bus::LevelChain,
        [id.clone(), total].into_iter().chain(chain.clone()),
        g,
    );
    s.provide(Bus::LevelsHash, std::iter::once(id).chain(chain), terminal);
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

pub(crate) fn block_hash_airs() -> Vec<Spec> {
    let mut claim = Spec::new("bldigest", 0);
    let valid = claim.valid.clone();
    let id = claim.input("e");
    let block = claim.input("block");
    let digest = claim.digest("D");
    claim.lookup(Bus::BlockHash, [block, id].into_iter().chain(digest), valid);

    let mut specs = vec![claim, block_index(false), block_index(true)];
    specs.extend(
        [BVAR, SORT, CONST, APP, LAM, PI, LET, PROJ, NAT, STR].map(|k| block_expression(k, false)),
    );
    specs.push(block_expression(CONST, true));
    specs
}

fn block_index(snoc: bool) -> Spec {
    let mut s = Spec::new(
        if snoc {
            "block-index-snoc"
        } else {
            "block-index-nil"
        },
        0,
    );
    let g = s.valid.clone();
    let block = s.input("block");
    let slot = s.input("slot");
    s.record::<23>(Bus::Slot, slot.clone(), &g);
    let [kind, prefix, entry, len, ..] = s.record::<6>(Bus::ExprArray, block.clone(), &g);
    s.eq(g.clone(), kind, c(u32::from(snoc)));

    let (hit, index) = if snoc {
        let old_hit = s.flag(&g, "old-hit");
        let old_index = s.input("old-index");
        s.lookup(
            Bus::BlockIndex,
            [prefix, slot.clone(), old_hit.clone(), old_index.clone()],
            g.clone(),
        );
        let entry = expression(&mut s, &g, entry);
        let is_const = s.is_zero(&g, entry.kind - c(CONST));
        let equal = s.is_zero(&g, entry.fields[0].clone() - slot.clone());
        let matches = s.and(is_const, equal);
        let first = s.and(c(1) - old_hit.clone(), matches);
        let index = old_index + s.and(first.clone(), len - c(1));
        (old_hit + first, index)
    } else {
        (c(0), c(0))
    };
    s.provide(Bus::BlockIndex, [block, slot, hit, index], g);
    s
}

fn block_expression(kind: u32, member: bool) -> Spec {
    let name = if member {
        "block-digest-self".into()
    } else {
        format!("block-digest-{kind}")
    };
    let mut s = Spec::new(name, 0);
    let g = s.valid.clone();
    let id = s.input("id");
    let block = s.input("block");
    let row = expression(&mut s, &g, id.clone());
    s.eq(g.clone(), row.kind, c(kind));
    let [x, y, z] = row.fields;
    let (hash, ax) = match kind {
        BVAR | SORT | NAT | STR => (s.record(Bus::ExprHash, id.clone(), &g), c(0)),
        CONST => {
            let index = if member { s.input("index") } else { c(0) };
            s.lookup(
                Bus::BlockIndex,
                [block.clone(), x, c(u32::from(member)), index.clone()],
                g.clone(),
            );
            if member {
                let levels = s.record(Bus::LevelsHash, y, &g);
                (s.tagged(&g, tag::EXPR_SELF, &[index], &[levels]), c(0))
            } else {
                (s.record(Bus::ExprHash, id.clone(), &g), row.ax)
            }
        }
        PROJ => {
            s.lookup(
                Bus::BlockIndex,
                [block.clone(), x.clone(), c(0), c(0)],
                g.clone(),
            );
            let owner = s.record(Bus::Address, x, &g);
            let child = s.digest("child0");
            s.lookup(
                Bus::BlockHash,
                [block.clone(), z.clone()].into_iter().chain(child.clone()),
                g.clone(),
            );
            let ax = s.input("child-ax0");
            s.lookup(Bus::BlockAxioms, [block.clone(), z, ax.clone()], g.clone());
            (s.tagged(&g, tag::EXPR_PROJ, &[y], &[owner, child]), ax)
        }
        APP | LAM | PI | LET => {
            let tag = match kind {
                APP => tag::EXPR_APP,
                LAM => tag::EXPR_LAM,
                PI => tag::EXPR_PI,
                _ => tag::EXPR_LET,
            };
            let mut children = Vec::new();
            let mut sets: [E; 3] = std::array::from_fn(|_| c(0));
            for (j, child) in [x, y, z]
                .into_iter()
                .take(if kind == LET { 3 } else { 2 })
                .enumerate()
            {
                let digest = s.digest(&format!("child{j}"));
                let ax = s.input(&format!("child-ax{j}"));
                s.lookup(
                    Bus::BlockAxioms,
                    [block.clone(), child.clone(), ax.clone()],
                    g.clone(),
                );
                sets[j] = ax;
                s.lookup(
                    Bus::BlockHash,
                    [block.clone(), child].into_iter().chain(digest.clone()),
                    g.clone(),
                );
                children.push(digest);
            }
            let ax = s.input("ax");
            s.lookup(
                Bus::AxiomUnion,
                std::iter::once(ax.clone()).chain(sets),
                g.clone(),
            );
            (s.tagged(&g, tag, &[], &children), ax)
        }
        _ => unreachable!(),
    };
    // The context is supplied even for a leaf.
    s.record::<6>(Bus::ExprArray, block.clone(), &g);
    s.provide(Bus::BlockAxioms, [block.clone(), id.clone(), ax], g.clone());
    s.provide(Bus::BlockHash, [block, id].into_iter().chain(hash), g);
    s
}
