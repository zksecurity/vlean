use vlean_hash::{self as hash, tag};

use crate::air::{c, Bus, Row, Spec, E};
use crate::rule::declaration;
use crate::store::*;

pub(crate) fn imports_air() -> Spec {
    let mut s = Spec::new("imports", 8);
    let g = s.valid.clone();
    let id = s.input("slot");
    let core = s.digest("core");
    let prev = s.digest("previous");
    let acc = s.digest("accumulator");
    let step = s.compress(&g, prev.clone(), core.clone());
    s.digest_eq(&g, &acc, &step);
    s.digest_eq(&(c(1) - g.clone()), &acc, &prev);
    let remaining = s.input("remaining");
    s.range(&c(1), remaining.clone());
    s.eq_at(
        Row::Transition,
        c(1),
        remaining.next(),
        remaining.clone() - g.clone(),
    );
    s.eq_at(Row::Last, c(1), remaining.clone(), g.clone());
    let empty = s.is_zero(&c(1), remaining.clone());
    let empty_digest = hash::import_fold(&[]).unwrap();
    let empty_header = hash::header(tag::IMPORTS, &[0]).unwrap();
    // When empty is set, remaining is zero, so this correction is constant.
    let correction = hash::to_u32s(&std::array::from_fn(|i| empty_digest[i] - empty_header[i]));
    let initial = crate::air::header(tag::IMPORTS, std::slice::from_ref(&remaining));
    for i in 0..8 {
        let start = initial[i].clone() + empty.clone().scale(correction[i]);
        s.eq_at(Row::First, c(1), prev[i].clone(), start);
        s.eq_at(Row::Transition, c(1), prev[i].next(), acc[i].clone());
        s.eq_at(Row::Last, c(1), acc[i].clone(), s.pv(i));
    }
    let judgment = s.flag(&g, "judgment");
    let j = s.and(g.clone(), judgment);
    let g = g - j.clone();
    s.lookup(
        Bus::JudgmentImport,
        std::iter::once(remaining).chain(core.clone()),
        j,
    );
    s.lookup(Bus::DeclarationImportOccurrence, [id.clone()], g.clone());
    let message = std::iter::once(id).chain(core);
    s.lookup(Bus::VerifiedImport, message.clone(), g.clone());
    s.provide(Bus::ImportCore, message, g);
    s
}

pub(crate) fn import_opening(kind: u32) -> Spec {
    let mut s = Spec::new(format!("import-opening-{kind}"), 0);
    let g = s.valid.clone();
    let id = s.input("slot");
    let slot = slot(&mut s, &g, id.clone());
    s.eq(g.clone(), slot.rank, c(0));
    s.eq(g.clone(), slot.kind, c(kind));
    let u = s.input("u");
    s.eq(g.clone(), slot.u.clone(), u.clone());
    let ty_hash = s.digest("type");
    let addr = s.digest("address");
    let ax = s.digest("axioms");
    let info = s.digest("info");
    s.digest_eq(&g, &slot.address, &addr);
    let [_, _, a, b, c0, d, e, f, h, i] = s.record(Bus::AxiomSet, slot.ax, &g);
    s.digest_eq(&g, &ax, &[a, b, c0, d, e, f, h, i]);
    let value = (kind == DEF).then(|| s.digest("value-digest"));
    let computed = match kind {
        AXIOM | DEF | THM => {
            let (computed_addr, info) = declaration(
                &mut s,
                &g,
                kind,
                u.clone(),
                slot.name,
                ty_hash.clone(),
                value.clone(),
            );
            s.digest_eq(&g, &addr, &computed_addr);
            info
        }
        OPAQUE => s.tagged(
            &g,
            tag::INFO_OPAQUE,
            std::slice::from_ref(&u),
            std::slice::from_ref(&ty_hash),
        ),
        QUOT..=QUOT_IND => {
            let m = &hash::quotient::package().members[(kind - QUOT) as usize];
            s.eq(g.clone(), u.clone(), c(m.universes as u32));
            for (actual, expected) in [
                (&addr, m.hashes.address),
                (&ty_hash, m.ty),
                (&ax, crate::axiom::empty()),
                (&slot.name, m.name),
            ] {
                s.digest_eq(&g, actual, &expected.map(E::constant));
            }
            m.hashes.info.map(E::constant)
        }
        IND | CTOR | REC => {
            let names: &[&str] = match kind {
                IND => &["num_params", "num_indices", "num_ctors", "is_rec"],
                CTOR => &["num_params", "num_fields"],
                _ => &[
                    "num_params",
                    "num_indices",
                    "num_motives",
                    "num_minors",
                    "k",
                    "num_rules",
                ],
            };
            let mut scalars = vec![u.clone()];
            for &name in names {
                let field = s.input(name);
                if name == "k" || name == "is_rec" {
                    s.boolean(g.clone(), field.clone());
                } else {
                    s.range(&g, field.clone());
                }
                scalars.push(field);
            }
            if kind == REC {
                let chain = s.digest("rule-chain");
                s.provide(
                    Bus::RecData,
                    [
                        id.clone(),
                        scalars[1].clone() + scalars[3].clone() + scalars[4].clone(),
                        scalars[2].clone(),
                        c(0),
                    ],
                    g.clone(),
                );
                let has_k = s.and(g.clone(), scalars[5].clone());
                s.provide(Bus::RecK, [id.clone(), scalars[1].clone(), c(0)], has_k);
                let seed = s.tagged(&g, tag::INFO_REC, &scalars, std::slice::from_ref(&ty_hash));
                s.lookup(
                    Bus::RecChain,
                    [id.clone(), scalars[6].clone()]
                        .into_iter()
                        .chain(seed)
                        .chain(chain.clone()),
                    g.clone(),
                );
                chain
            } else {
                let bus = if kind == IND {
                    Bus::IndData
                } else {
                    Bus::CtorData
                };
                s.provide(
                    bus,
                    std::iter::once(id.clone())
                        .chain(scalars[1..].iter().cloned())
                        .chain([c(0)]),
                    g.clone(),
                );
                s.tagged(
                    &g,
                    if kind == IND {
                        tag::INFO_IND
                    } else {
                        tag::INFO_CTOR
                    },
                    &scalars,
                    std::slice::from_ref(&ty_hash),
                )
            }
        }
        _ => unreachable!(),
    };
    s.digest_eq(&g, &computed, &info);
    let core = s.tagged(&g, tag::CORE, &[], &[addr.clone(), info, ax]);
    let message = std::iter::once(id.clone()).chain(core);
    s.lookup(Bus::ImportCore, message.clone(), g.clone());
    s.provide(Bus::VerifiedImport, message, g.clone());
    s.provide(
        Bus::Address,
        std::iter::once(id.clone()).chain(addr),
        g.clone(),
    );
    s.provide(Bus::Imported, [id.clone()], g.clone());
    let bind_type = s.flag(&g, "bind-type");
    let ty = s.and(g.clone(), bind_type);
    s.lookup(
        Bus::ExprHash,
        std::iter::once(slot.ty.clone()).chain(ty_hash),
        ty.clone(),
    );
    s.provide(Bus::ConstType, [id.clone(), u, slot.ty, c(0)], ty);
    let bind_value = s.flag(&g, "bind-value");
    if let Some(value) = value {
        let val = s.and(g.clone(), bind_value);
        s.eq(val.clone(), slot.has_value, c(1));
        s.lookup(
            Bus::ExprHash,
            std::iter::once(slot.value.clone()).chain(value),
            val.clone(),
        );
        s.provide(Bus::ConstValue, [id, slot.value, c(0)], val);
    } else {
        s.eq(g, bind_value, c(0));
    }
    s
}

pub(crate) fn recursor_chain() -> Spec {
    let mut s = Spec::new("recursor-rule-chain", 0);
    let g = s.valid.clone();
    let id = s.input("slot");
    let index = s.input("index");
    s.range(&g, index.clone());
    let seed = s.digest("seed");
    let out = s.digest("chain");
    let first = s.is_zero(&g, index.clone());
    let start = s.and(g.clone(), first);
    let more = g.clone() - start.clone();
    s.digest_eq(&start, &out, &seed);
    let previous = s.digest("previous");
    let item = s.digest("rule");
    s.lookup(
        Bus::RecChain,
        [id.clone(), index.clone() - c(1)]
            .into_iter()
            .chain(seed.clone())
            .chain(previous.clone()),
        more.clone(),
    );
    let hash = s.compress(&more, previous, item.clone());
    s.digest_eq(&more, &out, &hash);
    s.provide(
        Bus::RecItem,
        [id.clone(), index.clone() - c(1)].into_iter().chain(item),
        more,
    );
    // Every item must occur on a complete chain consumed by an import opening.
    s.provide_once(
        Bus::RecChain,
        [id, index].into_iter().chain(seed).chain(out),
        g,
    );
    s
}

pub(crate) fn exports_air() -> Spec {
    let mut s = Spec::new("exports", 8);
    let g = s.valid.clone();
    s.eq_at(Row::First, c(1), g.clone(), c(1));
    s.eq_at(Row::Transition, c(1), g.next(), c(0));
    let mode = s.flag(&g, "judgment-mode");
    s.provide(Bus::BatchMode, [mode], g.clone());
    let n = s.input("count");
    s.range(&g, n.clone());
    let wanted: [_; 8] = std::array::from_fn(|i| s.pv(i));
    let empty = s.is_zero(&g, n.clone());
    let empty_gate = s.and(g.clone(), empty);
    s.digest_eq(&empty_gate, &wanted, &hash::export_empty().map(E::constant));
    s.lookup(
        Bus::ExportTree,
        [c(0), n].into_iter().chain(wanted),
        g - empty_gate,
    );
    s
}

pub(crate) fn export_leaf() -> Spec {
    let mut s = Spec::new("export-leaf", 0);
    let g = s.valid.clone();
    let index = s.input("index");
    s.range(&g, index.clone());
    let slot = s.input("slot");
    let judgment = s.flag(&g, "judgment");
    let j = s.and(g.clone(), judgment);
    let core = s.digest("core");
    s.lookup(
        Bus::DeclarationExportOccurrence,
        [slot.clone()],
        g.clone() - j.clone(),
    );
    s.lookup(
        Bus::ExportCore,
        std::iter::once(slot).chain(core.clone()),
        g.clone() - j.clone(),
    );
    s.lookup(
        Bus::JudgmentExport,
        std::iter::once(index.clone()).chain(core.clone()),
        j,
    );
    s.provide(Bus::ExportTree, [index, c(1)].into_iter().chain(core), g);
    s
}

pub(crate) fn export_node() -> Spec {
    let mut s = Spec::new("export-node", 0);
    let g = s.valid.clone();
    let start = s.input("start");
    let count = s.input("count");
    let left_count = s.input("left-count");
    for field in [&start, &count, &left_count] {
        s.range(&g, field.clone());
    }
    s.range(&g, start.clone() + count.clone());
    s.lookup(Bus::Power, [left_count.clone()], g.clone());
    s.lt(&g, left_count.clone(), count.clone());
    s.le(&g, count.clone() - left_count.clone(), left_count.clone());
    let left = s.digest("left");
    let right = s.digest("right");
    s.lookup(
        Bus::ExportTree,
        [start.clone(), left_count.clone()]
            .into_iter()
            .chain(left.clone()),
        g.clone(),
    );
    s.lookup(
        Bus::ExportTree,
        [
            start.clone() + left_count.clone(),
            count.clone() - left_count,
        ]
        .into_iter()
        .chain(right.clone()),
        g.clone(),
    );
    let root = s.tagged(&g, tag::EXPORT_NODE, &[], &[left, right]);
    s.provide(Bus::ExportTree, [start, count].into_iter().chain(root), g);
    s
}

pub(crate) fn powers() -> Spec {
    let mut s = Spec::new("powers-of-two", 0);
    let g = s.valid.clone();
    let x = s.input("power");
    let mut found = c(0);
    for i in 0..28 {
        found = found + s.is_zero(&g, x.clone() - c(1 << i));
    }
    s.eq(g.clone(), found, c(1));
    s.provide(Bus::Power, [x], g);
    s
}

pub(crate) fn empty_import_row(previous: hash::Digest) -> crate::air::Inputs {
    let mut row = crate::air::Inputs::default();
    for (i, &value) in previous.iter().enumerate() {
        row.insert(format!("previous.{i}"), value);
        row.insert(format!("accumulator.{i}"), value);
    }
    row
}
