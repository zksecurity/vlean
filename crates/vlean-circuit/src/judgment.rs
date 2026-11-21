//! Judgment occurrences share the local rule buses. The digest record includes a
//! rank bound for every declaration slot reached anywhere below this node.
use crate::air::{c, Bus, Spec, D, E};
use crate::store::*;
use vlean_hash::{self as hash, tag};

fn operand(s: &mut Spec, g: &E, id: E, bound: E) -> (E, D) {
    let [rank, support, digest @ ..] = s.record::<10>(Bus::OpenExprHash, id, g);
    s.le(g, rank, bound);
    (support, digest)
}

pub(crate) fn open_hash(kind: u32) -> Spec {
    let mut s = Spec::new(format!("open-expression-{kind}"), 0);
    let g = s.valid.clone();
    let id = s.input("id");
    let node = expression(&mut s, &g, id.clone());
    s.eq(g.clone(), node.kind, c(kind));
    let bound = s.input("bound");
    s.range(&g, bound.clone());
    let [x, y, z] = node.fields;
    let mut sets = vec![];
    let hash = match kind {
        BVAR | SORT | NAT | STR => {
            s.eq(g.clone(), node.fvb, c(0));
            s.record(Bus::ExprHash, id.clone(), &g)
        }
        CONST | PROJ => {
            let owner = slot(&mut s, &g, x.clone());
            s.le(&g, owner.rank, bound.clone());
            let address = s.record(Bus::Address, x, &g);
            if kind == CONST {
                let levels = s.record(Bus::LevelsHash, y, &g);
                s.tagged(&g, tag::EXPR_CONST, &[], &[address, levels])
            } else {
                let (set, target) = operand(&mut s, &g, z, bound.clone());
                sets.push(set);
                s.tagged(&g, tag::EXPR_PROJ, &[y], &[address, target])
            }
        }
        FVAR => {
            let (set, ty) = operand(&mut s, &g, y, bound.clone());
            sets.push(set);
            s.tagged(&g, tag::EXPR_FVAR, &[x], &[ty])
        }
        APP | LAM | PI | LET => {
            let (sa, a) = operand(&mut s, &g, x, bound.clone());
            let (sb, b) = operand(&mut s, &g, y, bound.clone());
            sets.extend([sa, sb]);
            let mut children = vec![a, b];
            let tag = match kind {
                APP => tag::EXPR_APP,
                LAM => tag::EXPR_LAM,
                PI => tag::EXPR_PI,
                _ => {
                    let (sc, child) = operand(&mut s, &g, z, bound.clone());
                    sets.push(sc);
                    children.push(child);
                    tag::EXPR_LET
                }
            };
            s.tagged(&g, tag, &[], &children)
        }
        _ => unreachable!(),
    };
    if kind == FVAR {
        let singleton = s.input("singleton");
        s.lookup(
            Bus::AxiomSingleton,
            std::iter::once(singleton.clone()).chain(hash.clone()),
            g.clone(),
        );
        sets.push(singleton);
    }
    let support = match sets.as_slice() {
        [] => c(0),
        [only] => only.clone(),
        _ => {
            let support = s.input("support");
            sets.resize(3, c(0));
            s.lookup(
                Bus::AxiomUnion,
                std::iter::once(support.clone()).chain(sets),
                g.clone(),
            );
            support
        }
    };
    s.provide(
        Bus::OpenExprHash,
        [id, bound, support].into_iter().chain(hash),
        g,
    );
    s
}

pub(crate) fn opening(import: bool, kind: u32) -> Spec {
    let direction = if import { "import" } else { "export" };
    let mut s = Spec::new(format!("judgment-{direction}-{kind}"), 0);
    let g = s.valid.clone();
    let pos = s.input("position");
    let rank = if import {
        c(0)
    } else {
        let r = s.input("rank");
        s.range(&g, r.clone());
        s.lt(&g, c(0), r.clone());
        r
    };
    let left = s.input("left");
    let right = s.input("right");
    let (bus, l, r, kl, kr, msg) = if kind == 5 {
        let kl = s.input("kl");
        let kr = s.input("kr");
        for n in [&kl, &kr] {
            s.range(&g, n.clone());
        }
        (
            Bus::Leq,
            s.record(Bus::LevelHash, left.clone(), &g),
            s.record(Bus::LevelHash, right.clone(), &g),
            kl.clone(),
            kr.clone(),
            vec![left, kl, right, kr, rank],
        )
    } else {
        let bound = if import { c(0) } else { rank.clone() - c(1) };
        for id in [&left, &right] {
            let e = expression(&mut s, &g, id.clone());
            s.eq(g.clone(), e.lbr, c(0));
        }
        let bus = [Bus::Check, Bus::Infer, Bus::Red, Bus::DefEq][kind as usize - 1];
        let (ls, l) = operand(&mut s, &g, left.clone(), bound.clone());
        let (rs, r) = operand(&mut s, &g, right.clone(), bound);
        if !import && kind <= 3 {
            s.lookup(Bus::AxiomUnion, [ls.clone(), ls, rs, c(0)], g.clone());
        }
        (bus, l, r, c(0), c(0), vec![left, right, rank])
    };
    let fact = s.tagged(&g, tag::FACT, &[c(kind), kl, kr], &[l, r]);
    let address = s.tagged(&g, tag::ADDR_FACT, &[], &[fact]);
    let info = hash::hash_tagged(tag::INFO_FACT, &[], &[])
        .unwrap()
        .map(E::constant);
    let core = s.tagged(
        &g,
        tag::CORE,
        &[],
        &[address, info, crate::axiom::empty().map(E::constant)],
    );
    let occurrence = std::iter::once(pos).chain(core);
    s.lookup(Bus::BatchMode, [c(1)], g.clone());
    if import {
        s.provide_once(Bus::JudgmentImport, occurrence, g.clone());
        s.provide(bus, msg, g);
    } else {
        s.lookup(bus, msg, g.clone());
        s.provide(Bus::JudgmentExport, occurrence, g);
    }
    s
}
