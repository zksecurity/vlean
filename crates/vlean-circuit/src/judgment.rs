//! Judgment occurrences share the local rule buses. The digest record includes a
//! rank bound for every declaration slot reached anywhere below this node.
use crate::air::{c, Bus, Spec, D, E};
use crate::store::*;
use vlean_hash::{self as hash, tag};

fn operand(s: &mut Spec, g: &E, id: E, bound: E) -> D {
    let [rank, digest @ ..] = s.record::<9>(Bus::OpenExprHash, id, g);
    s.le(g, rank, bound);
    digest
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
    let hash = match kind {
        BVAR | SORT | NAT | STR => {
            s.eq(g.clone(), node.fvb, c(0));
            s.record(Bus::ExprHash, id.clone(), &g)
        }
        CONST | PROJ => {
            // Rank-zero slots are public. A private admitted slot forces declaration
            // batch mode in slot_air, which excludes judgment boundaries.
            let owner = slot(&mut s, &g, x.clone());
            s.le(&g, owner.rank, bound.clone());
            let address = s.record(Bus::Address, x, &g);
            if kind == CONST {
                let levels = s.record(Bus::LevelsHash, y, &g);
                s.tagged(&g, tag::EXPR_CONST, &[], &[address, levels])
            } else {
                let target = operand(&mut s, &g, z, bound.clone());
                s.tagged(&g, tag::EXPR_PROJ, &[y], &[address, target])
            }
        }
        FVAR => {
            let ty = operand(&mut s, &g, y, bound.clone());
            s.tagged(&g, tag::EXPR_FVAR, &[x], &[ty])
        }
        APP | LAM | PI | LET => {
            let a = operand(&mut s, &g, x, bound.clone());
            let b = operand(&mut s, &g, y, bound.clone());
            let mut children = vec![a, b];
            let tag = match kind {
                APP => tag::EXPR_APP,
                LAM => tag::EXPR_LAM,
                PI => tag::EXPR_PI,
                _ => {
                    let child = operand(&mut s, &g, z, bound.clone());
                    children.push(child);
                    tag::EXPR_LET
                }
            };
            s.tagged(&g, tag, &[], &children)
        }
        _ => unreachable!(),
    };
    s.provide(Bus::OpenExprHash, [id, bound].into_iter().chain(hash), g);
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
        let l = operand(&mut s, &g, left.clone(), bound.clone());
        let r = operand(&mut s, &g, right.clone(), bound);
        // A `DefEq` judgment crosses a boundary as a strict fact: the export needs one that
        // holds in eager-reduction mode, and the import provides it in both modes.
        if import && bus == Bus::DefEq {
            s.provide(
                Bus::DefEq,
                [left.clone(), right.clone(), c(0), rank.clone()],
                g.clone(),
            );
        }
        let msg = if bus == Bus::DefEq {
            vec![left, right, c(1), rank]
        } else {
            vec![left, right, rank]
        };
        (bus, l, r, c(0), c(0), msg)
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
