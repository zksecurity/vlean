//! Block-relative interface commitments for public inductive members.
use crate::{
    air::{c, Bus, Spec, D, E},
    store::{expression, slot, APP, BVAR, CONST, LAM, LET, NAT, PI, PROJ, SORT, STR},
};
use vlean_hash::{role, tag};

pub(crate) fn airs() -> Vec<Spec> {
    let mut specs = vec![fold(true), fold(false), rec_rule()];
    specs.extend([role::INDUCTIVE, role::CONSTRUCTOR, role::RECURSOR].map(member));
    specs.extend([BVAR, SORT, CONST, APP, LAM, PI, LET, PROJ, NAT, STR].map(term));
    specs
}

fn coordinate(s: &mut Spec) -> [E; 3] {
    ["role", "i", "j"].map(|key| s.input(key))
}

pub(crate) fn bound_root(s: &mut Spec, gate: &E, structural: D, interfaces: D) -> D {
    s.tagged(gate, tag::BLOCK_INTERFACE, &[], &[structural, interfaces])
}

fn fold(root: bool) -> Spec {
    let mut s = Spec::new(
        if root {
            vlean_cert::inductive::interfaces::CLAIM
        } else {
            "interface-step"
        },
        0,
    );
    let g = s.valid.clone();
    let rank = s.input(if root { "admission" } else { "rank" });
    let total = s.input("total");
    let position = if root { c(0) } else { s.input("position") };
    s.range(&g, total.clone());
    if root {
        // Point admission spans can be shared. Give each public inductive
        // admission rank exactly one interface root of its own.
        s.sequence(rank.clone());
        s.lookup(Bus::InterfaceAdmission, [rank.clone()], g.clone());
        let first = s.tagged(
            &g,
            tag::MEMBER_INTERFACES,
            std::slice::from_ref(&total),
            &[],
        );
        s.provide_once(
            Bus::InterfaceFold,
            [rank.clone(), total.clone(), c(0), c(0), c(0), c(0)]
                .into_iter()
                .chain(first),
            g.clone(),
        );
        let digest = s.digest("interfaces");
        let last = coordinate(&mut s);
        s.lookup(
            Bus::InterfaceFold,
            [rank.clone(), total.clone(), total]
                .into_iter()
                .chain(last)
                .chain(digest.clone()),
            g.clone(),
        );
        s.provide(Bus::InterfaceRoot, [rank].into_iter().chain(digest), g);
    } else {
        s.range(&g, position.clone());
        s.lt(&g, position.clone(), total.clone());
        let old = ["old-role", "old-i", "old-j"].map(|k| s.input(k));
        let current = coordinate(&mut s);
        let previous = s.digest("previous");
        s.lookup(
            Bus::InterfaceFold,
            [rank.clone(), total.clone(), position.clone()]
                .into_iter()
                .chain(old.clone())
                .chain(previous.clone()),
            g.clone(),
        );
        let first = s.is_zero(&g, position.clone());
        let mut equal_prefix = s.and(g.clone(), c(1) - first);
        for (prev, next) in old.into_iter().zip(current.clone()) {
            let equal = s.is_zero(&g, next.clone() - prev.clone());
            let different = s.and(equal_prefix.clone(), c(1) - equal.clone());
            s.lt(&different, prev, next);
            equal_prefix = s.and(equal_prefix, equal);
        }
        s.eq(g.clone(), equal_prefix, c(0));
        let info = s.digest("info");
        s.lookup(
            Bus::InterfaceItem,
            [rank.clone()]
                .into_iter()
                .chain(current.clone())
                .chain(info.clone()),
            g.clone(),
        );
        let item = s.tagged(&g, tag::MEMBER_INTERFACE, &current, &[info]);
        let next = s.compress(&g, previous, item);
        s.provide_once(
            Bus::InterfaceFold,
            [rank, total, position + c(1)]
                .into_iter()
                .chain(current)
                .chain(next),
            g,
        );
    }
    s
}

fn member(role: u64) -> Spec {
    let (tag, n) = match role {
        role::INDUCTIVE => (tag::INFO_IND, 5),
        role::CONSTRUCTOR => (tag::INFO_CTOR, 3),
        _ => (tag::INFO_REC, 7),
    };
    let mut s = Spec::new(format!("interface-member-{role}"), 0);
    let g = s.valid.clone();
    let rank = s.input("rank");
    let id = s.input("slot");
    let member = slot(&mut s, &g, id.clone());
    let coordinates = [c(role as u32), s.input("i"), s.input("j")];
    s.lookup(
        Bus::InterfaceCoordinate,
        [rank.clone(), id.clone()]
            .into_iter()
            .chain(coordinates.clone()),
        g.clone(),
    );
    let fields = std::iter::once(member.u)
        .chain((1..n).map(|i| s.input(&format!("field{i}"))))
        .collect::<Vec<_>>();
    s.lookup(
        Bus::InterfaceFields,
        [rank.clone(), id.clone()]
            .into_iter()
            .chain(coordinates.clone())
            .chain(fields.iter().cloned())
            .chain((n..7).map(|_| c(0))),
        g.clone(),
    );
    let ty = relative_term(&mut s, &g, rank.clone(), member.ty, "type");
    let mut info = s.tagged(&g, tag, &fields, &[member.name, ty]);
    if role == role::RECURSOR {
        s.provide_once(
            Bus::InterfaceRecFold,
            [rank.clone(), id.clone(), c(0)].into_iter().chain(info),
            g.clone(),
        );
        info = s.digest("rules");
        s.lookup(
            Bus::InterfaceRecFold,
            [rank.clone(), id, fields[6].clone()]
                .into_iter()
                .chain(info.clone()),
            g.clone(),
        );
    }
    s.provide_once(
        Bus::InterfaceItem,
        [rank].into_iter().chain(coordinates).chain(info),
        g,
    );
    s
}

fn rec_rule() -> Spec {
    let mut s = Spec::new("interface-rec-rule", 0);
    let g = s.valid.clone();
    let [rank, rec, j, ctor, fields, rhs] =
        ["rank", "rec", "j", "ctor", "fields", "rhs"].map(|key| s.input(key));
    s.lookup(
        Bus::InterfaceRule,
        [
            rank.clone(),
            rec.clone(),
            j.clone(),
            ctor.clone(),
            fields.clone(),
            rhs.clone(),
        ],
        g.clone(),
    );
    s.range(&g, j.clone());
    let address = reference(&mut s, &g, rank.clone(), ctor);
    let rhs = relative_term(&mut s, &g, rank.clone(), rhs, "rhs");
    let digest = s.tagged(&g, tag::REC_RULE, &[fields], &[address, rhs]);
    let previous = s.digest("previous");
    s.lookup(
        Bus::InterfaceRecFold,
        [rank.clone(), rec.clone(), j.clone()]
            .into_iter()
            .chain(previous.clone()),
        g.clone(),
    );
    let next = s.compress(&g, previous, digest);
    s.provide_once(
        Bus::InterfaceRecFold,
        [rank, rec, j + c(1)].into_iter().chain(next),
        g,
    );
    s
}

fn reference(s: &mut Spec, g: &E, rank: E, id: E) -> D {
    let member = slot(s, g, id.clone());
    let same = s.is_zero(g, rank.clone() - member.rank);
    let local = s.and(g.clone(), same);
    let coordinate = ["ref-role", "ref-i", "ref-j"].map(|key| s.input(key));
    s.lookup(
        Bus::InterfaceCoordinate,
        [rank, id.clone()].into_iter().chain(coordinate.clone()),
        local.clone(),
    );
    let relative = s.tagged(&local, tag::MEMBER_REFERENCE, &coordinate, &[]);
    let external = s.record::<8>(Bus::Address, id, &(g.clone() - local.clone()));
    std::array::from_fn(|i| {
        external[i].clone() + s.and(local.clone(), relative[i].clone() - external[i].clone())
    })
}

fn relative_term(s: &mut Spec, g: &E, rank: E, expr: E, field: &str) -> D {
    let digest = s.digest(field);
    s.lookup(
        Bus::InterfaceExpr,
        [rank, expr].into_iter().chain(digest.clone()),
        g.clone(),
    );
    digest
}

fn term(kind: u32) -> Spec {
    let mut s = Spec::new(format!("interface-expression-{kind}"), 0);
    let g = s.valid.clone();
    let rank = s.input("rank");
    let id = s.input("id");
    let node = expression(&mut s, &g, id.clone());
    s.eq(g.clone(), node.kind, c(kind));
    let [x, y, z] = node.fields;
    let digest = match kind {
        BVAR | SORT | NAT | STR => s.record(Bus::ExprHash, id.clone(), &g),
        CONST => {
            let address = reference(&mut s, &g, rank.clone(), x);
            let levels = s.record(Bus::LevelsHash, y, &g);
            s.tagged(&g, tag::EXPR_CONST, &[], &[address, levels])
        }
        PROJ => {
            let structure = reference(&mut s, &g, rank.clone(), x);
            let target = relative_term(&mut s, &g, rank.clone(), z, "child0");
            s.tagged(&g, tag::EXPR_PROJ, &[y], &[structure, target])
        }
        _ => {
            let (tag, count) = match kind {
                APP => (tag::EXPR_APP, 2),
                LAM => (tag::EXPR_LAM, 2),
                PI => (tag::EXPR_PI, 2),
                LET => (tag::EXPR_LET, 3),
                _ => unreachable!(),
            };
            let children = [x, y, z]
                .into_iter()
                .take(count)
                .enumerate()
                .map(|(i, child)| {
                    relative_term(&mut s, &g, rank.clone(), child, &format!("child{i}"))
                })
                .collect::<Vec<_>>();
            s.tagged(&g, tag, &[], &children)
        }
    };
    s.provide(Bus::InterfaceExpr, [rank, id].into_iter().chain(digest), g);
    s
}
