//! Controls of the `tables` rules (`docs/nested-public/tables.md`): per rule, an accepted control and
//! a rejected control built with `super::harness::Rows`, one block's tables end to end, and
//! `blockTables` with `structProjBodies` against their `vlean-conleche` mirrors.
use vlean_circuit::air::Bus;
use vlean_conleche::classes::{BlockShape, MemberShape};
use vlean_conleche::env::ConstantVal;
use vlean_conleche::expr::{self as cl, Expr as Cl};
use vlean_conleche::install::block_tables;
use vlean_conleche::level::Level as ClLevel;

use super::harness::air_of;
use super::np_recursor::{concat, named, store, store_all, Block, H_N_P};
use super::*;

/// The rules of `docs/nested-public/tables.json` that this module controls.
pub(super) const COVERED: &[&str] = &[
    "np-tables-tables-nil",
    "np-tables-tables-struct",
    "np-tables-tables-skip-index",
    "np-tables-tables-skip-ctors",
    "np-tables-pb-step",
    "np-tables-pb-nil",
    "np-tables-proj",
    "np-tables-projbody-nil",
    "np-tables-projbody-step",
    "np-tables-res-sort",
    "np-tables-res-bvar",
    "np-tables-res-const",
    "np-tables-res-app",
    "np-tables-res-pi",
    "np-tables-res-lam",
    "np-tables-res-let",
    "np-tables-res-proj",
    "np-tables-res-nat",
    "np-tables-res-str",
    "np-tables-projall-nil",
    "np-tables-projall-step",
    "np-tables-done",
];

const MISSING: &str = "missing structural premise NestedPublic(";
const MEM: [&str; 5] = ["m_slot", "m_n_idx", "m_n_ctors", "m_ty", "m_ty_r"];

/// Indices into [`Block::hdr`].
const H_K: usize = 4;
const H_N_TBLS: usize = 11;

/// A member of a test block: its slot, index count, and constructors (slot, fields,
/// representation type).
#[derive(Clone)]
struct Member {
    slot: u64,
    n_idx: u64,
    ctors: Vec<(u64, u64, Cl)>,
}

/// `NpMem(K, t, …)` of member `t` (former type `Sort 0` in both readings), stated by hand.
fn mem_values(b: &mut Block, m: &Member) -> [u64; 5] {
    let ty = b.rows.sort_zero();
    [m.slot, m.n_idx, m.ctors.len() as u64, ty, ty]
}

/// The rows deriving `NpTables(K, 0, 0)` for `members`, the header's `k` and `nTbls` set from
/// them; returns the tables' bodies (con-leche terms) or `None` where a structure-like member's
/// constructor type is too short (no row derives a table then).
fn tables_rows(b: &mut Block, members: &[Member]) -> Option<Vec<Vec<Cl>>> {
    tables_rows_extra(b, members, 0)
}

/// [`tables_rows`] with the header claiming `extra` tables more than the members give.
fn tables_rows_extra(b: &mut Block, members: &[Member], extra: u64) -> Option<Vec<Vec<Cl>>> {
    let n_p = b.hdr[H_N_P];
    // Each table's bodies, computed first so that the header knows `nTbls`.
    let mut tables = Vec::new();
    for m in members {
        if let ([(_, nf, ty)], 0) = (m.ctors.as_slice(), m.n_idx) {
            let (_, r) = cl::strip_pis(n_p, ty)?;
            let mut vs: Vec<Cl> = (0..n_p).map(|k| cl::bvar(n_p - k)).collect();
            vs.reverse();
            tables.push(bodies(&vs, *nf, 0, &r, m.slot)?);
        }
    }
    b.hdr[H_K] = members.len() as u64;
    b.hdr[H_N_TBLS] = tables.len() as u64 + extra;
    b.assume_hdr(&[]);
    let hdr = b.hdr_fields();
    b.row("np-tables-tables-nil", &hdr);
    let mut i = tables.len() as u64;
    for (t, m) in members.iter().enumerate().rev() {
        let t = t as u64;
        let values = mem_values(b, m);
        b.assume(Bus::NpMem, &[&[t][..], &values].concat());
        let mut fields = vec![("t", t)];
        fields.extend(named(&MEM, &values));
        match (m.ctors.as_slice(), m.n_idx) {
            ([(c_slot, nf, ty)], 0) => {
                i -= 1;
                fields.push(("i", i));
                struct_rows(b, m.slot, t, i, *c_slot, *nf, ty, &mut fields);
                b.row("np-tables-tables-struct", &fields);
            }
            ([_], _) => {
                fields.push(("i", i));
                b.row("np-tables-tables-skip-index", &fields);
            }
            _ => {
                fields.push(("i", i));
                b.row("np-tables-tables-skip-ctors", &fields);
            }
        }
    }
    Some(tables)
}

/// `structProjBodiesGo T vs k i e`, con-leche's reading (for the expected bodies).
fn bodies(vs: &[Cl], k: u64, i: u64, e: &Cl, t: u64) -> Option<Vec<Cl>> {
    vlean_conleche::install::struct_proj_bodies_go(t, vs, k, i, e)
}

/// The premises of `tables-struct` for member `t` (slot `slot`), table `i`, constructor
/// `c_slot` with `nf` fields and representation type `ty`, and the `pb` chain.
#[allow(clippy::too_many_arguments)]
fn struct_rows(
    b: &mut Block,
    slot: u64,
    t: u64,
    i: u64,
    c_slot: u64,
    nf: u64,
    ty: &Cl,
    fields: &mut Vec<(&'static str, u64)>,
) {
    let n_p = b.hdr[H_N_P];
    let ty_id = store(&mut b.rows, ty);
    b.assume(Bus::NpCtorE, &[t, 0, c_slot, nf, ty_id, ty_id]);
    b.assume(Bus::NpTbl, &[i, t, c_slot, nf]);
    let (pre, r) = cl::strip_pis(n_p, ty).unwrap();
    let (pre_id, r_id) = (store_all(&mut b.rows, &pre), store(&mut b.rows, &r));
    b.rows.assume(Bus::NpStrip, &[ty_id, n_p, pre_id, r_id]);
    let ps: Vec<Cl> = (0..n_p).map(|k| cl::bvar(n_p - k)).collect();
    let ps_id = store_all(&mut b.rows, &ps);
    b.rows.assume(Bus::NpBvarSeq, &[ps_id, n_p + 1]);
    let vs: Vec<Cl> = ps.iter().rev().cloned().collect();
    let vs_id = reverse_rows(b, &ps);
    pb_rows(b, slot, &vs, nf, 0, &r, i, t, c_slot);
    fields.extend(b.hdr_fields());
    fields.extend([
        ("c_slot", c_slot),
        ("c_nf", nf),
        ("c_ty", ty_id),
        ("c_ty_r", ty_id),
        ("pre", pre_id),
        ("r", r_id),
        ("ps", ps_id),
        ("vs", vs_id),
    ]);
}

/// The `ArrayReverse` rows of `xs`; returns the reversed array's id.
fn reverse_rows(b: &mut Block, xs: &[Cl]) -> u64 {
    let ids: Vec<_> = xs.iter().map(|x| store(&mut b.rows, x)).collect();
    let nil = b.rows.exprs(&[]);
    b.rows.row("reverse-nil", &[("xs", nil)]);
    let mut out = nil;
    for len in 1..=ids.len() {
        let (xs_id, p) = (b.rows.exprs(&ids[..len]), b.rows.exprs(&ids[..len - 1]));
        let prev: Vec<_> = ids[..len - 1].iter().rev().copied().collect();
        let x = ids[len - 1];
        let args = b.rows.exprs(&[x]);
        out = concat(&mut b.rows, &[x], &prev);
        let prev_id = b.rows.exprs(&prev);
        b.rows.row(
            "reverse-snoc",
            &[
                ("xs", xs_id),
                ("p", p),
                ("x", x),
                ("prev", prev_id),
                ("out", out),
                ("args", args),
                ("nil", nil),
            ],
        );
    }
    out
}

/// The `pb` rows of `structProjBodiesGo T vs k i e` for table `tb` (member `member`,
/// constructor `ctor`), with the bodies stated by hand as the table's (`NpTblBody`).
#[allow(clippy::too_many_arguments)]
fn pb_rows(
    b: &mut Block,
    t: u64,
    vs: &[Cl],
    k: u64,
    i: u64,
    e: &Cl,
    tb: u64,
    member: u64,
    ctor: u64,
) {
    let (vs_id, e_id) = (store_all(&mut b.rows, vs), store(&mut b.rows, e));
    let base = [
        ("struct_c", t),
        ("vs", vs_id),
        ("i", i),
        ("rest", e_id),
        ("tb", tb),
    ];
    if k == 0 {
        let fields = [&base[..], &[("member", member), ("ctor", ctor)]].concat();
        b.row("np-tables-pb-nil", &fields);
        return;
    }
    let Cl::ForallE(fdom, body) = e else {
        unreachable!("the caller checked the telescope")
    };
    let p = cl::proj(t, i, cl::bvar(0));
    let mut vs2 = vec![p.clone()];
    vs2.extend(vs.iter().cloned());
    let p_id = store(&mut b.rows, &p);
    let vs_ids: Vec<_> = vs.iter().map(|x| store(&mut b.rows, x)).collect();
    let vs2_id = concat(&mut b.rows, &[p_id], &vs_ids);
    pb_rows(b, t, &vs2, k - 1, i + 1, body, tb, member, ctor);
    let bd = cl::instantiate_lift(fdom, vs, 0);
    let ids = [
        store(&mut b.rows, fdom),
        store(&mut b.rows, body),
        store(&mut b.rows, &bd),
    ];
    b.rows.assume(Bus::NpInstLift, &[ids[0], vs_id, 0, ids[2]]);
    b.assume(Bus::NpTblBody, &[tb, i, ids[2]]);
    let (b0, nil) = (b.rows.bvar(0), b.rows.exprs(&[]));
    let one = b.rows.exprs(&[p_id]);
    let mut fields = base.to_vec();
    fields.extend([
        ("k", k),
        ("fdom", ids[0]),
        ("body", ids[1]),
        ("p", p_id),
        ("b0", b0),
        ("nil", nil),
        ("one", one),
        ("vs2", vs2_id),
        ("bd", ids[2]),
    ]);
    b.row("np-tables-pb-step", &fields);
}

/// A block with `nP = 1` and two members: a structure `Nat` whose constructor `Nat.zero` has
/// type `Π (A : Sort 0) (x : A) (y : Sort 0), Nat`, and an indexed member `Nat.succ` with one
/// constructor.
fn block_members(b: &Block) -> Vec<Member> {
    let [nat, zero, succ, rec] = b.slots;
    let ty = cl::pi(
        cl::sort0(),
        cl::pi(cl::bvar(0), cl::pi(cl::sort0(), cl::cnst(nat, vec![]))),
    );
    vec![
        Member {
            slot: nat,
            n_idx: 0,
            ctors: vec![(zero, 2, ty.clone())],
        },
        Member {
            slot: succ,
            n_idx: 1,
            ctors: vec![(rec, 0, ty)],
        },
    ]
}

fn with_params(n_p: u64) -> Block {
    let mut b = Block::new();
    b.hdr[H_N_P] = n_p;
    b
}

#[test]
fn tables() {
    let m = Mutations::new();
    // Accepted: a structure (`struct`) and an indexed member (`skip-index`), and a member with
    // two constructors (`skip-ctors`).
    let mut b = with_params(1);
    let mut members = block_members(&b);
    let (zero, succ) = (b.slots[1], b.slots[2]);
    let ty = members[0].ctors[0].2.clone();
    members.push(Member {
        slot: b.slots[3],
        n_idx: 0,
        ctors: vec![(zero, 0, ty.clone()), (succ, 0, ty)],
    });
    tables_rows(&mut b, &members).unwrap();
    b.rows.accept(&m);
    // Rejected: the structure-like member skipped, by either `none` case of `structCtor?`.
    for (rule, reason) in [
        ("np-tables-tables-skip-index", "member is structure-like"),
        ("np-tables-tables-skip-ctors", "has one constructor"),
    ] {
        let mut b = with_params(1);
        let members = block_members(&b);
        tables_rows(&mut b, &members).unwrap();
        let row = b.rows.remove("np-tables-tables-struct", 0);
        let mut fields: Vec<(&str, u64)> = ["block", "first", "t"]
            .iter()
            .chain(MEM.iter())
            .map(|&name| (name, number(&row, name)))
            .collect();
        fields.push(("i", 1));
        b.rows.row(rule, &fields);
        b.rows.reject(
            &m,
            reason,
            Expect::Air(air_of(&m, rule)),
            "skip at a structure",
        );
    }
    // Rejected: a header claiming one table more than the members give: the chain closes past
    // the members at `nTbls = 2`, which the last member's step (at table 1) does not reach.
    let mut b = with_params(1);
    let members = block_members(&b);
    tables_rows_extra(&mut b, &members, 1).unwrap();
    b.rows.reject(
        &m,
        &format!("{MISSING}NpTables("),
        Expect::Bus(Bus::NpTables),
        "tables closed at a count the members do not give",
    );
}

fn number(row: &vlean_cert::RuleInstance, name: &str) -> u64 {
    match row.fields[name] {
        vlean_cert::Field::Integer(v) => v,
        _ => unreachable!(),
    }
}

#[test]
fn pb() {
    let m = Mutations::new();
    // Rejected: a step at `k = 0` (the source's first arm, `| 0, _, _ => some []`, decides
    // it), with every premise stated, its `k - 1` included.
    let mut b = with_params(1);
    let (nat, s0, b0, nil) = (
        b.slots[0],
        b.rows.sort_zero(),
        b.rows.bvar(0),
        b.rows.exprs(&[]),
    );
    let (rest, p) = (b.rows.pi(s0, s0), b.rows.proj(nat, 0, b0));
    let one = b.rows.exprs(&[p]);
    let vs2 = concat(&mut b.rows, &[p], &[]);
    b.rows.assume(Bus::NpInstLift, &[s0, nil, 0, s0]);
    b.assume(Bus::NpTblBody, &[0, 0, s0]);
    // `0 - 1` in BabyBear (`p = 15·2^27 + 1`).
    let below = 15 * (1 << 27);
    b.assume(Bus::NpProjBodies, &[nat, vs2, below, 1, s0, 0]);
    b.row(
        "np-tables-pb-step",
        &[
            ("struct_c", nat),
            ("vs", nil),
            ("k", 0),
            ("i", 0),
            ("rest", rest),
            ("tb", 0),
            ("fdom", s0),
            ("body", s0),
            ("p", p),
            ("b0", b0),
            ("nil", nil),
            ("one", one),
            ("vs2", vs2),
            ("bd", s0),
        ],
    );
    b.rows.reject(
        &m,
        "at no field",
        Expect::Bus(Bus::Range12),
        "pb-step at k = 0",
    );
    let mut b = with_params(1);
    let members = block_members(&b);
    tables_rows(&mut b, &members).unwrap();
    b.rows.accept(&m);
    // Rejected: a field's substitute projecting another field (`structProjArgP T i`).
    let mut b = with_params(1);
    let members = block_members(&b);
    tables_rows(&mut b, &members).unwrap();
    let (nat, b0) = (b.slots[0], b.rows.bvar(0));
    let other = b.rows.proj(nat, 7, b0);
    b.rows.set("np-tables-pb-step", 0, "p", other);
    b.rows.reject(
        &m,
        "shape mismatch",
        Expect::Air(air_of(&m, "np-tables-pb-step")),
        "pb at another field",
    );
    // Rejected: the telescope ended early (`pb-nil` before the last field).
    let mut b = with_params(1);
    let [_, zero, ..] = b.slots;
    let nil = b.rows.exprs(&[]);
    let e = b.rows.sort_zero();
    b.assume(Bus::NpTbl, &[0, 0, zero, 2]);
    b.row(
        "np-tables-pb-nil",
        &[
            ("struct_c", zero),
            ("vs", nil),
            ("i", 1),
            ("rest", e),
            ("tb", 0),
            ("member", 0),
            ("ctor", zero),
        ],
    );
    b.rows.reject(
        &m,
        &format!("{MISSING}NpTbl("),
        Expect::Bus(Bus::NpTbl),
        "pb-nil before the last field",
    );
}

/// The `ResolvesAt` rows of `e` at view level `lvl`; constants and projections resolve by
/// `NpViewAny` facts at level 0 and literals by `NpLit`, stated by hand.
fn res_rows(b: &mut Block, lvl: u64, e: u64) {
    let node = b.rows.expr(e).node.clone();
    let base = [("lvl", lvl), ("e", e)];
    let (rule, extra): (&str, Vec<(&'static str, u64)>) = match node {
        ExprNode::Sort { .. } => ("np-tables-res-sort", vec![]),
        ExprNode::Bvar { .. } => ("np-tables-res-bvar", vec![]),
        ExprNode::Const { slot, .. }
        | ExprNode::Proj {
            structure: slot, ..
        } => {
            let ty = b.rows.sort_zero();
            b.assume(Bus::NpViewAny, &[0, slot, 0, ty]);
            let view = vec![("vl", 0), ("arity", 0), ("vty", ty)];
            if let ExprNode::Proj { target, .. } = node {
                res_rows(b, lvl, target);
                let mut view = view;
                view.push(("x", target));
                ("np-tables-res-proj", view)
            } else {
                ("np-tables-res-const", view)
            }
        }
        ExprNode::App {
            function: x,
            argument: y,
        } => {
            res_rows(b, lvl, x);
            res_rows(b, lvl, y);
            ("np-tables-res-app", vec![("a", x), ("b", y)])
        }
        ExprNode::Pi { domain: x, body: y } | ExprNode::Lam { domain: x, body: y } => {
            res_rows(b, lvl, x);
            res_rows(b, lvl, y);
            let rule = if matches!(node, ExprNode::Pi { .. }) {
                "np-tables-res-pi"
            } else {
                "np-tables-res-lam"
            };
            (rule, vec![("a", x), ("b", y)])
        }
        ExprNode::Let { ty, value, body } => {
            for x in [ty, value, body] {
                res_rows(b, lvl, x);
            }
            (
                "np-tables-res-let",
                vec![("t", ty), ("v", value), ("b", body)],
            )
        }
        ExprNode::Nat { .. } | ExprNode::Str { .. } => {
            let nat = matches!(node, ExprNode::Nat { .. });
            let slot = b.slots[0];
            b.assume(Bus::NpLit, &[u64::from(!nat), slot]);
            let rule = if nat {
                "np-tables-res-nat"
            } else {
                "np-tables-res-str"
            };
            (rule, vec![("slot", slot)])
        }
        ExprNode::Fvar { .. } => unreachable!("no fvar resolves"),
    };
    b.row(rule, &[&base[..], &extra].concat());
}

/// A term using every `ResolvesAt` constructor.
fn all_kinds(b: &mut Block) -> u64 {
    let r = &mut b.rows;
    let nat = b.slots[0];
    let (s, x) = (r.sort_zero(), r.bvar(0));
    let lnil = r.levels(&[]);
    let k = r.cnst(nat, lnil);
    let n = r.nat(3);
    let st = r.node(ExprNode::Str { value: "a".into() });
    let p = r.proj(nat, 0, x);
    let ap = r.app(k, n);
    let ap = r.app(ap, st);
    let lam = r.lam(s, p);
    let le = r.let_(s, ap, lam);
    r.pi(s, le)
}

#[test]
fn res() {
    let m = Mutations::new();
    let mut b = Block::new();
    let e = all_kinds(&mut b);
    res_rows(&mut b, 2, e);
    b.rows.accept(&m);
    // Rejected: a constant resolved through a view fact of a later view.
    let mut b = Block::new();
    let (nat, lnil) = (b.slots[0], b.rows.levels(&[]));
    let (k, ty) = (b.rows.cnst(nat, lnil), b.rows.sort_zero());
    b.assume(Bus::NpViewAny, &[1, nat, 0, ty]);
    b.row(
        "np-tables-res-const",
        &[("lvl", 0), ("e", k), ("vl", 1), ("arity", 0), ("vty", ty)],
    );
    b.rows.reject(
        &m,
        "reads a later view",
        Expect::Bus(Bus::Range12),
        "res-const at a later view",
    );
    // Rejected: a projection without the view of its structure constant, a literal without
    // its support.
    let mut b = Block::new();
    let (nat, x) = (b.slots[0], b.rows.bvar(0));
    let p = b.rows.proj(nat, 0, x);
    b.row("np-tables-res-bvar", &[("lvl", 2), ("e", x)]);
    let ty = b.rows.sort_zero();
    let view = [("vl", 0), ("arity", 0), ("vty", ty)];
    b.row(
        "np-tables-res-proj",
        &[&[("lvl", 2), ("e", p), ("x", x)][..], &view].concat(),
    );
    b.rows.reject(
        &m,
        &format!("{MISSING}NpViewAny("),
        Expect::Bus(Bus::NpViewAny),
        "res-proj without the view",
    );
    // Rejected: a projection whose resolved target is not its own.
    let mut b = Block::new();
    let (nat, x) = (b.slots[0], b.rows.bvar(0));
    let (p, s0) = (b.rows.proj(nat, 0, x), b.rows.sort_zero());
    b.assume(Bus::NpViewAny, &[0, nat, 0, s0]);
    b.row("np-tables-res-sort", &[("lvl", 2), ("e", s0)]);
    b.row(
        "np-tables-res-proj",
        &[
            ("lvl", 2),
            ("e", p),
            ("x", s0),
            ("vl", 0),
            ("arity", 0),
            ("vty", s0),
        ],
    );
    b.rows.reject(
        &m,
        "shape mismatch",
        Expect::Air(air_of(&m, "np-tables-res-proj")),
        "res-proj at another target",
    );
    let mut b = Block::new();
    let (nat, n) = (b.slots[0], b.rows.nat(5));
    b.row("np-tables-res-nat", &[("lvl", 2), ("e", n), ("slot", nat)]);
    b.rows.reject(
        &m,
        &format!("{MISSING}NpLit("),
        Expect::Bus(Bus::NpLit),
        "res-nat without its support",
    );
}

/// The `projbody` rows of table `tb` over `bodies`, `proj`, and the facts they read.
fn proj_rows(b: &mut Block, tb: u64, member: u64, slot: u64, ctor: u64, bodies: &[Cl]) {
    proj_rows_skip(b, tb, member, slot, ctor, bodies, &[]);
}

/// [`proj_rows`] without the bodies' `NpNoFv`, `NpLpIn` or `NpLBB` facts where `skip` holds them,
/// or with their `NpRes` stated by hand (`skip` holds `NpRes`).
fn proj_rows_skip(
    b: &mut Block,
    tb: u64,
    member: u64,
    slot: u64,
    ctor: u64,
    bodies: &[Cl],
    skip: &[Bus],
) {
    let (large, hi, n_p) = (b.hdr[3], b.hdr[1] + b.hdr[3], b.hdr[H_N_P]);
    b.row("np-tables-projbody-nil", &[("tb", tb)]);
    for (i, body) in bodies.iter().enumerate() {
        let body = store(&mut b.rows, body);
        for (bus, values) in [
            (Bus::NpNoFv, vec![body]),
            (Bus::NpLpIn, vec![body, large, hi]),
            (Bus::NpLBB, vec![body, n_p + 1]),
        ] {
            if !skip.contains(&bus) {
                b.rows.assume(bus, &values);
            }
        }
        if skip.contains(&Bus::NpRes) {
            b.assume(Bus::NpRes, &[2, body]);
        } else {
            res_rows(b, 2, body);
        }
        let mut fields = vec![("tb", tb), ("i", i as u64), ("body", body)];
        fields.extend(b.hdr_fields());
        b.row("np-tables-projbody-step", &fields);
        b.assume_hdr(&[]);
    }
    let ty = b.rows.sort_zero();
    let values = [slot, 0, 1, ty, ty];
    b.assume(Bus::NpMem, &[&[member][..], &values].concat());
    b.assume(Bus::NpViewAny, &[1, slot, 0, ty]);
    let mut fields = vec![
        ("tb", tb),
        ("member", member),
        ("ctor", ctor),
        ("nf", bodies.len() as u64),
        ("vl", 1),
        ("arity", 0),
        ("vty", ty),
    ];
    fields.extend(named(&MEM, &values));
    b.row("np-tables-proj", &fields);
    b.assume(Bus::NpTbl, &[tb, member, ctor, bodies.len() as u64]);
}

/// The whole family on the block of [`block_members`]: tables, projections and `done`.
fn whole_block(b: &mut Block) -> Vec<Vec<Cl>> {
    let members = block_members(b);
    let tables = tables_rows(b, &members).unwrap();
    for (tb, bodies) in tables.iter().enumerate() {
        let [nat, zero, ..] = b.slots;
        proj_rows(b, tb as u64, 0, nat, zero, bodies);
    }
    b.row("np-tables-projall-nil", &[]);
    for tb in 0..tables.len() as u64 {
        b.row("np-tables-projall-step", &[("tb", tb)]);
    }
    let hdr = b.hdr_fields();
    b.row("np-tables-done", &hdr);
    tables
}

#[test]
fn proj() {
    let m = Mutations::new();
    let mut b = with_params(1);
    let tables = whole_block(&mut b);
    // `Π (A : Sort 0) (x : A) (y : Sort 0), Nat` at `nP = 1`: bodies `bvar 1` (the parameter)
    // and `Sort 0`.
    assert_eq!(tables, vec![vec![cl::bvar(1), cl::sort0()]]);
    b.rows.accept(&m);
    // Rejected: a body with a loose variable past the subject (`looseBVarsBounded (nP + 1)`
    // does not hold for `bvar 5`).
    let mut b = with_params(1);
    let far = b.rows.bvar(5);
    let [nat, zero, ..] = b.slots;
    proj_rows_skip(&mut b, 0, 0, nat, zero, &[cl::bvar(5)], &[Bus::NpLBB]);
    b.assume(Bus::NpTblBody, &[0, 0, far]);
    b.rows.reject(
        &m,
        &format!("{MISSING}NpLBB("),
        Expect::Bus(Bus::NpLBB),
        "projection body out of scope",
    );
    // Rejected: a table whose structure constant is not in the view.
    let mut b = with_params(1);
    let [nat, zero, ..] = b.slots;
    proj_rows(&mut b, 0, 0, nat, zero, &[]);
    b.rows.set("np-tables-proj", 0, "vl", 3);
    let ty = b.rows.sort_zero();
    let nat = b.slots[0];
    b.assume(Bus::NpViewAny, &[3, nat, 0, ty]);
    b.rows.reject(
        &m,
        "reads a later view",
        Expect::Bus(Bus::Range12),
        "projection at a later view of its structure",
    );
}

#[test]
fn projbody() {
    let m = Mutations::new();
    let mut b = with_params(1);
    let [nat, zero, ..] = b.slots;
    proj_rows(&mut b, 0, 0, nat, zero, &[cl::bvar(1), cl::sort0()]);
    for (i, body) in [cl::bvar(1), cl::sort0()].iter().enumerate() {
        let body = store(&mut b.rows, body);
        b.assume(Bus::NpTblBody, &[0, i as u64, body]);
    }
    b.rows.accept(&m);
    // Rejected: a body with a universe parameter outside `[L, nu + L)` (`Sort u_4`), and a body
    // with a free variable: their `allLevelParamsDefined`, resp. `hasFvar = false`, do not hold.
    for (body, bus) in [
        (cl::sort(ClLevel::Param(4)), Bus::NpLpIn),
        (cl::fvar(0, cl::sort0()), Bus::NpNoFv),
    ] {
        let mut b = with_params(1);
        proj_rows_skip(
            &mut b,
            0,
            0,
            nat,
            zero,
            std::slice::from_ref(&body),
            &[bus, Bus::NpRes],
        );
        let body = store(&mut b.rows, &body);
        b.assume(Bus::NpTblBody, &[0, 0, body]);
        b.rows
            .reject(&m, MISSING, Expect::Bus(bus), "projbody outside its scopes");
    }
    // Rejected: a body that is not the table's.
    let mut b = with_params(1);
    proj_rows(&mut b, 0, 0, nat, zero, &[cl::sort0()]);
    b.rows.reject(
        &m,
        &format!("{MISSING}NpTblBody("),
        Expect::Bus(Bus::NpTblBody),
        "projbody without the table's body",
    );
}

#[test]
fn projall() {
    let m = Mutations::new();
    let mut b = with_params(1);
    whole_block(&mut b);
    b.rows.accept(&m);
    // Rejected: the loop closed before the table is checked.
    let mut b = with_params(1);
    whole_block(&mut b);
    b.rows.remove("np-tables-projall-step", 0);
    b.rows.reject(
        &m,
        &format!("{MISSING}NpProjAll("),
        Expect::Bus(Bus::NpProjAll),
        "projections closed early",
    );
}

#[test]
fn done() {
    let m = Mutations::new();
    let mut b = with_params(1);
    whole_block(&mut b);
    b.rows.accept(&m);
    // Rejected: `done` without the table chain from member 0.
    let mut b = with_params(1);
    whole_block(&mut b);
    b.rows.remove("np-tables-tables-skip-index", 0);
    b.rows.reject(
        &m,
        &format!("{MISSING}NpTables("),
        Expect::Bus(Bus::NpTables),
        "tables without the last member",
    );
}

/// On 30 generated blocks (one to three members, `nP ≤ 2`, constructor telescopes of one to
/// five binders), `NpTables(K, 0, 0)` is derived with exactly con-leche's `blockTables` bodies,
/// and not derived where `blockTables` is `none` (a structure's telescope too short).
#[test]
fn tables_agree_with_conleche() {
    let m = Mutations::new();
    let mut seed = 9u64;
    let mut next = || {
        seed = seed
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        seed >> 33
    };
    let (mut some, mut none) = (0, 0);
    let mut b = Block::new();
    let [nat, zero, succ, _] = b.slots;
    for case in 0..30u64 {
        b.key[1] = 100 + case;
        b.hdr[H_N_P] = next() % 3;
        let members: Vec<Member> = (0..1 + next() % 3)
            .map(|_| {
                let binders = 1 + next() % 5;
                let mut ty = cl::cnst(nat, vec![]);
                for j in 0..binders {
                    let dom = match next() % 3 {
                        0 => cl::sort0(),
                        1 => cl::bvar(j % 2),
                        _ => cl::app(cl::cnst(succ, vec![]), cl::bvar(0)),
                    };
                    ty = cl::pi(dom, ty);
                }
                let nf = next() % 4;
                let ctors = match next() % 5 {
                    0 => vec![(zero, nf, ty.clone()), (succ, nf, ty)],
                    _ => vec![(zero, nf, ty)],
                };
                Member {
                    slot: nat,
                    n_idx: u64::from(next() % 5 == 0),
                    ctors,
                }
            })
            .collect();
        let p = BlockShape {
            members: members
                .iter()
                .map(|m| MemberShape {
                    declared: ConstantVal {
                        name: m.slot,
                        level_params: vec![],
                        ty: cl::sort0(),
                    },
                    n_idx: m.n_idx,
                    ctors: m
                        .ctors
                        .iter()
                        .map(|(c, nf, ty)| {
                            (
                                ConstantVal {
                                    name: *c,
                                    level_params: vec![],
                                    ty: ty.clone(),
                                },
                                *nf,
                            )
                        })
                        .collect(),
                    ..MemberShape::default()
                })
                .collect(),
            recs: vec![],
            n_p: b.hdr[H_N_P],
            elim: 0,
            res_sort: ClLevel::Zero,
            large: false,
            is_prop: false,
        };
        let expected = block_tables(&p, &p.members)
            .map(|ts| ts.into_iter().map(|t| t.bodies).collect::<Vec<_>>());
        let got = tables_rows(&mut b, &members);
        assert_eq!(got, expected, "case {case}");
        if got.is_some() {
            some += 1;
        } else {
            none += 1;
        }
    }
    assert!(some >= 10 && none >= 3, "{some} derived, {none} refused");
    b.rows.accept(&m);
}

/// On the corpus's `blockTables` cases (its fourteen blocks: structures with parameters, binders
/// inside field domains, dependent fields projected from the subject, nested containers at
/// levels) and its `structProjBodies` cases (one-member blocks of the generated constructor
/// types, including the `none` ones), `NpTables(K, 0, 0)` is derived exactly where con-leche's
/// `blockTables` is `some`, with its bodies; each table's projections are then checked
/// (`proj`, `projbody`, `res`), and both checkers accept every derivation.
#[test]
fn tables_agree_with_conleche_corpus() {
    use super::np_iota::{clc, corpus, corpus_block, projected, rescope, storable, Rename};
    let m = Mutations::new();
    let corpus = corpus(&["blockTables", "structProjBodies"]);
    let d = clc::D { defs: &corpus.defs };
    let mut b = corpus_block();
    let mut inductive = std::collections::BTreeSet::new();
    let blocks: Vec<Option<BlockShape>> = corpus
        .cases
        .iter()
        .map(|(fun, args)| {
            if fun == "blockTables" {
                let p = d.block(&args[0]);
                for m in &p.members {
                    inductive.insert(m.declared.name);
                    for (c, _) in &m.ctors {
                        projected(&c.ty, &mut inductive);
                    }
                }
                Some(p)
            } else {
                inductive.insert(d.name(&args[0]));
                projected(&d.expr(&args[3]), &mut inductive);
                None
            }
        })
        .collect();
    let mut rename = Rename::new(b.rows.certificate(), &inductive);
    let (mut some, mut none, mut skipped, mut projected_tables, mut rescoped) = (0, 0, 0, 0, 0);
    for (n, ((_, args), block)) in corpus.cases.iter().zip(blocks).enumerate() {
        // Every case as a block: a `structProjBodies T nP nF cty` case is the block of one
        // structure-like member `T` whose constructor has type `cty` and `nF` fields.
        let p = block.unwrap_or_else(|| BlockShape {
            members: vec![MemberShape {
                declared: ConstantVal {
                    name: d.name(&args[0]),
                    level_params: vec![],
                    ty: cl::sort0(),
                },
                n_idx: 0,
                ctors: vec![(
                    ConstantVal {
                        name: u64::MAX - 1,
                        level_params: vec![],
                        ty: d.expr(&args[3]),
                    },
                    d.nat(&args[2]),
                )],
                ..MemberShape::default()
            }],
            recs: vec![],
            n_p: d.nat(&args[1]),
            elim: 0,
            res_sort: ClLevel::Zero,
            large: false,
            is_prop: false,
        });
        // A constructor type the store cannot hold (an `fvar` whose type names a later one) is
        // replayed with its free variables renumbered in dependency order.
        let mut p = p;
        for m in &mut p.members {
            for (c, _) in &mut m.ctors {
                if !storable(&c.ty) {
                    if let Some(ty) = rescope(&c.ty) {
                        c.ty = ty;
                        rescoped += 1;
                    }
                }
            }
        }
        if !p
            .members
            .iter()
            .all(|m| m.ctors.iter().all(|(c, _)| storable(&c.ty)))
        {
            eprintln!("skipped unstorable: {args:?}");
            skipped += 1;
            continue;
        }
        let p = BlockShape {
            members: p
                .members
                .iter()
                .map(|m| MemberShape {
                    declared: ConstantVal {
                        name: rename.slot(m.declared.name),
                        ..m.declared.clone()
                    },
                    ctors: m
                        .ctors
                        .iter()
                        .map(|(c, nf)| {
                            let c = ConstantVal {
                                name: rename.slot(c.name),
                                level_params: c.level_params.clone(),
                                ty: rename.e(&c.ty),
                            };
                            (c, *nf)
                        })
                        .collect(),
                    ..m.clone()
                })
                .collect(),
            ..p
        };
        let members: Vec<Member> = p
            .members
            .iter()
            .map(|m| Member {
                slot: m.declared.name,
                n_idx: m.n_idx,
                ctors: m
                    .ctors
                    .iter()
                    .map(|(c, nf)| (c.name, *nf, c.ty.clone()))
                    .collect(),
            })
            .collect();
        b.key[1] = 2000 + n as u64;
        b.hdr[H_N_P] = p.n_p;
        let expected = block_tables(&p, &p.members)
            .map(|ts| ts.into_iter().map(|t| t.bodies).collect::<Vec<_>>());
        let got = tables_rows(&mut b, &members);
        assert_eq!(got, expected, "case {n}");
        let Some(tables) = got else {
            none += 1;
            continue;
        };
        some += 1;
        let structures = members
            .iter()
            .enumerate()
            .filter(|(_, m)| m.n_idx == 0 && m.ctors.len() == 1);
        // `ProjectionAt` where its `scopes` can hold: no free variable, universe parameters
        // among the block's (`nu = 1`, `L = 0`).
        for (tb, ((t, m), bodies)) in structures.zip(&tables).enumerate() {
            let scoped = bodies.iter().all(|body| {
                let id = store(&mut b.rows, body);
                let e = b.rows.expr(id);
                e.fvb == 0 && e.lpb <= 1
            });
            if scoped {
                proj_rows(&mut b, tb as u64, t as u64, m.slot, m.ctors[0].0, bodies);
                projected_tables += 1;
            }
        }
    }
    eprintln!(
        "tables: {some} some, {none} none, {rescoped} rescoped, {projected_tables} projected"
    );
    assert!(some >= 10 && none >= 3 && skipped == 0 && rescoped >= 1);
    b.rows.accept(&m);
}

/// `tables-struct` without each fact it reads, and the `res-*` rows each on a term of another
/// shape or without a child's resolution or a literal's support.
#[test]
fn struct_and_res_premises() {
    let m = Mutations::new();
    for bus in [Bus::NpStrip, Bus::NpBvarSeq, Bus::NpCtorE] {
        let b = super::harness::dropping(
            move |b, _| b == bus,
            || {
                let mut b = with_params(1);
                let members = block_members(&b);
                tables_rows(&mut b, &members).unwrap();
                b
            },
        );
        b.rows.reject(
            &m,
            MISSING,
            Expect::Bus(bus),
            &format!("tables-struct without {bus:?}"),
        );
    }
    // `res-sort` on a variable, `res-bvar` on a sort.
    for (rule, sort) in [("np-tables-res-sort", false), ("np-tables-res-bvar", true)] {
        let mut b = Block::new();
        let e = if sort {
            b.rows.sort_zero()
        } else {
            b.rows.bvar(0)
        };
        b.row(rule, &[("lvl", 2), ("e", e)]);
        b.rows.reject(
            &m,
            "shape mismatch",
            Expect::Air("group-np-iota"),
            &format!("{rule} on another shape"),
        );
    }
    // A compound without one child's resolution: the child's own row removed.
    type Child = Box<dyn Fn(&mut Rows) -> u64>;
    let compounds: Vec<(&str, Child, &str)> = vec![
        (
            "np-tables-res-app",
            Box::new(|r| {
                let (s, x) = (r.sort_zero(), r.bvar(0));
                r.app(x, s)
            }),
            "np-tables-res-sort",
        ),
        (
            "np-tables-res-pi",
            Box::new(|r| {
                let (s, x) = (r.sort_zero(), r.bvar(0));
                r.pi(s, x)
            }),
            "np-tables-res-bvar",
        ),
        (
            "np-tables-res-lam",
            Box::new(|r| {
                let (s, x) = (r.sort_zero(), r.bvar(0));
                r.lam(s, x)
            }),
            "np-tables-res-bvar",
        ),
        (
            "np-tables-res-let",
            Box::new(|r| {
                let (s, x) = (r.sort_zero(), r.bvar(0));
                r.let_(s, s, x)
            }),
            "np-tables-res-bvar",
        ),
    ];
    for (rule, term, child) in compounds {
        let mut b = Block::new();
        let e = term(&mut b.rows);
        res_rows(&mut b, 2, e);
        b.rows.remove(child, 0);
        b.rows.reject(
            &m,
            &format!("{MISSING}NpRes("),
            Expect::Bus(Bus::NpRes),
            &format!("{rule} without a child"),
        );
    }
    // `res-str` without its literal support.
    let b = super::harness::dropping(
        |b, _| b == Bus::NpLit,
        || {
            let mut b = Block::new();
            let st = b.rows.node(ExprNode::Str { value: "a".into() });
            res_rows(&mut b, 2, st);
            b
        },
    );
    b.rows.reject(
        &m,
        &format!("{MISSING}NpLit("),
        Expect::Bus(Bus::NpLit),
        "res-str without its support",
    );
}
