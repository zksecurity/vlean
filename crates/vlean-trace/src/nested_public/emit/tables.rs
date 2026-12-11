//! The `tables` rows (`docs/nested-public/tables.json`, `docs/nested-public/contract.md` §1.17):
//! the block's projection tables (C46 `blockTables`, `Install.lean:63–69`, with `structCtor?` and
//! `structProjBodies`, `StructParts.lean:84–122`), their readings (C47 `ProjectionAt`,
//! `NestedPublicReadings.lean:35–41`) and `ResolvesAt` (`:13–33`), one row per case.
//!
//! The tables are the mirror's (`install::block_tables`), checked against the witness.

use vlean_conleche::expr::{self, Expr};
use vlean_conleche::judgment::readings::ResolvesAt;
use vlean_conleche::layout::shape;
use vlean_conleche::{len, Name, Nat};

use super::cx::Cx;
use super::fields::{self, Row};
use super::sink::Id;
use super::{header, main, occur, shift, tele, view};

/// Whether this module emits the family's rows (rather than stating its facts).
pub const EMITS: bool = true;

/// The family's roots among the certificate's judgments: C46 and C47 (`NpTablesDone`).
pub fn roots(cx: &mut Cx) {
    done(cx);
}

/// The view level of `ctorView`.
const CTOR_VIEW: u64 = 2;

/// `NpViewAny` of `c` read at a level `vl ≤ lvl`: the fields `vl`, `arity`, `vty`.
fn view_any(cx: &mut Cx, row: Row, lvl: u64, c: Name) -> Row {
    let (vl, ci) = view::any(cx, c);
    assert!(vl <= lvl, "{c} does not resolve at view {lvl}");
    let arity = len(ci.to_constant_val().level_params.len());
    let vty = cx.entry_type(&ci);
    row.n("vl", vl).n("arity", arity).n("vty", vty)
}

/// `NpRes(K, lvl, e)`: `ResolvesAt source view(lvl) e`, one row per constructor of `t`.
pub fn res(cx: &mut Cx, lvl: u64, e: &Expr, t: &ResolvesAt) {
    let ei = cx.e(e);
    if !cx.first("NpRes", &[lvl, ei]) {
        return;
    }
    let row = Row::new().n("lvl", lvl).n("e", ei);
    let pair = |cx: &mut Cx, a: &Expr, b: &Expr, x: &ResolvesAt, y: &ResolvesAt| {
        res(cx, lvl, a, x);
        res(cx, lvl, b, y);
        (cx.e(a), cx.e(b))
    };
    match (t, e) {
        (ResolvesAt::Sort, Expr::Sort(_)) => row.keyed(cx, "np-tables-res-sort"),
        (ResolvesAt::Bvar, Expr::BVar(_)) => row.keyed(cx, "np-tables-res-bvar"),
        (ResolvesAt::Const, Expr::Const(c, _)) => {
            view_any(cx, row, lvl, *c).keyed(cx, "np-tables-res-const")
        }
        (ResolvesAt::App(x, y), Expr::App(a, b)) => {
            let (ai, bi) = pair(cx, a, b, x, y);
            row.n("a", ai).n("b", bi).keyed(cx, "np-tables-res-app");
        }
        (ResolvesAt::Pi(x, y), Expr::ForallE(a, b)) => {
            let (ai, bi) = pair(cx, a, b, x, y);
            row.n("a", ai).n("b", bi).keyed(cx, "np-tables-res-pi");
        }
        (ResolvesAt::Lam(x, y), Expr::Lam(a, b)) => {
            let (ai, bi) = pair(cx, a, b, x, y);
            row.n("a", ai).n("b", bi).keyed(cx, "np-tables-res-lam");
        }
        (ResolvesAt::LetE(x, y, z), Expr::LetE(a, b, c)) => {
            res(cx, lvl, a, x);
            res(cx, lvl, b, y);
            res(cx, lvl, c, z);
            let (ai, bi, ci) = (cx.e(a), cx.e(b), cx.e(c));
            row.n("t", ai)
                .n("v", bi)
                .n("b", ci)
                .keyed(cx, "np-tables-res-let");
        }
        (ResolvesAt::Proj(x), Expr::Proj(c, _, a)) => {
            res(cx, lvl, a, x);
            let ai = cx.e(a);
            view_any(cx, row.n("x", ai), lvl, *c).keyed(cx, "np-tables-res-proj");
        }
        (ResolvesAt::Nat(l), Expr::Lit(_)) => {
            view::lit(cx, 0, l.slot);
            let slot = cx.slot(l.slot);
            row.n("slot", slot).keyed(cx, "np-tables-res-nat");
        }
        (ResolvesAt::String(l), Expr::Lit(_)) => {
            view::lit(cx, 1, l.slot);
            let slot = cx.slot(l.slot);
            row.n("slot", slot).keyed(cx, "np-tables-res-str");
        }
        _ => panic!("a ResolvesAt derivation that does not match its term"),
    }
}

/// The member fields `m_*` of `NpMem(K, t, …)`.
fn mem_fields(cx: &mut Cx, t: usize) -> (Row, [Id; 5]) {
    let m = header::mem(cx, t);
    let row = Row::new()
        .n("m_slot", m[0])
        .n("m_n_idx", m[1])
        .n("m_n_ctors", m[2])
        .n("m_ty", m[3])
        .n("m_ty_r", m[4]);
    (row, m)
}

/// `NpProjBodies(K, T, vs, k, i, rest, tb)`: `structProjBodiesGo T vs k i rest`
/// (`StructParts.lean:111–116`), its bodies the entries `≥ i` of table `tb`. Returns them.
#[allow(clippy::too_many_arguments)]
fn proj_bodies(
    cx: &mut Cx,
    t: Name,
    vs: &[Expr],
    k: Nat,
    i: Nat,
    rest: &Expr,
    tb: usize,
) -> Vec<Expr> {
    let (ts, vsi, resti) = (cx.slot(t), cx.es(vs), cx.e(rest));
    let row = Row::new()
        .n("struct_c", ts)
        .n("vs", vsi)
        .n("i", i)
        .n("rest", resti)
        .n("tb", len(tb));
    if k == 0 {
        // `| _, _, 0, _, _ => some []`
        let [member, ctor, nf] = header::tbl(cx, tb);
        assert_eq!(nf, i, "table {tb}'s field count");
        row.n("member", member)
            .n("ctor", ctor)
            .keyed(cx, "np-tables-pb-nil");
        return vec![];
    }
    // `| T, vs, k + 1, i, .forallE fdom body => …`
    let Expr::ForallE(fdom, body) = rest else {
        panic!("structProjBodiesGo reads a ∀");
    };
    let b0 = expr::bvar(0);
    let p = Expr::Proj(t, i, std::rc::Rc::new(b0.clone()));
    let (pi, b0i) = (cx.e(&p), cx.e(&b0));
    let vs_ids: Vec<Id> = vs.iter().map(|x| cx.e(x)).collect();
    let vs2i = main::concat(cx, &[pi], &vs_ids);
    let mut vs2 = vec![p];
    vs2.extend_from_slice(vs);
    let bd = shift::inst_lift(cx, fdom, vs, 0);
    let bdi = cx.e(&bd);
    assert_eq!(
        header::tbl_body(cx, tb, i as usize),
        bdi,
        "table {tb}'s body {i}"
    );
    let rest_bodies = proj_bodies(cx, t, &vs2, k - 1, i + 1, body, tb);
    let (nil, one, fdomi, bodyi) = (cx.ea(&[]), cx.ea(&[pi]), cx.e(fdom), cx.e(body));
    row.n("k", k)
        .n("fdom", fdomi)
        .n("body", bodyi)
        .n("p", pi)
        .n("b0", b0i)
        .n("nil", nil)
        .n("one", one)
        .n("vs2", vs2i)
        .n("bd", bdi)
        .keyed(cx, "np-tables-pb-step");
    let mut out = vec![bd];
    out.extend(rest_bodies);
    out
}

/// `NpTables(K, t, i)`: `blockTables p` over the members from `t` gives the tables from `i`
/// (`Install.lean:63–69`, `structCtor?` `BlockShape.lean:105–108`).
fn tables(cx: &mut Cx, t: usize, i: usize) {
    let x = cx.x;
    let sh = shape(&x.p, &x.w.sort);
    let np = x.p.original.num_params;
    if t == sh.members.len() {
        // `| [] => some []`
        assert_eq!(i, x.w.tables.len(), "the table count");
        let hdr = fields::hdr(cx, "h_");
        Row::new().all(hdr).keyed(cx, "np-tables-tables-nil");
        return;
    }
    let ms = &sh.members[t];
    let (mrow, _) = mem_fields(cx, t);
    let row = Row::new()
        .n("t", len(t))
        .n("i", len(i))
        .all(mrow.into_fields());
    match ms.ctors.as_slice() {
        // `| [c] => if ms.nIdx == 0 then some c`
        [(cv, nf)] if ms.n_idx == 0 => {
            let [c_slot, c_nf, c_ty, c_ty_r] = header::ctor_e(cx, t, 0);
            let [member, ctor, tnf] = header::tbl(cx, i);
            assert_eq!((member, ctor, tnf), (len(t), c_slot, c_nf), "table {i}");
            let (pre, rest) = tele::strip(cx, false, &cv.ty, np).expect("structProjBodies");
            let ps = tele::bvar_seq(cx, np, np + 1);
            let ps_ids: Vec<Id> = ps.iter().map(|x| cx.e(x)).collect();
            let vs = main::reverse(cx, &ps_ids);
            let vs_e: Vec<Expr> = ps.iter().rev().cloned().collect();
            let bodies = proj_bodies(cx, ms.declared.name, &vs_e, *nf, 0, &rest, i);
            assert_eq!(bodies, x.w.tables[i].bodies, "structProjBodies");
            tables(cx, t + 1, i + 1);
            let (prei, resti, psi) = (cx.es(&pre), cx.e(&rest), cx.ea(&ps_ids));
            let hdr = fields::hdr(cx, "h_");
            row.n("c_slot", c_slot)
                .n("c_nf", c_nf)
                .n("c_ty", c_ty)
                .n("c_ty_r", c_ty_r)
                .n("pre", prei)
                .n("r", resti)
                .n("ps", psi)
                .n("vs", vs)
                .all(hdr)
                .keyed(cx, "np-tables-tables-struct");
        }
        // `… else none`
        [_] => {
            tables(cx, t + 1, i);
            row.keyed(cx, "np-tables-tables-skip-index");
        }
        // `| _ => none`
        _ => {
            tables(cx, t + 1, i);
            row.keyed(cx, "np-tables-tables-skip-ctors");
        }
    }
}

/// `NpProjBody(K, tb, i)`: `ProjectionAt.scopes` for the bodies below `i`.
fn proj_body(cx: &mut Cx, tb: usize, i: usize) {
    if i == 0 {
        Row::new()
            .n("tb", len(tb))
            .keyed(cx, "np-tables-projbody-nil");
        return;
    }
    proj_body(cx, tb, i - 1);
    let x = cx.x;
    let b = &x.w.tables[tb].bodies[i - 1];
    let bi = header::tbl_body(cx, tb, i - 1);
    let (nu, large, np) = (
        x.p.original.num_universes,
        cx.large(),
        x.p.original.num_params,
    );
    occur::no_fv(cx, b);
    occur::lp_in(cx, b, large, nu + large);
    occur::lbb(cx, b, np + 1);
    res(cx, CTOR_VIEW, b, &x.t.projections[tb][i - 1]);
    let hdr = fields::hdr(cx, "h_");
    Row::new()
        .n("tb", len(tb))
        .n("i", len(i - 1))
        .n("body", bi)
        .all(hdr)
        .keyed(cx, "np-tables-projbody-step");
}

/// `NpProj(K, tb)`: `ProjectionAt before.1 ctorView w.tables[tb]` (C47).
fn proj(cx: &mut Cx, tb: usize) {
    let [member, ctor, nf] = header::tbl(cx, tb);
    let (mrow, _) = mem_fields(cx, member as usize);
    let name = cx.x.w.tables[tb].struct_name;
    proj_body(cx, tb, nf as usize);
    let row = Row::new()
        .n("tb", len(tb))
        .n("member", member)
        .n("ctor", ctor)
        .n("nf", nf)
        .all(mrow.into_fields());
    view_any(cx, row, CTOR_VIEW, name).keyed(cx, "np-tables-proj");
}

/// `NpTablesDone(K)`: C46 and C47.
pub fn done(cx: &mut Cx) {
    if !cx.first("NpTablesDone", &[]) {
        return;
    }
    let x = cx.x;
    let sh = shape(&x.p, &x.w.sort);
    assert_eq!(
        vlean_conleche::install::block_tables(&sh, &sh.members).as_ref(),
        Some(&x.w.tables),
        "blockTables"
    );
    tables(cx, 0, 0);
    Row::new().keyed(cx, "np-tables-projall-nil");
    for tb in 0..x.w.tables.len() {
        proj(cx, tb);
        Row::new()
            .n("tb", len(tb))
            .keyed(cx, "np-tables-projall-step");
    }
    let hdr = fields::hdr(cx, "h_");
    Row::new().all(hdr).keyed(cx, "np-tables-done");
}
