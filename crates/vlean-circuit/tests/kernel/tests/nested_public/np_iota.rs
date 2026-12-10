//! Controls of the `iota` rules (`docs/nested-public/iota.md`): per rule, an accepted control and
//! a rejected control built with `super::harness::Rows`, the readings of one recursor's two
//! rules end to end, and `recFire`, `minorsOf` and both iota readings against their
//! `vlean-conleche` mirrors.
use vlean_circuit::air::Bus;
use vlean_conleche::classes::{BlockShape, MemberShape, RecShape};
use vlean_conleche::env::{ConstantVal, RecRule, RecRuleFire};
use vlean_conleche::expr::{self as cl, Expr as Cl};
use vlean_conleche::iota::{iota_parts_at, iota_parts_of, minors_of};
use vlean_conleche::level::Level as ClLevel;

use super::harness::air_of;
use super::np_recursor::{
    concat, get, named, spine, store, store_all, store_levels, Block, HDR, H_REC_PREFIX, REC, RULE,
};
use super::*;

/// The rules of `docs/nested-public/iota.json` that this module controls.
pub(super) const COVERED: &[&str] = &[
    "np-iota-fire-plain",
    "np-iota-fire-nested",
    "np-iota-fire-fb-short",
    "np-iota-fire-fb-nopi",
    "np-iota-fire-fb-nohead",
    "np-iota-frame",
    "np-iota-minors-nil",
    "np-iota-minors-hit",
    "np-iota-minors-miss",
    "np-iota-minors-other",
    "np-iota-partsof",
    "np-iota-partsat-plain",
    "np-iota-partsat-nested",
    "np-iota-lvleql-nil",
    "np-iota-lvleql-cons",
    "np-iota-ann-levels",
    "np-iota-ann-unary",
    "np-iota-ann-binary",
    "np-iota-annl-nil",
    "np-iota-annl-cons",
    "np-iota-rule-levels",
    "np-iota-rule-ann",
    "np-iota-iotaall-nil",
    "np-iota-iotaall-step",
    "np-iota-iotaall-next",
];

const MISSING: &str = "missing structural premise NestedPublic(";

/// A recursor of the test block, as `NpRecE` states it.
#[derive(Clone)]
struct Rec {
    r: u64,
    slot: u64,
    n_idx: u64,
    tgt: u64,
    n_rules: u64,
    ty: Cl,
}

impl Rec {
    fn values(&self, b: &mut Block) -> [u64; 7] {
        let ty = store(&mut b.rows, &self.ty);
        [self.slot, self.n_idx, self.tgt, self.n_rules, ty, 0, ty]
    }

    fn fields(&self, b: &mut Block) -> Vec<(&'static str, u64)> {
        let mut fields = vec![("r", self.r)];
        fields.extend(named(&REC, &self.values(b)));
        fields
    }

    fn assume(&self, b: &mut Block) {
        let values = [&[self.r][..], &self.values(b)].concat();
        b.assume(Bus::NpRecE, &values);
    }
}

/// The empty arrays a reader passes for `NpMap`'s ignored `ea`, `la` (N2 v2.2).
fn empties(b: &mut Block) -> [u64; 2] {
    [b.rows.exprs(&[]), b.rows.levels(&[])]
}

/// Row-building helpers: each states the fact of another family by hand, computed by the
/// con-leche mirror, and returns the stored ids.
fn assume_strip(b: &mut Block, e: &Cl, n: u64) -> Option<(Vec<Cl>, Cl, u64, u64)> {
    let (ds, body) = cl::strip_pis(n, e)?;
    let ids = (store_all(&mut b.rows, &ds), store(&mut b.rows, &body));
    let e = store(&mut b.rows, e);
    b.rows.assume(Bus::NpStrip, &[e, n, ids.0, ids.1]);
    Some((ds, body, ids.0, ids.1))
}

fn assume_pi_all(b: &mut Block, e: &Cl) -> (u64, Cl, [u64; 3]) {
    let (ds, res) = cl::pi_binders(e);
    let n = ds.len() as u64;
    let ids = [
        store_all(&mut b.rows, &ds),
        store(&mut b.rows, &res),
        store(&mut b.rows, e),
    ];
    b.rows.assume(Bus::NpPiAll, &[ids[2], n, ids[0], ids[1]]);
    (n, res, ids)
}

fn assume_map(b: &mut Block, op: u64, ns: [u64; 3], xs: &[Cl], ys: &[Cl]) -> [u64; 2] {
    let ids = [store_all(&mut b.rows, xs), store_all(&mut b.rows, ys)];
    let [ea, la] = empties(b);
    b.rows.assume(
        Bus::NpMap,
        &[op, ns[0], ns[1], ns[2], ea, la, ids[0], ids[1]],
    );
    ids
}

fn assume_take(b: &mut Block, xs: &[Cl], m: u64) -> (Vec<Cl>, [u64; 2]) {
    let taken: Vec<_> = xs.iter().take(m as usize).cloned().collect();
    let ids = [store_all(&mut b.rows, xs), store_all(&mut b.rows, &taken)];
    b.rows.assume(Bus::NpTake, &[ids[0], m, ids[1]]);
    (taken, ids)
}

/// `Spine` rows of a con-leche term; returns the head and arguments with their ids.
fn spine_of(b: &mut Block, e: &Cl) -> (Cl, Vec<Cl>, u64, u64) {
    let id = store(&mut b.rows, e);
    let (head, args) = spine(&mut b.rows, id);
    let args_id = b.rows.exprs(&args);
    (
        cl::get_app_fn(e).clone(),
        cl::get_app_args(e),
        head,
        args_id,
    )
}

fn get_of(b: &mut Block, xs: &[Cl], i: usize) {
    let ids: Vec<_> = xs.iter().map(|x| store(&mut b.rows, x)).collect();
    get(&mut b.rows, &ids, i);
}

/// The block's header with `recPrefix = rp`.
fn block(rp: u64) -> Block {
    let mut b = Block::new();
    b.hdr[H_REC_PREFIX] = rp;
    b
}

/// The `NpFire(K, r, …)` row of `rec` chosen by the case of `recFire` (`Install.lean:39–50`)
/// that applies, with its premises; returns the firing. `nested` is the `ctorLevels` reading of
/// `NpFire`'s levels.
fn fire_rows(b: &mut Block, rec: &Rec) -> RecRuleFire {
    let k = b.hdr[4];
    let rp = b.hdr[H_REC_PREFIX];
    let mut fields = rec.fields(b);
    fields.extend(b.hdr_fields());
    rec.assume(b);
    b.assume_hdr(&[]);
    let mi = rp + rec.n_idx;
    if rec.tgt < k {
        b.row("np-iota-fire-plain", &fields);
        return RecRuleFire::Plain;
    }
    let Some((_, body, pre_id, body_id)) = assume_strip(b, &rec.ty, mi) else {
        let (np, _, [ds, res, _]) = assume_pi_all(b, &rec.ty);
        fields.extend([("np", np), ("ds", ds), ("res", res)]);
        b.row("np-iota-fire-fb-short", &fields);
        return RecRuleFire::Plain;
    };
    fields.extend([("pre", pre_id), ("body", body_id)]);
    let Cl::ForallE(dom, _) = &body else {
        b.row("np-iota-fire-fb-nopi", &fields);
        return RecRuleFire::Plain;
    };
    let (head, args, head_id, args_id) = spine_of(b, dom);
    let dom_id = store(&mut b.rows, dom);
    fields.extend([("dom", dom_id), ("head", head_id), ("args", args_id)]);
    let Cl::Const(_, us) = head else {
        b.row("np-iota-fire-fb-nohead", &fields);
        return RecRuleFire::Plain;
    };
    let n_i = rec.n_idx;
    let m = (args.len() as u64).saturating_sub(n_i);
    let (kept, [_, kept_id]) = assume_take(b, &args, m);
    let pins: Vec<_> = kept.iter().map(|a| cl::drop_vars(n_i, a)).collect();
    let [_, pins_id] = assume_map(b, 4, [n_i, 0, 0], &kept, &pins);
    let us_id = store_levels(&mut b.rows, &us);
    fields.extend([
        ("us", us_id),
        ("m", m),
        ("short", u64::from((args.len() as u64) < n_i)),
        ("kept", kept_id),
        ("pins", pins_id),
    ]);
    fields.extend(named(&["ea", "la"], &empties(b)));
    b.row("np-iota-fire-nested", &fields);
    RecRuleFire::Nested(us, pins)
}

/// The recursor of `T` (here `Nat` with `Nat.zero : T`, `Nat.succ : T → T`) with no
/// parameter and no index, `rP = 3`:
/// `Π (motive : T → Sort u) (m1 : motive c) (m2 : Π (x : T), motive x → motive (c2 x)) (t : T),
/// motive t`.
struct Scenario {
    b: Block,
    rec: Rec,
    t: Cl,
    zero: (u64, Cl),
    succ: (u64, Cl),
}

impl Scenario {
    fn new() -> Self {
        let b = block(3);
        let [nat, zero, succ, rec] = b.slots;
        let t = cl::cnst(nat, vec![]);
        let c = cl::cnst(zero, vec![]);
        let c2 = cl::cnst(succ, vec![]);
        let d0 = cl::pi(t.clone(), cl::sort(ClLevel::Param(0)));
        let d1 = cl::app(cl::bvar(0), c);
        let d2 = cl::pi(
            t.clone(),
            cl::pi(
                cl::app(cl::bvar(2), cl::bvar(0)),
                cl::app(cl::bvar(3), cl::app(c2, cl::bvar(1))),
            ),
        );
        let rest = cl::pi(t.clone(), cl::app(cl::bvar(3), cl::bvar(0)));
        let ty = cl::pi(d0, cl::pi(d1, cl::pi(d2, rest)));
        Self {
            rec: Rec {
                r: 0,
                slot: rec,
                n_idx: 0,
                tgt: 0,
                n_rules: 2,
                ty,
            },
            zero: (zero, t.clone()),
            succ: (succ, cl::pi(t.clone(), t.clone())),
            t,
            b,
        }
    }

    fn cv(&self) -> ConstantVal {
        ConstantVal {
            name: self.rec.slot,
            level_params: vec![0],
            ty: self.rec.ty.clone(),
        }
    }

    /// The rule `i` (`Nat.zero` with no field, `Nat.succ` with one).
    fn rule(&self, i: u64) -> RecRule {
        let (ctor, nfields) = if i == 0 {
            (self.zero.0, 0)
        } else {
            (self.succ.0, 1)
        };
        RecRule {
            ctor,
            nfields,
            fire: RecRuleFire::Plain,
            rhs: cl::sort0(),
        }
    }

    fn assume_rule(&mut self, i: u64) {
        let rl = self.rule(i);
        let rhs = store(&mut self.b.rows, &rl.rhs);
        self.b
            .assume(Bus::NpRuleE, &[0, i, rl.ctor, rl.nfields, rhs, rhs]);
    }

    fn rule_fields(&mut self, i: u64) -> Vec<(&'static str, u64)> {
        let rl = self.rule(i);
        let rhs = store(&mut self.b.rows, &rl.rhs);
        named(&RULE, &[rl.ctor, rl.nfields, rhs, rhs])
    }

    /// `NpFCtor(K, ctor, 0, type, 0, nf)` of rule `i`'s constructor.
    fn assume_fctor(&mut self, i: u64) -> [(&'static str, u64); 4] {
        let (ctor, ty) = if i == 0 {
            self.zero.clone()
        } else {
            self.succ.clone()
        };
        let ty = store(&mut self.b.rows, &ty);
        self.b.assume(Bus::NpFCtor, &[ctor, 0, ty, 0, i]);
        [("arity", 0), ("ctype", ty), ("cnp", 0), ("cnf", i)]
    }
}

/// `iotaFrame` rows (`np-iota-frame`) of recursor `rec`, if the frame exists.
fn frame_rows(b: &mut Block, rec: &Rec) -> Option<FrameIds> {
    let rp = b.hdr[H_REC_PREFIX];
    let (pre, rest, pre_id, rest_id) = assume_strip(b, &rec.ty, rp)?;
    let (doms, body, doms_id, body_id) = assume_strip(b, &rest, rec.n_idx + 1)?;
    let Cl::BVar(k) = *cl::get_app_fn(&body) else {
        return None;
    };
    let (_, _, bh, bargs) = spine_of(b, &body);
    let length = pre.len() as u64;
    if !(rec.n_idx < k && k < rec.n_idx + 1 + length) {
        return None;
    }
    let at = (length - 1 - (k - (rec.n_idx + 1))) as usize;
    get_of(b, &pre, at);
    let (dn, dres, [dds, dres_id, d]) = assume_pi_all(b, &pre[at]);
    let Cl::Sort(u) = dres else {
        return None;
    };
    let u_id = super::np_recursor::store_level(&mut b.rows, &u);
    let mut fields = rec.fields(b);
    fields.extend(b.hdr_fields());
    fields.extend([
        ("pre", pre_id),
        ("rest", rest_id),
        ("doms", doms_id),
        ("body", body_id),
        ("u", u_id),
        ("bh", bh),
        ("bargs", bargs),
        ("k", k),
        ("d", d),
        ("dn", dn),
        ("dds", dds),
        ("dres", dres_id),
    ]);
    b.row("np-iota-frame", &fields);
    rec.assume(b);
    b.assume_hdr(&[]);
    Some(FrameIds {
        pre,
        doms,
        body,
        ids: [pre_id, doms_id, body_id, u_id],
        k,
    })
}

struct FrameIds {
    pre: Vec<Cl>,
    doms: Vec<Cl>,
    body: Cl,
    /// `pre`, `doms`, `body`, `u`.
    ids: [u64; 4],
    k: u64,
}

/// The `minorsOf pre mot` rows of recursor `r` over the frame `f`; returns the positions.
fn minors_rows(b: &mut Block, r: u64, f: &FrameIds, mot: u64) -> Vec<u64> {
    let mut acc: Vec<u64> = Vec::new();
    let nil = b.rows.exprs(&[]);
    b.row(
        "np-iota-minors-nil",
        &[("r", r), ("mot", mot), ("acc", nil)],
    );
    let [pre, doms, body, u] = f.ids;
    for q in 0..f.pre.len() as u64 {
        let acc_cl: Vec<Cl> = acc.iter().map(|&p| cl::bvar(p)).collect();
        let acc_id = store_all(&mut b.rows, &acc_cl);
        get_of(b, &f.pre, q as usize);
        let d = &f.pre[q as usize];
        let (n, res, [ds, res_id, d_id]) = assume_pi_all(b, d);
        let (head, _, head_id, hargs) = spine_of(b, &res);
        let mut fields = vec![
            ("r", r),
            ("mot", mot),
            ("q", q),
            ("acc", acc_id),
            ("pre", pre),
            ("doms", doms),
            ("body", body),
            ("u", u),
            ("d", d_id),
            ("n", n),
            ("ds", ds),
            ("res", res_id),
            ("head", head_id),
            ("hargs", hargs),
        ];
        match head {
            Cl::BVar(m) if mot < q && m == n + (q - 1 - mot) => {
                acc.push(q);
                let qv = b.rows.bvar(q);
                let acc2 = store_all(
                    &mut b.rows,
                    &acc.iter().map(|&p| cl::bvar(p)).collect::<Vec<_>>(),
                );
                fields.extend([("m", m), ("acc2", acc2), ("qv", qv)]);
                b.row("np-iota-minors-hit", &fields);
            }
            Cl::BVar(m) => {
                fields.extend([("m", m), ("before", u64::from(mot < q))]);
                b.row("np-iota-minors-miss", &fields);
            }
            _ => b.row("np-iota-minors-other", &fields),
        }
    }
    acc
}

/// The `np-iota-partsof` row of rule `i` (`nfields = nf`) of recursor `rec` over the frame
/// `f` and its minors `acc`; returns `(fd, idx, us, params)` ids.
fn parts_of_rows(
    b: &mut Block,
    rec: &Rec,
    rule: &[(&'static str, u64)],
    i: u64,
    nf: u64,
    f: &FrameIds,
    acc: &[u64],
) -> [u64; 4] {
    let rp = b.hdr[H_REC_PREFIX];
    let n_idx = rec.n_idx;
    let k = f.k;
    let acc_cl: Vec<Cl> = acc.iter().map(|&p| cl::bvar(p)).collect();
    let acc_id = store_all(&mut b.rows, &acc_cl);
    let (_, _, bh, bargs) = spine_of(b, &f.body);
    get_of(b, &acc_cl, i as usize);
    let q = acc[i as usize];
    let qv = b.rows.bvar(q);
    get_of(b, &f.pre, q as usize);
    let d = &f.pre[q as usize];
    let d_id = store(&mut b.rows, d);
    let (fd0, inner, fd0_id, inner_id) = assume_strip(b, d, nf).unwrap();
    get_of(b, &f.doms, n_idx as usize);
    let mdom = &f.doms[n_idx as usize];
    let mdom_id = store(&mut b.rows, mdom);
    let (mh, margs, mh_id, margs_id) = spine_of(b, mdom);
    let Cl::Const(_, us) = mh else { unreachable!() };
    let us_id = store_levels(&mut b.rows, &us);
    let lift = rp - q;
    let fd: Vec<_> = fd0
        .iter()
        .enumerate()
        .map(|(j, x)| cl::lift_loose_bvars(lift, j as u64, x))
        .collect();
    let [_, fd_id] = assume_map(b, 3, [lift, 0, 0], &fd0, &fd);
    let (n2, ib, [ds2, ib_id, _]) = assume_pi_all(b, &inner);
    let (_, iargs, ih, iargs_id) = spine_of(b, &ib);
    let (it, [_, it_id]) = assume_take(b, &iargs, n_idx);
    let idx: Vec<_> = it
        .iter()
        .map(|a| cl::lift_loose_bvars(lift, nf, &cl::drop_vars(n2, a)))
        .collect();
    let [_, idx_id] = assume_map(b, 5, [n2, lift, nf], &it, &idx);
    let m = (margs.len() as u64).saturating_sub(n_idx);
    let (pk, [_, pk_id]) = assume_take(b, &margs, m);
    let params: Vec<_> = pk.iter().map(|a| cl::drop_vars(n_idx, a)).collect();
    let [_, params_id] = assume_map(b, 4, [n_idx, 0, 0], &pk, &params);
    let mut fields = vec![("r", rec.r), ("i", i)];
    fields.extend_from_slice(rule);
    fields.extend(named(&REC, &rec.values(b)));
    fields.extend(b.hdr_fields());
    let [pre, doms, body, u] = f.ids;
    fields.extend([
        ("pre", pre),
        ("doms", doms),
        ("body", body),
        ("u", u),
        ("bh", bh),
        ("bargs", bargs),
        ("k", k),
        ("acc", acc_id),
        ("qv", qv),
        ("q", q),
        ("d", d_id),
        ("fd0", fd0_id),
        ("inner", inner_id),
        ("mdom", mdom_id),
        ("mh", mh_id),
        ("us", us_id),
        ("margs", margs_id),
        ("fd", fd_id),
        ("n2", n2),
        ("ds2", ds2),
        ("ib", ib_id),
        ("ih", ih),
        ("iargs", iargs_id),
        ("it", it_id),
        ("idx", idx_id),
        ("m", m),
        ("short", u64::from((margs.len() as u64) < n_idx)),
        ("pk", pk_id),
        ("params", params_id),
    ]);
    fields.extend(named(&["ea", "la"], &empties(b)));
    b.row("np-iota-partsof", &fields);
    [fd_id, idx_id, us_id, params_id]
}

/// The `np-iota-partsat-plain` row of rule `i` of the scenario (constructor with no level
/// parameter and no parameter); returns `(fd, idx, us, params)` ids.
fn parts_at_plain(s: &mut Scenario, i: u64, skip: &[Bus]) -> [u64; 4] {
    let rp = s.b.hdr[H_REC_PREFIX];
    let rl = s.rule(i);
    let ctor_ty = if i == 0 {
        s.zero.1.clone()
    } else {
        s.succ.1.clone()
    };
    let b = &mut s.b;
    let lv = b.rows.levels(&[]);
    b.rows
        .row("lparams-nil", &[("us", lv), ("start", b.hdr[3])]);
    let ps = b.rows.exprs(&[]);
    if !skip.contains(&Bus::NpBvarSeq) {
        b.rows.assume(Bus::NpBvarSeq, &[ps, rp]);
    }
    let ct = store(&mut b.rows, &ctor_ty);
    b.rows.assume(Bus::NpLInst, &[ct, lv, ct]);
    let (_, cbody, cpre, cbody_id) = assume_strip(b, &ctor_ty, 0).unwrap();
    b.rows.row("reverse-nil", &[("xs", ps)]);
    b.rows.assume(Bus::NpInstLift, &[cbody_id, ps, 0, cbody_id]);
    let (fd, concl, fd_id, concl_id) = assume_strip(b, &cbody, rl.nfields).unwrap();
    let (_, cargs, ch, cargs_id) = spine_of(b, &concl);
    // `concl.getAppArgs.drop cnP` with `cnP = 0`.
    let idx = cargs.clone();
    let idx_id = store_all(&mut b.rows, &idx);
    b.rows.assume(Bus::NpDropL, &[cargs_id, 0, idx_id]);
    let _ = fd;
    let mut fields = vec![("r", 0), ("i", i)];
    fields.extend(s.rule_fields(i));
    let rec = s.rec.clone();
    fields.extend(named(&REC, &rec.values(&mut s.b)));
    fields.extend(s.b.hdr_fields());
    fields.extend(s.assume_fctor(i));
    fields.extend([
        ("ct", ct),
        ("cpre", cpre),
        ("cbody", cbody_id),
        ("rev", ps),
        ("inst", cbody_id),
        ("fd", fd_id),
        ("concl", concl_id),
        ("ch", ch),
        ("cargs", cargs_id),
        ("idx", idx_id),
        ("lv", lv),
        ("ps", ps),
    ]);
    s.b.row("np-iota-partsat-plain", &fields);
    s.assume_rule(i);
    rec.assume(&mut s.b);
    s.b.assume_hdr(&[]);
    [fd_id, idx_id, lv, ps]
}

/// The scenario's frame, minors and both readings of its two rules, the `NpLvlEqL` chains and
/// the `np-iota-rule-levels` rows.
fn scenario_rows(s: &mut Scenario, skip: &[Bus]) {
    s.b.assume(Bus::NpFire, &[0, 0, 0, 0]);
    let f = frame_rows(&mut s.b, &s.rec.clone()).unwrap();
    let mot = 3 - f.k;
    let acc = minors_rows(&mut s.b, 0, &f, mot);
    assert_eq!(acc, minors_of(&f.pre, mot));
    for i in 0..2 {
        let rule = s.rule_fields(i);
        let rl = s.rule(i);
        let minor = parts_of_rows(&mut s.b, &s.rec.clone(), &rule, i, rl.nfields, &f, &acc);
        let ctor = parts_at_plain(s, i, skip);
        // Both readings agree with con-leche's, and with each other but for the fields' ids.
        let expected = iota_parts_of(&s.cv(), 3, 3, i, &rl).unwrap();
        let fd = store_all(&mut s.b.rows, &expected.field_doms);
        assert_eq!(minor[0], fd);
        let cvj = ConstantVal {
            name: rl.ctor,
            level_params: vec![],
            ty: if i == 0 {
                s.zero.1.clone()
            } else {
                s.succ.1.clone()
            },
        };
        let at = iota_parts_at(&cvj, 0, 3, 3, &rl).unwrap();
        assert_eq!(ctor[0], store_all(&mut s.b.rows, &at.field_doms));
        assert_eq!(minor[1..], ctor[1..]);
        lvleql_rows(&mut s.b, &expected.field_doms, &at.field_doms);
        let mut fields = vec![("r", 0), ("i", i)];
        fields.extend(rule);
        fields.extend([
            ("fd", minor[0]),
            ("idx", minor[1]),
            ("us", minor[2]),
            ("params", minor[3]),
            ("fd2", ctor[0]),
        ]);
        fields.extend(s.assume_fctor(i));
        s.b.row("np-iota-rule-levels", &fields);
    }
}

/// The `listRel lvlEq` rows of two lists of one length, entries related by `NpLvlEq` stated by
/// hand.
fn lvleql_rows(b: &mut Block, xs: &[Cl], ys: &[Cl]) {
    list_rows(b, xs, ys, "lvleql", |b, x, y| {
        b.rows.assume(Bus::NpLvlEq, &[x, y]);
        vec![]
    });
}

/// The nil and cons rows of `NpLvlEqL` or `NpAnnL` over `xs`, `ys`; `entry` states each pair's
/// relation and returns the cons row's extra fields.
fn list_rows(
    b: &mut Block,
    xs: &[Cl],
    ys: &[Cl],
    family: &str,
    mut entry: impl FnMut(&mut Block, u64, u64) -> Vec<(&'static str, u64)>,
) {
    let (as_, bs) = (store_all(&mut b.rows, xs), store_all(&mut b.rows, ys));
    let n = xs.len() as u64;
    b.row(
        &format!("np-iota-{family}-nil"),
        &[("as", as_), ("bs", bs), ("j", n)],
    );
    for j in (0..xs.len()).rev() {
        get_of(b, xs, j);
        get_of(b, ys, j);
        let (x, y) = (store(&mut b.rows, &xs[j]), store(&mut b.rows, &ys[j]));
        let mut fields = vec![("as", as_), ("bs", bs), ("j", j as u64), ("a", x), ("b", y)];
        fields.extend(entry(b, x, y));
        b.row(&format!("np-iota-{family}-cons"), &fields);
    }
}

#[test]
fn readings_of_one_recursor() {
    let m = Mutations::new();
    let mut s = Scenario::new();
    scenario_rows(&mut s, &[]);
    s.b.rows.accept(&m);
}

#[test]
fn fire() {
    let m = Mutations::new();
    let b0 = block(1);
    let [nat, ..] = b0.slots;
    let t = cl::cnst(nat, vec![ClLevel::Param(0)]);
    // Accepted: one row per case of `recFire`.
    let cases = [
        // `tgt < k`.
        (0, cl::sort0(), "np-iota-fire-plain"),
        // `Π _, Π (x : T (Sort 0) #0), Sort 0` at `mI = 2`.
        (
            1,
            cl::pi(
                cl::sort0(),
                cl::pi(
                    cl::sort0(),
                    cl::pi(
                        cl::mk_app_n(t.clone(), &[cl::sort0(), cl::bvar(0)]),
                        cl::sort0(),
                    ),
                ),
            ),
            "np-iota-fire-nested",
        ),
        // Too few binders.
        (1, cl::pi(cl::sort0(), cl::sort0()), "np-iota-fire-fb-short"),
        // The major's binder is not a Pi.
        (
            1,
            cl::pi(cl::sort0(), cl::pi(cl::sort0(), cl::sort0())),
            "np-iota-fire-fb-nopi",
        ),
        // The major's domain is not headed by a constant.
        (
            1,
            cl::pi(
                cl::sort0(),
                cl::pi(cl::sort0(), cl::pi(cl::bvar(0), cl::sort0())),
            ),
            "np-iota-fire-fb-nohead",
        ),
    ];
    let mut b = block(1);
    for (r, (tgt, ty, rule)) in cases.iter().enumerate() {
        let rec = Rec {
            r: r as u64,
            slot: nat,
            n_idx: 1,
            tgt: *tgt,
            n_rules: 1,
            ty: ty.clone(),
        };
        fire_rows(&mut b, &rec);
        b.rows.nth(rule, 0);
    }
    b.rows.accept(&m);
    // Rejected: each fallback refuses the shape the next case reads.
    for (index, (rule, reason)) in [
        ("np-iota-fire-fb-short", "has the major binder"),
        ("np-iota-fire-fb-nopi", "major is a binder"),
        ("np-iota-fire-fb-nohead", "head is a constant"),
    ]
    .into_iter()
    .enumerate()
    {
        let mut b = block(1);
        let rec = Rec {
            r: 0,
            slot: nat,
            n_idx: 1,
            tgt: 1,
            n_rules: 1,
            ty: cases[1].1.clone(),
        };
        fire_rows(&mut b, &rec);
        let row = b.rows.remove("np-iota-fire-nested", 0);
        let mut fields: Vec<(&str, u64)> = HDR
            .iter()
            .chain(REC.iter())
            .chain(["block", "first", "r"].iter())
            .map(|&name| (name, vlean_refcheck_number(&row, name)))
            .collect();
        let get = |name: &str| vlean_refcheck_number(&row, name);
        match index {
            0 => {
                let ty = store(&mut b.rows, &rec.ty);
                let (np, _, [ds, res, _]) = assume_pi_all(&mut b, &rec.ty);
                let _ = ty;
                fields.extend([("np", np), ("ds", ds), ("res", res)]);
            }
            1 => fields.extend([("pre", get("pre")), ("body", get("body"))]),
            _ => {
                fields.extend(["pre", "body", "dom", "head", "args"].map(|name| (name, get(name))))
            }
        }
        b.rows.row(rule, &fields);
        let air = air_of(&m, rule);
        let expect = if index == 0 {
            Expect::Bus(Bus::Range12)
        } else {
            Expect::Air(air)
        };
        b.rows.reject(&m, reason, expect, rule);
    }
    // Rejected: `fire-plain` at an outside major.
    let mut b = block(1);
    let rec = Rec {
        r: 0,
        slot: nat,
        n_idx: 1,
        tgt: 1,
        n_rules: 1,
        ty: cl::sort0(),
    };
    let mut fields = rec.fields(&mut b);
    fields.extend(b.hdr_fields());
    rec.assume(&mut b);
    b.assume_hdr(&[]);
    b.row("np-iota-fire-plain", &fields);
    b.rows.reject(
        &m,
        "outside major",
        Expect::Bus(Bus::Range12),
        "plain at an outside major",
    );
}

fn number(row: &vlean_cert::RuleInstance, name: &str) -> u64 {
    vlean_refcheck_number(row, name)
}

fn vlean_refcheck_number(row: &vlean_cert::RuleInstance, name: &str) -> u64 {
    match row.fields[name] {
        vlean_cert::Field::Integer(v) => v,
        _ => unreachable!(),
    }
}

/// A small term near a firing shape, from the seed.
fn next(seed: u64) -> u64 {
    seed.wrapping_mul(6364136223846793005)
        .wrapping_add(1442695040888963407)
}

/// On 40 generated recursor records, the `fire` rule chosen derives con-leche's
/// `recFire p rc` (`install::rec_fire`): `.plain` at a member, the nested firing data, and each
/// fallback.
#[test]
fn fire_agrees_with_conleche() {
    let m = Mutations::new();
    let mut b = block(1);
    let nat = b.slots[0];
    let p = BlockShape {
        members: vec![MemberShape::default()],
        recs: vec![],
        n_p: 0,
        elim: 0,
        res_sort: ClLevel::Zero,
        large: false,
        is_prop: false,
    };
    let mut seed = 5;
    let mut seen = std::collections::BTreeSet::new();
    for r in 0..40u64 {
        seed = next(seed);
        let n_idx = (seed >> 33) % 3;
        let tgt = u64::from((seed >> 36) % 5 != 0);
        let mi = 1 + n_idx;
        let args: Vec<Cl> = (0..(seed >> 38) % 4)
            .map(|i| if i % 2 == 0 { cl::sort0() } else { cl::bvar(i) })
            .collect();
        let head = match (seed >> 41) % 5 {
            0 => cl::bvar(0),
            _ => cl::cnst(nat, vec![ClLevel::Param((seed >> 43) % 2)]),
        };
        let mut ty = match (seed >> 45) % 6 {
            0 => cl::sort0(),
            _ => cl::pi(cl::mk_app_n(head, &args), cl::sort0()),
        };
        let binders = if (seed >> 48) % 6 == 0 { mi - 1 } else { mi };
        for _ in 0..binders {
            ty = cl::pi(cl::sort0(), ty);
        }
        let rec = Rec {
            r,
            slot: nat,
            n_idx,
            tgt,
            n_rules: 1,
            ty: ty.clone(),
        };
        let shape = RecShape {
            cv_r: ConstantVal {
                name: nat,
                level_params: vec![],
                ty,
            },
            r_p: 1,
            m_i: mi,
            tgt,
            rules: vec![],
            is_k: false,
        };
        let expected = vlean_conleche::install::rec_fire(&p, &shape);
        let before = b.certificate_rules();
        assert_eq!(fire_rows(&mut b, &rec), expected, "record {r}");
        seen.insert(b.last_rule(before));
    }
    assert_eq!(seen.len(), 5, "{seen:?}");
    b.rows.accept(&m);
}

impl Block {
    fn certificate_rules(&self) -> usize {
        self.rows.certificate().rules.len()
    }

    /// The name of the last `np-iota-fire-*` row added after `before`.
    fn last_rule(&self, before: usize) -> String {
        self.rows.certificate().rules[before..]
            .iter()
            .rev()
            .find(|row| row.rule.starts_with("np-iota-fire-"))
            .unwrap()
            .rule
            .clone()
    }
}

#[test]
fn frame() {
    let m = Mutations::new();
    let mut s = Scenario::new();
    frame_rows(&mut s.b, &s.rec.clone()).unwrap();
    s.b.rows.accept(&m);
    // Rejected: the motive's binder does not end in a sort.
    let mut s = Scenario::new();
    let rec = s.rec.clone();
    frame_rows(&mut s.b, &rec).unwrap();
    let f = s.b.rows.nth("np-iota-frame", 0).clone();
    let d = vlean_refcheck_number(&f, "d");
    let t = store(&mut s.b.rows, &s.t);
    let nil = s.b.rows.exprs(&[]);
    s.b.rows.assume(Bus::NpPiAll, &[d, 1, nil, t]);
    s.b.rows.set("np-iota-frame", 0, "dres", t);
    s.b.rows.set("np-iota-frame", 0, "dds", nil);
    s.b.rows.reject(
        &m,
        "shape mismatch",
        Expect::Air(air_of(&m, "np-iota-frame")),
        "frame at a motive without a sort",
    );
}

#[test]
fn minors() {
    let m = Mutations::new();
    // Accepted: the scenario's prefix (`other`, `hit`, `hit`) and a prefix with a variable
    // head that is not the motive (`miss`).
    let mut s = Scenario::new();
    let f = frame_rows(&mut s.b, &s.rec.clone()).unwrap();
    assert_eq!(minors_rows(&mut s.b, 0, &f, 0), vec![1, 2]);
    assert_eq!(minors_rows(&mut s.b, 0, &f, 1), Vec::<u64>::new());
    let rows = &s.b.rows;
    for rule in [
        "np-iota-minors-hit",
        "np-iota-minors-miss",
        "np-iota-minors-other",
    ] {
        assert!(
            rows.certificate().rules.iter().any(|row| row.rule == rule),
            "{rule}"
        );
    }
    s.b.rows.accept(&m);
    // Rejected: position 2 dropped by `miss` where it is the motive's minor (`mot = 0`), and
    // kept by `hit` where it is not (`mot = 1`).
    for (mot, honest, forged, reason) in [
        (
            0,
            "np-iota-minors-hit",
            "np-iota-minors-miss",
            "at the motive",
        ),
        (
            1,
            "np-iota-minors-miss",
            "np-iota-minors-hit",
            "not the motive",
        ),
    ] {
        let mut s = Scenario::new();
        let f = frame_rows(&mut s.b, &s.rec.clone()).unwrap();
        minors_rows(&mut s.b, 0, &f, mot);
        let mut row =
            s.b.rows
                .certificate()
                .rules
                .iter()
                .find(|row| row.rule == honest && vlean_refcheck_number(row, "q") == 2)
                .unwrap()
                .clone();
        row.rule = forged.into();
        if forged == "np-iota-minors-hit" {
            // `acc` is empty below position 2 at `mot = 1`.
            let qv = s.b.rows.bvar(2);
            let acc2 = s.b.rows.exprs(&[qv]);
            row.fields.remove("before");
            row.fields
                .insert("acc2".into(), vlean_cert::Field::Integer(acc2));
            row.fields
                .insert("qv".into(), vlean_cert::Field::Integer(qv));
        } else {
            row.fields.remove("acc2");
            row.fields.remove("qv");
            row.fields
                .insert("before".into(), vlean_cert::Field::Integer(1));
        }
        s.b.rows.certificate_mut().rules.push(row);
        s.b.rows
            .reject(&m, reason, Expect::Air(air_of(&m, forged)), forged);
    }
}

/// On 40 generated prefixes and motive positions, the minors rows keep exactly con-leche's
/// `minorsOf pre mot`.
#[test]
fn minors_agree_with_conleche() {
    let m = Mutations::new();
    let mut b = block(4);
    let mut seed = 3;
    for r in 0..40u64 {
        let pre: Vec<Cl> = (0..4)
            .map(|_| {
                seed = next(seed);
                let mut e = match (seed >> 33) % 3 {
                    0 => cl::sort0(),
                    1 => cl::bvar((seed >> 36) % 5),
                    _ => cl::app(cl::bvar((seed >> 36) % 5), cl::sort0()),
                };
                for _ in 0..(seed >> 40) % 3 {
                    e = cl::pi(cl::sort0(), e);
                }
                e
            })
            .collect();
        let mot = (seed >> 44) % 3;
        // A frame fact stated by hand for recursor `r`, whose prefix is `pre`.
        let ids = [
            store_all(&mut b.rows, &pre),
            b.rows.exprs(&[]),
            b.rows.sort_zero(),
            b.rows.zero(),
        ];
        b.assume(Bus::NpIotaFrame, &[r, ids[0], ids[1], ids[2], ids[3]]);
        let f = FrameIds {
            pre: pre.clone(),
            doms: vec![],
            body: cl::sort0(),
            ids,
            k: 0,
        };
        assert_eq!(
            minors_rows(&mut b, r, &f, mot),
            minors_of(&pre, mot),
            "case {r}"
        );
    }
    b.rows.accept(&m);
}

#[test]
fn partsof() {
    let m = Mutations::new();
    let mut s = Scenario::new();
    scenario_rows(&mut s, &[]);
    s.b.rows.accept(&m);
    // Rejected: the major's arguments read as fewer than its indices (`short`, while
    // `|args| = nIdx = 0`).
    let mut s = Scenario::new();
    scenario_rows(&mut s, &[]);
    s.b.rows.set("np-iota-partsof", 0, "short", 1);
    s.b.rows.reject(
        &m,
        "truncated subtraction mismatch",
        Expect::Bus(Bus::Range12),
        "partsof with a short major",
    );
}

#[test]
fn partsat() {
    let m = Mutations::new();
    // Accepted: the scenario's plain readings, and a nested reading.
    let mut s = Scenario::new();
    scenario_rows(&mut s, &[]);
    s.b.rows.accept(&m);
    let mut s = Scenario::new();
    let fields = parts_at_nested(&mut s, None);
    s.b.row("np-iota-partsat-nested", &fields);
    s.b.rows.accept(&m);
    // Rejected: the nested reading with a pin too few for the constructor's parameter.
    let mut s = Scenario::new();
    let fields = parts_at_nested(&mut s, Some(()));
    s.b.row("np-iota-partsat-nested", &fields);
    s.b.rows.reject(
        &m,
        "parameter count",
        Expect::Air(air_of(&m, "np-iota-partsat-nested")),
        "partsat with too few pins",
    );
    // Rejected, one guard of `partsat-plain` each, on rule 1's reading alone: `|lv|` against
    // the constructor's level arity, `cnP ≤ rP` (four parameters past `rP = 3`), and the
    // index count (`|indices| = mI - rP`).
    for (case, reason) in [
        ("arity", "shape mismatch"),
        ("cnp", "more parameters than the prefix"),
        ("idx", "index count"),
    ] {
        let mut s = Scenario::new();
        s.b.assume(Bus::NpFire, &[0, 0, 0, 0]);
        parts_at_plain(&mut s, 1, &[]);
        let row = s.b.rows.nth("np-iota-partsat-plain", 0).clone();
        let get = |name: &str| number(&row, name);
        let succ = s.succ.0;
        let (rule, expect) = (
            "np-iota-partsat-plain",
            Expect::Air(air_of(&m, "np-iota-partsat-plain")),
        );
        match case {
            "arity" => {
                s.b.rows.set(rule, 0, "arity", 1);
                s.b.assume(Bus::NpFCtor, &[succ, 1, get("ctype"), 0, 1]);
                s.b.rows
                    .reject(&m, reason, expect, "partsat at another level arity");
            }
            "cnp" => {
                let ps: Vec<Cl> = (0..4).map(|i| cl::bvar(3 - i)).collect();
                let ps_id = store_all(&mut s.b.rows, &ps);
                let rev: Vec<Cl> = ps.iter().rev().cloned().collect();
                let rev_id = store_all(&mut s.b.rows, &rev);
                reverse_rows(&mut s.b, &ps);
                let (ct, cbody) = (get("ct"), get("cbody"));
                s.b.assume(Bus::NpFCtor, &[succ, 0, get("ctype"), 4, 1]);
                s.b.rows.assume(Bus::NpBvarSeq, &[ps_id, 3]);
                s.b.rows.assume(Bus::NpStrip, &[ct, 4, get("cpre"), cbody]);
                s.b.rows
                    .assume(Bus::NpInstLift, &[cbody, rev_id, 0, get("inst")]);
                s.b.rows
                    .assume(Bus::NpDropL, &[get("cargs"), 4, get("idx")]);
                for (field, value) in [("cnp", 4), ("ps", ps_id), ("rev", rev_id)] {
                    s.b.rows.set(rule, 0, field, value);
                }
                s.b.rows.reject(
                    &m,
                    reason,
                    Expect::Bus(Bus::Range12),
                    "partsat past the prefix",
                );
            }
            _ => {
                let idx = store_all(&mut s.b.rows, &[cl::sort0()]);
                s.b.rows.assume(Bus::NpDropL, &[get("cargs"), 0, idx]);
                s.b.rows.set(rule, 0, "idx", idx);
                s.b.rows
                    .reject(&m, reason, expect, "partsat with an index too many");
            }
        }
    }
    // Rejected: a plain reading without the prefix variables as parameters.
    let mut s = Scenario::new();
    scenario_rows(&mut s, &[Bus::NpBvarSeq]);
    s.b.rows.reject(
        &m,
        &format!("{MISSING}NpBvarSeq("),
        Expect::Bus(Bus::NpBvarSeq),
        "partsat-plain without iotaParams",
    );
}

/// A nested `iotaPartsAt` row: the constructor `Nat.succ : Π (A : Sort 0), A → T` with one
/// parameter, fired at `.nested [] [Sort 0]` (`short` drops the pin).
fn parts_at_nested(s: &mut Scenario, short: Option<()>) -> Vec<(&'static str, u64)> {
    let rp = s.b.hdr[H_REC_PREFIX];
    let ctor_ty = cl::pi(cl::sort0(), cl::pi(cl::bvar(0), s.t.clone()));
    let pins = if short.is_some() {
        vec![]
    } else {
        vec![cl::sort0()]
    };
    let b = &mut s.b;
    let lvls = b.rows.levels(&[]);
    let pins_id = store_all(&mut b.rows, &pins);
    b.assume(Bus::NpFire, &[0, 1, lvls, pins_id]);
    let ct = store(&mut b.rows, &ctor_ty);
    b.rows.assume(Bus::NpLInst, &[ct, lvls, ct]);
    let (_, cbody, cpre, cbody_id) = assume_strip(b, &ctor_ty, 1).unwrap();
    let rev: Vec<_> = pins.iter().rev().cloned().collect();
    let rev_id = store_all(&mut b.rows, &rev);
    reverse_rows(b, &pins);
    let inst = cl::instantiate_lift(&cbody, &rev, 0);
    let inst_id = store(&mut b.rows, &inst);
    b.rows
        .assume(Bus::NpInstLift, &[cbody_id, rev_id, 0, inst_id]);
    let (_, concl, fd_id, concl_id) = assume_strip(b, &inst, 1).unwrap();
    let (_, cargs, ch, cargs_id) = spine_of(b, &concl);
    let idx: Vec<_> = cargs.iter().skip(1).cloned().collect();
    let idx_id = store_all(&mut b.rows, &idx);
    b.rows.assume(Bus::NpDropL, &[cargs_id, 1, idx_id]);
    let succ = s.succ.0;
    s.b.assume(Bus::NpFCtor, &[succ, 0, ct, 1, 1]);
    s.b.assume(Bus::NpRuleE, &[0, 1, succ, 1, ct, ct]);
    let rec = s.rec.clone();
    rec.assume(&mut s.b);
    s.b.assume_hdr(&[]);
    let mut fields = vec![("r", 0), ("i", 1)];
    fields.extend(named(&RULE, &[succ, 1, ct, ct]));
    fields.extend(named(&REC, &rec.values(&mut s.b)));
    fields.extend(s.b.hdr_fields());
    fields.extend([
        ("arity", 0),
        ("ctype", ct),
        ("cnp", 1),
        ("cnf", 1),
        ("ct", ct),
        ("cpre", cpre),
        ("cbody", cbody_id),
        ("rev", rev_id),
        ("inst", inst_id),
        ("fd", fd_id),
        ("concl", concl_id),
        ("ch", ch),
        ("cargs", cargs_id),
        ("idx", idx_id),
        ("lvls", lvls),
        ("pins", pins_id),
    ]);
    let _ = rp;
    fields
}

/// The `ArrayReverse` rows of `xs`.
fn reverse_rows(b: &mut Block, xs: &[Cl]) {
    let ids: Vec<_> = xs.iter().map(|x| store(&mut b.rows, x)).collect();
    let nil = b.rows.exprs(&[]);
    b.rows.row("reverse-nil", &[("xs", nil)]);
    for len in 1..=ids.len() {
        let (xs_id, p) = (b.rows.exprs(&ids[..len]), b.rows.exprs(&ids[..len - 1]));
        let prev: Vec<_> = ids[..len - 1].iter().rev().copied().collect();
        let out: Vec<_> = ids[..len].iter().rev().copied().collect();
        let x = ids[len - 1];
        let args = b.rows.exprs(&[x]);
        let out_id = concat(&mut b.rows, &[x], &prev);
        assert_eq!(out_id, b.rows.exprs(&out));
        let prev_id = b.rows.exprs(&prev);
        b.rows.row(
            "reverse-snoc",
            &[
                ("xs", xs_id),
                ("p", p),
                ("x", x),
                ("prev", prev_id),
                ("out", out_id),
                ("args", args),
                ("nil", nil),
            ],
        );
    }
}

#[test]
fn lvleql() {
    let m = Mutations::new();
    let mut b = block(1);
    let xs = [cl::sort0(), cl::bvar(0)];
    lvleql_rows(&mut b, &xs, &xs);
    b.rows.accept(&m);
    // Rejected: lists of different lengths (`listRel`'s `| _, _ => false`).
    let mut b = block(1);
    let (xs, ys) = (store_all(&mut b.rows, &[cl::sort0()]), b.rows.exprs(&[]));
    b.row("np-iota-lvleql-nil", &[("as", xs), ("bs", ys), ("j", 1)]);
    b.rows.reject(
        &m,
        "shape mismatch",
        Expect::Air(air_of(&m, "np-iota-lvleql-nil")),
        "lvleql at unequal lengths",
    );
    // Rejected: an entry pair without `lvlEq`.
    let mut b = block(1);
    let xs = [cl::sort0()];
    list_rows(&mut b, &xs, &xs, "lvleql", |_, _, _| vec![]);
    b.rows.reject(
        &m,
        &format!("{MISSING}NpLvlEq("),
        Expect::Bus(Bus::NpLvlEq),
        "lvleql without lvlEq",
    );
}

/// `outParam.{0} s` (`unary`) and `optParam.{0} s d` (`binary`) over `s`, read through roles
/// stated by hand for the slots `Nat.zero` (arity 1) and `Nat.succ` (arity 2).
fn ann_rows(b: &mut Block, role: bool) -> [u64; 3] {
    let [_, one, two, _] = b.slots;
    let s = b.rows.sort_zero();
    let z = b.rows.zero();
    let us = b.rows.levels(&[z]);
    let (h1, h2) = (b.rows.cnst(one, us), b.rows.cnst(two, us));
    let unary = b.rows.app(h1, s);
    let f1 = b.rows.app(h2, unary);
    let binary = b.rows.app(f1, s);
    b.rows.assume(Bus::NpLvlEq, &[s, s]);
    if role {
        b.assume(Bus::NpAnnRole, &[one, 1]);
        b.assume(Bus::NpAnnRole, &[two, 2]);
    }
    b.row("np-iota-ann-levels", &[("h", 0), ("s", s), ("c", s)]);
    b.row(
        "np-iota-ann-unary",
        &[
            ("h", 1),
            ("h2", 0),
            ("s", s),
            ("c", unary),
            ("a", s),
            ("hd", h1),
        ],
    );
    b.row(
        "np-iota-ann-binary",
        &[
            ("h", 2),
            ("h2", 1),
            ("s", s),
            ("c", binary),
            ("a", unary),
            ("x", s),
            ("f1", f1),
            ("hd", h2),
        ],
    );
    [s, unary, binary]
}

#[test]
fn ann() {
    let m = Mutations::new();
    let mut b = block(1);
    ann_rows(&mut b, true);
    b.rows.accept(&m);
    // Rejected: without the authenticated roles.
    let mut b = block(1);
    ann_rows(&mut b, false);
    b.rows.reject(
        &m,
        &format!("{MISSING}NpAnnRole("),
        Expect::Bus(Bus::NpAnnRole),
        "annotations without roles",
    );
    // Rejected: a height that does not decrease (the unary row's inner fact at its own height).
    let mut b = block(1);
    ann_rows(&mut b, true);
    b.rows.set("np-iota-ann-binary", 0, "h", 1);
    b.rows.reject(
        &m,
        "height does not decrease",
        Expect::Bus(Bus::Range12),
        "annotation at a non-decreasing height",
    );
}

#[test]
fn annl() {
    let m = Mutations::new();
    let mut b = block(1);
    let [s, unary, binary] = ann_rows(&mut b, true);
    let heights = std::collections::HashMap::from([(s, 0), (unary, 1), (binary, 2)]);
    let sc = cl::sort0();
    let xs = [sc.clone(), sc.clone(), sc.clone()];
    let ids = [s, unary, binary];
    let (as_, bs) = (store_all(&mut b.rows, &xs), b.rows.exprs(&ids));
    b.row("np-iota-annl-nil", &[("as", as_), ("bs", bs), ("j", 3)]);
    for j in (0..3).rev() {
        get(&mut b.rows, &[s, s, s], j);
        get(&mut b.rows, &ids, j);
        b.row(
            "np-iota-annl-cons",
            &[
                ("as", as_),
                ("bs", bs),
                ("j", j as u64),
                ("a", s),
                ("b", ids[j]),
                ("h", heights[&ids[j]]),
            ],
        );
    }
    b.rows.accept(&m);
    // Rejected: an entry related at a height no `ann` row gives.
    b.rows.set("np-iota-annl-cons", 0, "h", 7);
    b.rows.reject(
        &m,
        &format!("{MISSING}NpAnnEq("),
        Expect::Bus(Bus::NpAnnEq),
        "annl at another height",
    );
}

#[test]
fn rule() {
    let m = Mutations::new();
    // Accepted: `rule-levels` on the scenario, `rule-ann` on a plain rule whose field domains are
    // related by annotations.
    let mut s = Scenario::new();
    scenario_rows(&mut s, &[]);
    s.b.rows.accept(&m);
    let mut s = Scenario::new();
    ann_rule(&mut s, true);
    s.b.rows.accept(&m);
    // Rejected: the field domains not related by `listRel lvlEq`.
    let mut s = Scenario::new();
    scenario_rows(&mut s, &[]);
    s.b.rows.remove("np-iota-lvleql-cons", 0);
    s.b.rows.reject(
        &m,
        &format!("{MISSING}NpLvlEqL("),
        Expect::Bus(Bus::NpLvlEqL),
        "rule without lvlEq",
    );
    // Rejected: the annotation branch without each of `ParamsAnnotationAt`'s readings.
    for (skip, bus) in [
        ("strip", Bus::NpStrip),
        ("linst", Bus::NpLInst),
        ("annl", Bus::NpAnnL),
    ] {
        let mut s = Scenario::new();
        ann_rule_skip(&mut s, true, skip);
        s.b.rows.reject(
            &m,
            MISSING,
            Expect::Bus(bus),
            "rule-ann without a parameter reading",
        );
    }
    // Rejected: the annotation branch at a nested firing.
    let mut s = Scenario::new();
    ann_rule(&mut s, false);
    s.b.rows.reject(
        &m,
        &format!("{MISSING}NpFire("),
        Expect::Bus(Bus::NpFire),
        "annotation branch at a nested firing",
    );
}

/// An `np-iota-rule-ann` row: rule 0 of recursor 0 with its parts, the plain firing,
/// the stream type's and the constructor's parameter domains (none here) and the field domains
/// related by `NpAnnL`, all stated by hand.
fn ann_rule(s: &mut Scenario, plain: bool) {
    ann_rule_skip(s, plain, "");
}

/// [`ann_rule`] without one of `ParamsAnnotationAt`'s facts: `strip` (`cv.type.stripPis cnP`),
/// `linst` (the constructor type at its levels) or `annl` (`AnnotationListAt rd pd`).
fn ann_rule_skip(s: &mut Scenario, plain: bool, skip: &str) {
    let rec = s.rec.clone();
    let b = &mut s.b;
    let nil = b.rows.exprs(&[]);
    let lnil = b.rows.levels(&[]);
    let fd = store_all(&mut b.rows, &[cl::sort0()]);
    let fd2 = store_all(&mut b.rows, &[cl::sort(ClLevel::Zero)]);
    let (ty, ctype) = (store(&mut b.rows, &rec.ty), store(&mut b.rows, &s.zero.1));
    b.rows
        .row("lparams-nil", &[("us", lnil), ("start", b.hdr[3])]);
    let zero = s.zero.0;
    b.assume(Bus::NpRuleE, &[0, 0, zero, 0, nil, nil]);
    b.assume(Bus::NpPartsOf, &[0, 0, fd, nil, lnil, nil]);
    b.assume(Bus::NpPartsAt, &[0, 0, fd2, nil, lnil, nil]);
    b.assume(Bus::NpFCtor, &[zero, 0, ctype, 0, 0]);
    if plain {
        b.assume(Bus::NpFire, &[0, 0, 0, 0]);
    } else {
        b.assume(Bus::NpFire, &[0, 1, lnil, nil]);
    }
    if skip != "strip" {
        b.rows.assume(Bus::NpStrip, &[ty, 0, nil, ty]);
    }
    if skip != "linst" {
        b.rows.assume(Bus::NpLInst, &[ctype, lnil, ctype]);
    }
    b.rows.assume(Bus::NpStrip, &[ctype, 0, nil, ctype]);
    if skip != "annl" {
        b.assume(Bus::NpAnnL, &[nil, nil, 0]);
    }
    b.assume(Bus::NpAnnL, &[fd, fd2, 0]);
    rec.assume(b);
    b.assume_hdr(&[]);
    let mut fields = vec![("r", 0), ("i", 0)];
    fields.extend(named(&RULE, &[zero, 0, nil, nil]));
    fields.extend([
        ("fd", fd),
        ("idx", nil),
        ("us", lnil),
        ("params", nil),
        ("fd2", fd2),
        ("arity", 0),
        ("ctype", ctype),
        ("cnp", 0),
        ("cnf", 0),
    ]);
    fields.extend(named(&REC, &rec.values(b)));
    fields.extend(b.hdr_fields());
    fields.extend([
        ("rd", nil),
        ("rr", ty),
        ("lv", lnil),
        ("ct", ctype),
        ("pd", nil),
        ("pp", ctype),
    ]);
    b.row("np-iota-rule-ann", &fields);
}

#[test]
fn iotaall() {
    let m = Mutations::new();
    let build = |skip_step: bool| {
        let mut s = Scenario::new();
        let rec = s.rec.clone();
        rec.assume(&mut s.b);
        s.b.row("np-iota-iotaall-nil", &[]);
        for i in 0..2 {
            s.b.assume(Bus::NpIota, &[0, i]);
            if !(skip_step && i == 1) {
                s.b.row("np-iota-iotaall-step", &[("r", 0), ("i", i)]);
            }
        }
        let mut fields = rec.fields(&mut s.b);
        fields.push(("i", 2));
        s.b.row("np-iota-iotaall-next", &fields);
        s
    };
    build(false).b.rows.accept(&m);
    build(true).b.rows.reject(
        &m,
        &format!("{MISSING}NpIotaAll("),
        Expect::Bus(Bus::NpIotaAll),
        "iota loop skipping a rule",
    );
    // Rejected: advancing before the last rule.
    let mut s = build(false);
    s.b.rows.remove("np-iota-iotaall-step", 1);
    s.b.rows.set("np-iota-iotaall-next", 0, "i", 1);
    s.b.rows.reject(
        &m,
        "before the last rule",
        Expect::Air(air_of(&m, "np-iota-iotaall-next")),
        "iota loop advancing early",
    );
}
