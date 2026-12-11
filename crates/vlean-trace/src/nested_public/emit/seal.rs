//! The `seal` rows (`docs/nested-public/seal.json`, `docs/nested-public/contract.md` §1.18): the
//! checks of the certificate fields no other family checks (one row per member and constructor),
//! the loops that close them, the `ok-*` groups and `certified`, the specification fold, the
//! admission `adm` at the block's rank `q` and the publication rows that install the block's slots.
//!
//! The digest columns (the fold's links, the block root, the recursors' seeds and rule chains)
//! are computed as the reference checker recomputes them ([`super::digest`]); the axiom-set
//! columns are the certificate's sets of the union the rows claim.

use vlean_cert::Field;
use vlean_conleche::env::ConstantInfo;
use vlean_conleche::expr::{self, Expr};
use vlean_conleche::layout::shape;
use vlean_conleche::{len, Name, Nat};
use vlean_hash as h;

use super::cx::{Cx, B};
use super::digest::Digests;
use super::roots::Root;
use super::sink::Id;
use super::{catalog, classes, generator, header, infer, iota, main, occur, recursor};
use super::{tables, tele, walk};

/// Whether this module emits the family's rows (rather than stating its facts).
pub const EMITS: bool = true;

type Fields = Vec<(&'static str, u64)>;

/// The family's roots: the whole seal of the block, from the member checks to the publication.
pub fn roots(cx: &mut Cx) {
    if cx.first("NpSeal", &[]) {
        seal(cx);
    }
}

/// `NpAnchor(K, q)`, which `np-seal-adm` provides once: the seal's rows when they are emitted,
/// else the fact stated.
pub fn anchor(cx: &mut Cx) {
    if cx.sealed {
        roots(cx);
    } else {
        let k = cx.key;
        cx.assume("NpAnchor", &[k[0], k[1], cx.q]);
    }
}

/// The names of `NpHdrA`'s fields after `K` in the seal's rows.
const HDRA: [&str; 12] = [
    "params",
    "holes",
    "tholes",
    "phs",
    "chs",
    "idlv",
    "shlv",
    "reclv",
    "elim",
    "names",
    "recs",
    "memberapps",
];

fn hdr_fields(cx: &mut Cx) -> Fields {
    let h = header::hdr(cx);
    header::HDR.iter().copied().zip(h).collect()
}

fn hdra_fields(cx: &mut Cx) -> Fields {
    let a = header::hdr_a(cx);
    HDRA.iter().copied().zip(a).collect()
}

/// `NpMem(K, t, …)` as the fields `t, slot, nidx, nctors, type, type_r`.
fn mem_fields(cx: &mut Cx, t: usize) -> Fields {
    let [slot, nidx, nctors, ty, ty_r] = header::mem(cx, t);
    vec![
        ("t", t as u64),
        ("slot", slot),
        ("nidx", nidx),
        ("nctors", nctors),
        ("type", ty),
        ("type_r", ty_r),
    ]
}

/// `NpCtorE(K, t, j, …)` as the fields `j, ctor, nf, ctor_type, ctor_type_r`.
fn ctor_fields(cx: &mut Cx, t: usize, j: usize) -> Fields {
    let [slot, nf, ty, ty_r] = header::ctor_e(cx, t, j);
    vec![
        ("j", j as u64),
        ("ctor", slot),
        ("nf", nf),
        ("ctor_type", ty),
        ("ctor_type_r", ty_r),
    ]
}

/// `NpRecE(K, r, …)` as the fields `rec_slot … rec_gty`.
fn rec_fields(cx: &mut Cx, r: usize) -> Fields {
    let [slot, nidx, tgt, nrules, ty, cls, gty] = header::rec_e(cx, r);
    vec![
        ("rec_slot", slot),
        ("rec_nidx", nidx),
        ("rec_tgt", tgt),
        ("rec_nrules", nrules),
        ("rec_type", ty),
        ("rec_cls", cls),
        ("rec_gty", gty),
    ]
}

fn get(fields: &Fields, name: &str) -> u64 {
    fields
        .iter()
        .find(|(n, _)| *n == name)
        .unwrap_or_else(|| panic!("no field {name}"))
        .1
}

fn cat(parts: &[&Fields]) -> Fields {
    parts.iter().flat_map(|p| p.iter().copied()).collect()
}

/// `NpInfer(K, b, h, d, e, ty)` of an observed check of `check_relaxed` at bundle `b`, depth `d`,
/// of the term whose id is `e`: returns `h` and the id of `ty`.
fn infer_at(cx: &mut Cx, b: B, d: Nat, e: Id) -> (u64, Id) {
    let roots = cx.roots.clone();
    for r in roots.iter() {
        if let Root::Infer {
            b: bs,
            d: d2,
            e: e2,
            ty,
            t,
        } = r
        {
            if bs.contains(&b) && *d2 == d && cx.e(e2) == e {
                let h = infer::infer(cx, b, d, e2, ty, t);
                return (h, cx.e(ty));
            }
        }
    }
    panic!("no observed InferAt at bundle {b}, depth {d}");
}

/// The binders of `e` peeled `n` times (`e` first, the tail last).
fn peel(e: &Expr, n: Nat) -> Vec<Expr> {
    let mut ts = vec![e.clone()];
    for _ in 0..n {
        let Expr::ForallE(_, b) = ts.last().unwrap() else {
            panic!("a type with too few binders");
        };
        let b = (**b).clone();
        ts.push(b);
    }
    ts
}

fn seal(cx: &mut Cx) {
    let x = cx.x;
    let sh = shape(&x.p, &x.w.sort);
    let k = sh.members.len();
    let hdr = hdr_fields(cx);
    let hdra = hdra_fields(cx);
    let np = get(&hdr, "np");
    let recprefix = get(&hdr, "recprefix");
    let sort = get(&hdr, "sort");
    let (isprop, large) = (get(&hdr, "isprop"), get(&hdr, "large"));
    let block_ids: Vec<Id> = {
        let mut d = Digests::default();
        d.expr_entries(cx.sink(), cx.key[0])
    };
    let rs = cx.a2().to_vec();

    // Members (C8, C11, C14, C15, C17, C18).
    for t in 0..k {
        let m = &sh.members[t];
        let mem = mem_fields(cx, t);
        let nidx = m.n_idx;
        let ps = m.cv_t.level_params.clone();
        // formerTelescopes: `NpPiAll` of the raw type.
        let (ds, res) = cx.raw_in(&ps, |cx| tele::pi_all(cx, &m.cv_t.ty));
        assert_eq!(len(ds.len()), np + nidx, "formerTelescopes");
        let (tele_ds, tele_res) = cx.raw_in(&ps, |cx| (cx.es(&ds), cx.e(&res)));
        // originalMajors.
        let rec = rec_fields(cx, t);
        let rc = &sh.recs[t];
        let mi = recprefix + nidx;
        let ts = peel(&rc.cv_r.ty, mi);
        let ids: Vec<Id> = ts.iter().map(|e| cx.e_in(e, &rs)).collect();
        let major = catalog::pi_tail(cx, &ids);
        let Expr::ForallE(dom, _) = ts.last().unwrap() else {
            panic!("no major premise");
        };
        let major_dom = cx.e(dom);
        let (head, args) = main::spine(cx, dom);
        let arg_ids = spine_args(cx, dom);
        let lead = tele::take(cx, &arg_ids, np);
        tele::bvar_seq(cx, np, mi);
        // formersTyped.
        let ty_r = get(&mem, "type_r");
        let (typed_h, typed_sort) = infer_at(cx, 0, 0, ty_r);
        // formersSort.
        let (sds, sbody) = tele::strip(cx, false, &m.cv_t.ty, np + nidx).expect("formersSort");
        let (strip_ds, strip_body) = (cx.es(&sds), cx.e(&sbody));
        // opened.
        let (_, obody) = tele::open(cx, &m.cv_t.ty, np, 0).expect("opened");
        let open_body = cx.e(&obody);
        // indices.
        memidx(cx, t, &hdr, &mem, np, nidx);
        let extra: Fields = vec![
            ("tele_ds", tele_ds),
            ("tele_res", tele_res),
            ("major", major),
            ("major_dom", major_dom),
            ("major_head", head),
            ("major_args", args),
            ("major_lead", lead),
            ("typed_h", typed_h),
            ("typed_sort", typed_sort),
            ("strip_ds", strip_ds),
            ("strip_body", strip_body),
            ("open_body", open_body),
        ];
        cx.keyed("np-seal-member", &cat(&[&hdr, &hdra, &mem, &rec, &extra]));
    }

    // Constructors (C10, C19).
    for (t, m) in sh.members.iter().enumerate() {
        let mem = mem_fields(cx, t);
        for (j, (cv, nf)) in m.ctors.iter().enumerate() {
            let ctor = ctor_fields(cx, t, j);
            let nf = *nf;
            // ctorHeads, over the raw type.
            let ps = cv.level_params.clone();
            let ts = peel(&cv.ty, np + nf);
            let ids: Vec<Id> = ts.iter().map(|e| cx.e_in(e, &ps)).collect();
            let heads_body = catalog::pi_tail(cx, &ids);
            let (heads_head, heads_args) = cx.raw_in(&ps, |cx| main::spine(cx, ts.last().unwrap()));
            // CtorCertAt.typed.
            let ctor_type_r = get(&ctor, "ctor_type_r");
            let (typed_h, typed_sort) = infer_at(cx, 1, 0, ctor_type_r);
            // CtorCertAt.strip.
            let (pre, cbody) = tele::strip(cx, false, &cv.ty, np + nf).expect("CtorCertAt.strip");
            let (strip_pre, strip_body) = (cx.es(&pre), cx.e(&cbody));
            let (strip_head, strip_args) = main::spine(cx, &cbody);
            let cargs = spine_args(cx, &cbody);
            let strip_ps = tele::take(cx, &cargs, np);
            tele::bvar_seq(cx, np, np + nf);
            // CtorCertAt.opened.
            let (ps_, rest) = tele::open(cx, &cv.ty, np, 0).expect("CtorCertAt.opened");
            let (_, tbody) = tele::open(cx, &m.cv_t.ty, np, 0).expect("CtorCertAt.opened");
            let (xs, resid) = tele::open(cx, &rest, nf, np).expect("CtorCertAt.opened");
            let (open_head, open_args) = main::spine(cx, &resid);
            let rargs = spine_args(cx, &resid);
            let open_ps = tele::take(cx, &rargs, np);
            let open_idx = tele::drop_l(cx, &rargs, np);
            let open_xs = cx.es(&xs);
            let ps_i = cx.es(&ps_);
            assert_eq!(
                open_ps, ps_i,
                "the residual's parameters are the opened ones"
            );
            // CtorCertAt.fields, over the observed `FieldsAt` of the certificate.
            let idx_e: Vec<Expr> = expr::get_app_args(&resid)[np as usize..].to_vec();
            assert_eq!(
                cx.l(&sh.res_sort),
                sort,
                "the shape's result sort is the header's"
            );
            walk::fields_at(
                cx,
                1,
                isprop,
                large,
                &sh.res_sort,
                np,
                &xs,
                &idx_e,
                0,
                &x.t.ctors[t][j].fields,
            );
            assert_eq!(cx.es(&idx_e), open_idx, "the indices are the residual's");
            let extra: Fields = vec![
                ("heads_body", heads_body),
                ("heads_head", heads_head),
                ("heads_args", heads_args),
                ("typed_h", typed_h),
                ("typed_sort", typed_sort),
                ("strip_pre", strip_pre),
                ("strip_body", strip_body),
                ("strip_head", strip_head),
                ("strip_args", strip_args),
                ("strip_ps", strip_ps),
                ("open_ps", open_ps),
                ("open_rest", cx.e(&rest)),
                ("open_tbody", cx.e(&tbody)),
                ("open_xs", open_xs),
                ("open_resid", cx.e(&resid)),
                ("open_head", open_head),
                ("open_args", open_args),
                ("open_idx", open_idx),
            ];
            cx.keyed("np-seal-ctor", &cat(&[&hdr, &hdra, &mem, &ctor, &extra]));
        }
    }

    // recursiveFlag: `syntacticRecursive` from the first constructor of the first member, in
    // core `List.any`'s recursion (a `true` head ends it).
    let formers: Vec<Expr> = sh
        .members
        .iter()
        .map(|m| expr::cnst(m.cv_t.name, vec![]))
        .collect();
    let mut chain = vec![];
    let (mut t, mut j) = (0, 0);
    let mut acc = 0;
    loop {
        if t == k {
            break;
        }
        let m = &sh.members[t];
        if j == m.ctors.len() {
            chain.push((t, j, false));
            t += 1;
            j = 0;
            continue;
        }
        let cv = &m.ctors[j].0;
        let ps = cv.level_params.clone();
        let hit = cx.raw_in(&ps, |cx| occur::pi_dom_ment(cx, &cv.ty, &formers));
        chain.push((t, j, hit));
        if hit {
            acc = 1;
            break;
        }
        j += 1;
    }
    if acc == 0 {
        cx.keyed("np-seal-recflag-nil", &hdr);
    }
    for &(t, j, hit) in chain.iter().rev() {
        if j == sh.members[t].ctors.len() {
            let mem = mem_fields(cx, t);
            cx.keyed("np-seal-recflag-next", &cat(&[&mem, &vec![("acc", acc)]]));
            continue;
        }
        let mut f = ctor_fields(cx, t, j);
        f.push(("t", t as u64));
        if hit {
            cx.keyed("np-seal-recflag-hit", &f);
        } else {
            f.push(("acc", acc));
            cx.keyed("np-seal-recflag-miss", &f);
        }
    }
    assert_eq!(acc, get(&hdr, "recursive"), "recursiveFlag");

    // The loops over members, constructors, classes and auxiliaries.
    cx.keyed("np-seal-memokall-nil", &[]);
    for t in 0..k {
        cx.keyed("np-seal-memokall-step", &[("t", t as u64)]);
    }
    cx.keyed("np-seal-ctorokall-nil", &[]);
    for (t, m) in sh.members.iter().enumerate() {
        for j in 0..m.ctors.len() {
            cx.keyed(
                "np-seal-ctorokall-step",
                &[("t", t as u64), ("j", j as u64)],
            );
        }
        let mem = mem_fields(cx, t);
        cx.keyed("np-seal-ctorokall-next", &mem);
    }
    cx.keyed("np-seal-seedall-nil", &[]);
    for c in 0..x.w.classes.len() {
        let cls = header::cls(cx, c);
        if cls.member != 0 {
            let f: Fields = vec![
                ("c", c as u64),
                ("ind", cls.ind),
                ("lvls", cls.lvls),
                ("ds", cls.ds),
                ("npc", cls.n_pc),
                ("cls_nidx", cls.n_idx),
                ("member", cls.member),
                ("cls_nctors", cls.n_ctors),
                ("former_ty", cls.former_ty),
            ];
            cx.keyed("np-seal-seedall-member", &f);
        } else {
            cx.keyed("np-seal-seedall-outside", &[("c", c as u64)]);
        }
    }
    cx.keyed("np-seal-auxall-nil", &[]);
    for a in 0..x.p.auxiliary.len() {
        let r = k + a;
        let rec = rec_fields(cx, r);
        let (m, gnp, gnctors) = aux_container(cx, r);
        let f: Fields = vec![
            ("a", a as u64),
            ("m", m),
            ("gnp", gnp),
            ("gnctors", gnctors),
        ];
        cx.keyed("np-seal-auxall-step", &cat(&[&hdr, &rec, &f]));
    }

    // The groups and the certified fact.
    cx.keyed("np-seal-ok-header", &hdr);
    cx.keyed("np-seal-ok-members", &hdr);
    cx.keyed("np-seal-ok-ctors", &hdr);
    classes::classes(cx);
    cx.keyed("np-seal-ok-classes", &[]);
    // `NpRootOk` and every `NpSeedOk` are given by the `walk` family's roots (the observed
    // `RootCertAt` and `SeedCertAt` checks).
    cx.keyed("np-seal-ok-root", &hdr);
    generator::gen(cx);
    cx.keyed("np-seal-ok-gen", &[]);
    recursor::done(cx);
    cx.keyed("np-seal-ok-recs", &[]);
    tables::done(cx);
    cx.keyed("np-seal-ok-tables", &[]);
    iota::iota_all(cx);
    cx.keyed("np-seal-ok-iota", &hdr);
    cx.keyed("np-seal-ok-aux", &hdr);
    cx.keyed("np-seal-certified", &[]);

    publish(cx, &hdr, &block_ids);
}

/// The ids of the arguments of the spine of the judged term `e`.
fn spine_args(cx: &mut Cx, e: &Expr) -> Vec<Id> {
    let mut args = vec![];
    let mut f = e;
    while let Expr::App(g, a) = f {
        args.push(a.as_ref());
        f = g;
    }
    args.reverse();
    args.into_iter().map(|a| cx.e(a)).collect()
}

/// `indices` (:216–219) of member `t`: `memidx-nil`, then one `memidx-step` per index binder.
fn memidx(cx: &mut Cx, t: usize, hdr: &Fields, mem: &Fields, np: Nat, nidx: Nat) {
    cx.keyed("np-seal-memidx-nil", &[("t", t as u64)]);
    if nidx == 0 {
        return;
    }
    let x = cx.x;
    let sh = shape(&x.p, &x.w.sort);
    let ty = &sh.members[t].cv_t.ty;
    let (fvs, trest) = tele::open(cx, ty, np + nidx, 0).expect("indices");
    let fv_ids: Vec<Id> = fvs.iter().map(|f| cx.e(f)).collect();
    let (tfvs, trest) = (cx.ea(&fv_ids), cx.e(&trest));
    for i in 0..nidx {
        let at = (np + i) as usize;
        let fv = main::get(cx, &fv_ids, at);
        let Expr::FVar(_, ann) = &fvs[at] else {
            panic!("an opened binder is not a free variable");
        };
        let fv_type = cx.e(ann);
        let (inf_h, inf_sort) = infer_at(cx, 1, np + i, fv_type);
        let f: Fields = vec![
            ("i", i),
            ("tfvs", tfvs),
            ("trest", trest),
            ("fv", fv),
            ("fv_type", fv_type),
            ("inf_h", inf_h),
            ("inf_sort", inf_sort),
        ];
        cx.keyed("np-seal-memidx-step", &cat(&[hdr, mem, &f]));
    }
}

/// `NpAux(K, a, m, gNP, gNctors)` of the auxiliary recursor `r` (`shape.recs[r]`): the container
/// heading its major premise, with the source view's parameter and constructor counts.
fn aux_container(cx: &mut Cx, r: usize) -> (Id, Nat, Nat) {
    let x = cx.x;
    let sh = shape(&x.p, &x.w.sort);
    let recprefix = header::hdr(cx)[12];
    let n = recprefix + x.p.recursors()[r].num_indices;
    let ts = peel(&sh.recs[r].cv_r.ty, n);
    let Expr::ForallE(dom, _) = ts.last().unwrap() else {
        panic!("no major premise after the auxiliary recursor's prefix");
    };
    let mut f = &**dom;
    while let Expr::App(g, _) = f {
        f = g;
    }
    let Expr::Const(m, _) = f else {
        panic!("the major premise's type is not headed by a constant");
    };
    let m: Name = *m;
    let Some(ConstantInfo::IndInfo(_, caps)) = cx.view(0).find(m) else {
        panic!("the container is not an inductive of the source view");
    };
    (cx.slot(m), caps.nparams, len(caps.ctors.len()))
}

/// The specification fold, the admission at `q` and the publication rows
/// (`docs/nested-public/contract.md` §1.18, restored from `1c75dc83:rule/nested/publish.rs`).
fn publish(cx: &mut Cx, hdr: &Fields, block_ids: &[Id]) {
    let x = cx.x;
    let sh = shape(&x.p, &x.w.sort);
    let k = sh.members.len();
    let q = cx.q;
    let block = cx.key[0];
    let mut d = Digests::default();
    let empty = cx.axiom_union(&[]);

    // The specification fold.
    let initial = h::hash_tagged(
        h::tag::ADDR_BLOCK,
        &[get(hdr, "nu"), get(hdr, "np"), k as u64],
        &[],
    )
    .expect("a block header");
    cx.row_with(
        "np-seal-spec-nil",
        &keyed(cx, hdr),
        &[("chain", digest(initial))],
        None,
    );
    let mut chain = initial;
    let mut prior = empty;
    let mut offset = 0;
    let mut ctor_specs = vec![];
    for (t, m) in sh.members.iter().enumerate() {
        let mem = mem_fields(cx, t);
        let slot = get(&mem, "slot");
        let nctors = get(&mem, "nctors");
        let entry = main::get(cx, block_ids, t);
        let (rel, own) = spec_entry(cx, &mut d, block, slot);
        let s = d.slot(cx.sink(), slot);
        let mut cs = h::hash_tagged(h::tag::IND_SPEC, &[nctors], &[h::from_u32s(s.name), rel])
            .expect("a member specification");
        let fold: Fields = vec![("entry", entry), ("parent", slot), ("type_axioms", own)];
        cx.row_with(
            "np-seal-spec-ctor-nil",
            &keyed(cx, &cat(&[&mem, &fold])),
            &[("relative", digest(rel)), ("chain", digest(cs))],
            None,
        );
        let mut cax = own;
        for j in 0..m.ctors.len() {
            let ctor = ctor_fields(cx, t, j);
            let cslot = get(&ctor, "ctor");
            let (rel, own) = spec_entry(cx, &mut d, block, cslot);
            let next_ax = cx.axiom_union(&[cax, own]);
            let s = d.slot(cx.sink(), cslot);
            let next = h::compress(&h::compress(&cs, &h::from_u32s(s.name)), &rel);
            let f: Fields = vec![
                ("t", t as u64),
                ("entry", entry),
                ("parent", slot),
                ("type_axioms", own),
                ("prior_axioms", cax),
                ("next_axioms", next_ax),
            ];
            cx.row_with(
                "np-seal-spec-ctor-step",
                &keyed(cx, &cat(&[&ctor, &f])),
                &[
                    ("relative", digest(rel)),
                    ("previous", digest(cs)),
                    ("chain", digest(next)),
                ],
                None,
            );
            cs = next;
            cax = next_ax;
        }
        let next_ax = cx.axiom_union(&[prior, cax]);
        let f: Fields = vec![
            ("offset", offset),
            ("member_axioms", cax),
            ("prior_axioms", prior),
            ("next_axioms", next_ax),
        ];
        cx.row_with(
            "np-seal-spec-member",
            &keyed(cx, &cat(&[&mem, &f])),
            &[("previous", digest(chain)), ("ctor_spec", digest(cs))],
            None,
        );
        ctor_specs.push((cs, cax));
        chain = h::compress(&chain, &cs);
        prior = next_ax;
        offset += nctors;
    }
    let (root, ax) = (chain, prior);
    let opening = cx.source_block(sh.members[0].cv_t.name);
    assert_eq!(
        h::to_u32s(&root),
        opening.address,
        "the specification fold is not the block's address"
    );
    cx.row_with(
        "np-seal-spec-root",
        &keyed(cx, &[("offset", offset), ("ax", ax)]),
        &[("chain", digest(root))],
        None,
    );

    // The admission span and the admission.
    let first = cx.key[1];
    cx.row(
        "admission-span",
        &[("owner", block), ("first", first), ("last", q)],
    );
    let adm = cat(&[hdr, &vec![("block_axioms", ax), ("offset", offset)]]);
    cx.row_with(
        "np-seal-adm",
        &keyed(cx, &adm),
        &[("root", digest(root)), ("chain", digest(root))],
        Some(q),
    );

    // The publication rows, recursor by recursor.
    // The recursor record's motives and minors: one per class and per class constructor.
    let (ncls, nminors) = (get(hdr, "ncls"), get(hdr, "nminors"));
    let (np, u) = (get(hdr, "np"), get(hdr, "nu") + get(hdr, "large"));
    let mut spec = initial;
    let (mut offset, mut total) = (0, 0);
    for (r, rc) in sh.recs.iter().enumerate() {
        let original = r < k;
        let rec = rec_fields(cx, r);
        let rec_slot = get(&rec, "rec_slot");
        let nrules = get(&rec, "rec_nrules");
        let rs = d.slot(cx.sink(), rec_slot);
        let rec_ty = d.expr(cx.sink(), rs.ty);
        let seed = h::hash_tagged(
            h::tag::INFO_REC,
            &[u, np, get(&rec, "rec_nidx"), ncls, nminors, 0, nrules],
            &[h::from_u32s(rs.name), rec_ty],
        )
        .expect("a recursor seed");
        let at: Fields = vec![("i", r as u64), ("offset", offset), ("ax", ax)];
        // The rule chain.
        let mut rules = seed;
        for (j, _) in rc.rules.iter().enumerate() {
            let [ctor, nfields, rhs, gen] = header::rule_e(cx, r, j);
            let item = h::rec_rule(&h::RecRule {
                ctor: h::from_u32s(cx.sink().address(ctor)),
                nfields,
                rhs: d.expr(cx.sink(), rhs),
            })
            .expect("a recursor rule");
            let next = h::compress(&rules, &item);
            let rule: Fields = vec![("nfields", nfields), ("rhs", rhs), ("gen", gen)];
            let (name, fields) = if original {
                let ctor_f = ctor_fields(cx, r, j);
                assert_eq!(get(&ctor_f, "ctor"), ctor, "the rule's constructor");
                (
                    "np-seal-publish-ctor",
                    cat(&[hdr, &rec, &at, &ctor_f, &rule]),
                )
            } else {
                let f: Fields = vec![("j", j as u64), ("ctor", ctor)];
                ("np-seal-publish-rule", cat(&[hdr, &rec, &at, &f, &rule]))
            };
            cx.row_with(
                name,
                &keyed(cx, &fields),
                &[
                    ("previous", digest(rules)),
                    ("next", digest(next)),
                    ("root", digest(root)),
                ],
                Some(q),
            );
            rules = next;
        }
        let digests = |extra: &[(&'static str, h::Digest)]| -> Vec<(&'static str, Field)> {
            [
                ("spec", spec),
                ("root", root),
                ("seed", seed),
                ("rules", rules),
            ]
            .iter()
            .chain(extra)
            .map(|&(n, v)| (n, digest(v)))
            .collect()
        };
        if original {
            let c = sh.members[r].cv_t.name;
            let c = cx.slot(c);
            let entry = main::get(cx, block_ids, r);
            let (cs, cax) = ctor_specs[r];
            let f: Fields = vec![
                ("total", total),
                ("c", c),
                ("entry", entry),
                ("ctor_axioms", cax),
            ];
            cx.row_with(
                "np-seal-publish-type",
                &keyed(cx, &cat(&[hdr, &rec, &at, &f])),
                &digests(&[("ctor_spec", cs)]),
                Some(q),
            );
            spec = h::compress(&spec, &cs);
            offset += nrules;
        } else {
            let c = cx.slot(sh.members[0].cv_t.name);
            let entry = main::get(cx, block_ids, 0);
            let a = (r - k + 1) as u64;
            assert!(a <= 99, "more than 99 auxiliary recursors");
            let (two, tens, ones) = if a < 10 {
                (0, 0, a)
            } else {
                (1, a / 10, a % 10)
            };
            let f: Fields = vec![
                ("total", total),
                ("c", c),
                ("entry", entry),
                ("rec_two_digits", two),
                ("rec_tens", tens),
                ("rec_ones", ones),
            ];
            cx.row_with(
                "np-seal-publish-aux",
                &keyed(cx, &cat(&[hdr, &rec, &at, &f])),
                &digests(&[]),
                Some(q),
            );
        }
        total += nrules;
    }
    assert_eq!(
        spec, root,
        "the publication's outer chain does not end at the root"
    );
}

/// The block-relative digest of `slot`'s type under `block` and the axiom set of the constants it
/// mentions outside the block (`BlockHash`, `BlockAxioms`).
fn spec_entry(cx: &mut Cx, d: &mut Digests, block: Id, slot: Id) -> (h::Digest, Id) {
    let s = d.slot(cx.sink(), slot);
    let rel = d.block_expr(cx.sink(), block, s.ty);
    let mut sets = vec![];
    let mut seen = std::collections::HashSet::new();
    let mut pending = vec![s.ty];
    let own_slots = own_slots(cx, d, block);
    while let Some(e) = pending.pop() {
        if !seen.insert(e) {
            continue;
        }
        match expr_node(cx, d, e) {
            vlean_cert::ExprNode::Const { slot, .. } if !own_slots.contains(&slot) => {
                sets.push(d.slot(cx.sink(), slot).ax);
            }
            vlean_cert::ExprNode::App { function, argument } => {
                pending.extend([function, argument])
            }
            vlean_cert::ExprNode::Pi { domain, body }
            | vlean_cert::ExprNode::Lam { domain, body } => pending.extend([domain, body]),
            vlean_cert::ExprNode::Let { ty, value, body } => pending.extend([ty, value, body]),
            vlean_cert::ExprNode::Proj { target, .. } => pending.push(target),
            _ => (),
        }
    }
    let own = cx.axiom_union(&sets);
    (rel, own)
}

fn own_slots(cx: &mut Cx, d: &mut Digests, block: Id) -> Vec<Id> {
    d.expr_entries(cx.sink(), block)
        .into_iter()
        .filter_map(|e| match expr_node(cx, d, e) {
            vlean_cert::ExprNode::Const { slot, .. } => Some(slot),
            _ => None,
        })
        .collect()
}

fn expr_node(cx: &mut Cx, d: &mut Digests, e: Id) -> vlean_cert::ExprNode {
    d.node(cx.sink(), e)
}

fn digest(d: h::Digest) -> Field {
    Field::Digest(h::to_u32s(&d))
}

/// `fields` after the key `block`, `first`.
fn keyed(cx: &Cx, fields: &[(&'static str, u64)]) -> Fields {
    let mut all = vec![("block", cx.key[0]), ("first", cx.key[1])];
    all.extend_from_slice(fields);
    all
}
