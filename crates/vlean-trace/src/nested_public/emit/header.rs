//! The `header` rows (`docs/nested-public/header.json`): the anchored header of the block and the
//! witness tables as provide-once chains (N2 §1.6), from the shape `shape p w.sort`
//! (`NestedPublicLayout.lean:30–49`) and the witness `w`. The whole header is emitted once, by
//! the first reader or by the family's root.

use vlean_conleche::classes::ClassSlot;
use vlean_conleche::env::ConstantInfo;
use vlean_conleche::expr::{sort0, Expr};
use vlean_conleche::generator::ClassField;
use vlean_conleche::layout::{shape, SourceEntry};
use vlean_conleche::level::Level;
use vlean_conleche::{len, Name};

use super::cx::Cx;
use super::sink::Id;
use super::{catalog, level, main, shift, tele};

/// Whether this module emits the family's rows (rather than stating its facts).
pub const EMITS: bool = true;

/// The family's roots among the certificate's judgments: the header.
pub fn roots(cx: &mut Cx) {
    hdr(cx);
}

/// The names of the 16 fields of `NpHdr` after `K`, in contract order.
pub const HDR: [&str; 16] = [
    "q",
    "nu",
    "np",
    "large",
    "k",
    "nrecs",
    "naux",
    "nslots",
    "ncls",
    "nminors",
    "nrulestot",
    "ntbls",
    "recprefix",
    "sort",
    "isprop",
    "recursive",
];

type Fields = Vec<(&'static str, u64)>;

fn cat(parts: &[&[(&'static str, u64)]]) -> Fields {
    parts.concat()
}

/// `NpHdr(K, q, nu, nP, L, k, nRecs, nAux, nSlots, nCls, nMinors, nRulesTot, nTbls, recPrefix,
/// sort, isProp, recursive)`: the 16 fields after `K` (N2 §1.6, `np-header-hdr`). The first call
/// emits the header and its tables.
pub fn hdr(cx: &mut Cx) -> [u64; 16] {
    let x = cx.x;
    let b = &x.p.original;
    let sh = shape(&x.p, &x.w.sort);
    let k = len(b.members.len());
    let n_aux = len(x.p.auxiliary.len());
    let n_recs = k + n_aux;
    let n_rules_tot: u64 = x.p.recursors().iter().map(|r| len(r.rules.len())).sum();
    let n_minors = len(x
        .w
        .read
        .slots
        .iter()
        .filter(|s| matches!(s, ClassSlot::Minor(..)))
        .count());
    let sort = cx.l(&x.w.sort);
    let h = [
        cx.q,
        b.num_universes,
        b.num_params,
        cx.large(),
        k,
        n_recs,
        n_aux,
        len(x.w.read.slots.len()),
        len(x.w.classes.len()),
        n_minors,
        n_rules_tot,
        len(x.w.tables.len()),
        b.num_params + n_recs + n_rules_tot,
        sort,
        u64::from(sh.is_prop),
        u64::from(b.recursive),
    ];
    if cx.first("NpHdr", &[]) {
        emit(cx, &h);
    }
    h
}

/// The rows of the header `h` and of its tables.
fn emit(cx: &mut Cx, h: &[u64; 16]) {
    let x = cx.x;
    let (b, w) = (&x.p.original, &x.w);
    let sh = shape(&x.p, &w.sort);
    let recursors = x.p.recursors();
    let (nu, np, large) = (b.num_universes, b.num_params, cx.large());
    let k = len(b.members.len());
    let key = cx.key;
    let hdr: Fields = HDR.iter().copied().zip(h.iter().copied()).collect();
    let (lnil, zero) = (cx.la(&[]), cx.l(&Level::Zero));
    let ps = sh.lps();
    let rs = cx.a2().to_vec();
    let sh_levels: Vec<Level> = ps.iter().map(|&p| Level::Param(p)).collect();

    // `np-header-hdr`: the arrays, `w.gen.pre` and its variables.
    cx.assume("NpAnchor", &[key[0], key[1], cx.q]);
    let params: Vec<Id> = w.params.iter().map(|e| cx.e(e)).collect();
    let params_a = cx.ea(&params);
    let holes = cx.es(&w.holes);
    let phs = tele::fvar_seq(cx, np, 0);
    let phs = cx.es(&phs);
    let chs = tele::fvar_seq(cx, k, np);
    let chs = cx.es(&chs);
    let idlv = catalog::level_params(cx, 0, nu);
    let shlv = catalog::level_params(cx, large, nu);
    let reclv = catalog::level_params(cx, 0, nu + large);
    let elim = if large == 1 { cx.param(0) } else { zero };
    let names: Vec<Id> = cx_names(cx, &sh.member_names());
    let slots: Vec<Id> = sh.member_names().iter().map(|&n| cx.slot(n)).collect();
    // The members' shifted types, holes and applications.
    let mut types = vec![];
    let mut typers = vec![];
    for m in &sh.members {
        let ty = cx.e_in(&m.cv_t.ty, &m.cv_t.level_params);
        let r = shift::linst(cx, &ps, &m.cv_t.ty, &sh_levels);
        types.push(ty);
        typers.push(cx.e(&r));
    }
    let tholes: Vec<Id> = (0..k)
        .map(|t| cx.fvar(np + t, typers[t as usize]))
        .collect();
    let tholes_a = cx.ea(&tholes);
    let heads: Vec<Id> = slots.iter().map(|&s| cx.cnst(s, shlv)).collect();
    let apps: Vec<Id> = heads.iter().map(|&f| main::apps(cx, f, &params)).collect();
    let memberapps = cx.ea(&apps);
    let rec_slots: Vec<Id> = sh.recs.iter().map(|r| cx.slot(r.cv_r.name)).collect();
    let rec_names: Vec<Id> = rec_slots.iter().map(|&s| cx.cnst(s, lnil)).collect();
    let recs = cx.ea(&rec_names);
    let n_slots = len(w.read.slots.len());
    let sort0_i = cx.e(&sort0());
    let mut pvars = params.clone();
    for s in 0..n_slots {
        pvars.push(cx.fvar(np + s, sort0_i));
    }
    let pvars_a = cx.ea(&pvars);
    let pre = cx.es(&w.gen.pre);
    let taken = tele::take(cx, &pvars, np);
    assert_eq!(taken, params_a, "pvars.take nP is not params");
    let eqres = level::code(level::cl_eq(cx, &w.sort, &Level::Zero));
    if large == 1 {
        assert!(
            level::cl_never(cx, &w.sort),
            "a large block whose sort may be zero"
        );
    }
    let hdra: Fields = vec![
        ("params", params_a),
        ("holes", holes),
        ("tholes", tholes_a),
        ("phs", phs),
        ("chs", chs),
        ("idlv", idlv),
        ("shlv", shlv),
        ("reclv", reclv),
        ("elim", elim),
        ("recs", recs),
        ("memberapps", memberapps),
    ];
    let gen: Fields = vec![("pre", pre), ("pvars", pvars_a)];
    cx.keyed(
        "np-header-hdr",
        &cat(&[&hdr, &hdra, &gen, &[("zero", zero), ("eqres", eqres)]]),
    );
    cx.keyed("np-header-close", &hdr);

    // Members and their constructors (`shape.members`).
    for (t, m) in sh.members.iter().enumerate() {
        let tt = t as u64;
        main::get(cx, &names, t);
        main::get(cx, &tholes, t);
        main::get(cx, &apps, t);
        let mem: Fields = vec![
            ("slot", slots[t]),
            ("nidx", m.n_idx),
            ("nctors", len(m.ctors.len())),
            ("type", types[t]),
            ("typer", typers[t]),
        ];
        let extra = [
            ("x", names[t]),
            ("lnil", lnil),
            ("th", tholes[t]),
            ("app", apps[t]),
            ("head", heads[t]),
        ];
        cx.keyed(
            "np-header-mem",
            &cat(&[&hdr, &hdra, &[("t", tt)], &mem, &extra]),
        );
        let mfields = [
            ("mslot", slots[t]),
            ("mnidx", m.n_idx),
            ("mnctors", len(m.ctors.len())),
            ("mtype", types[t]),
            ("mtyper", typers[t]),
        ];
        for (j, (cv, nf)) in m.ctors.iter().enumerate() {
            catalog::ctor_of(cx, cv.name, m.cv_t.name, tt, j as u64);
            let (slot, ty) = (cx.slot(cv.name), cx.e_in(&cv.ty, &cv.level_params));
            let r = shift::linst(cx, &ps, &cv.ty, &sh_levels);
            let typer = cx.e(&r);
            let ctor = [
                ("t", tt),
                ("j", j as u64),
                ("slot", slot),
                ("nf", *nf),
                ("type", ty),
                ("typer", typer),
            ];
            cx.keyed("np-header-ctor", &cat(&[&hdr, &hdra, &ctor, &mfields]));
        }
    }

    // Recursors (`shape.recs` over `p.recursors`) and their rules.
    let mut a1 = 0;
    for (r, rec) in sh.recs.iter().enumerate() {
        let original = r < k as usize;
        main::get(cx, &rec_names, r);
        let nrules = len(rec.rules.len());
        let ty = cx.e_in(&rec.cv_r.ty, &rec.cv_r.level_params);
        let gty = cx.e(&w.gtys[r]);
        let entry = [
            ("r", r as u64),
            ("a1", a1),
            ("slot", rec_slots[r]),
            ("nidx", recursors[r].num_indices),
            ("tgt", rec.tgt),
            ("nrules", nrules),
            ("type", ty),
            ("cls", w.read.rec_cls[r]),
            ("gty", gty),
            ("x", rec_names[r]),
            ("lnil", lnil),
        ];
        a1 += nrules;
        if original {
            let m = [
                ("mslot", slots[r]),
                ("mtype", types[r]),
                ("mtyper", typers[r]),
            ];
            cx.keyed("np-header-rec-orig", &cat(&[&hdr, &hdra, &entry, &m]));
        } else {
            cx.keyed("np-header-rec-aux", &cat(&[&hdr, &hdra, &entry]));
        }
        for (j, row) in rec.rules.iter().enumerate() {
            let rule = [
                ("r", r as u64),
                ("j", j as u64),
                ("ctor", cx.slot(row.ctor)),
                ("nf", row.nfields),
                ("rhs", cx.e_in(&row.rhs, &rs)),
                ("gen", cx.e(&w.gens[r][j])),
            ];
            if original {
                let (cv, _) = &sh.members[r].ctors[j];
                let ctype = cx.e_in(&cv.ty, &cv.level_params);
                let out = shift::linst(cx, &ps, &cv.ty, &sh_levels);
                let ctyper = cx.e(&out);
                cx.keyed(
                    "np-header-rule-orig",
                    &cat(&[&hdr, &rule, &[("ctype", ctype), ("ctyper", ctyper)]]),
                );
            } else {
                cx.keyed("np-header-rule-aux", &cat(&[&hdr, &rule]));
            }
        }
        if !original {
            aux(cx, &hdr, h, r, &entry, &names, &slots);
        }
    }

    // Slots of `w.read.slots` and their IHs.
    let (mut motives, mut minors) = (0, 0);
    let nil = cx.ea(&[]);
    for (s, slot) in w.read.slots.iter().enumerate() {
        let s = s as u64;
        let v = pvars[(np + s) as usize];
        main::get(cx, &pvars, (np + s) as usize);
        let var = [("v", v), ("vty", sort0_i), ("vlv", zero)];
        let sums = [("s", s), ("a1", motives), ("a2", minors)];
        match slot {
            ClassSlot::Motive(key_) => {
                let ind = cx.slot(key_.ind);
                let entry = [
                    ("ind", ind),
                    ("lvls", cx.ls(&key_.lvls)),
                    ("ds", cx.es(&key_.ds)),
                    ("cls", motives),
                    ("ctor", ind),
                ];
                cx.keyed(
                    "np-header-slot-motive",
                    &cat(&[&hdr, &gen, &sums, &entry, &var]),
                );
                motives += 1;
            }
            ClassSlot::Minor(c, ctor, ihs) => {
                let ctor = cx.slot(*ctor);
                let entry = [
                    ("ind", ctor),
                    ("lvls", lnil),
                    ("ds", nil),
                    ("cls", *c),
                    ("ctor", ctor),
                    ("nihs", len(ihs.len())),
                ];
                cx.keyed(
                    "np-header-slot-minor",
                    &cat(&[&hdr, &gen, &sums, &entry, &var]),
                );
                for (l, (field, cls)) in ihs.iter().enumerate() {
                    cx.keyed(
                        "np-header-ih",
                        &[("s", s), ("l", l as u64), ("field", *field), ("cls", *cls)],
                    );
                }
                minors += 1;
            }
        }
    }

    // Classes, their constructors, generated constructors and field kinds.
    let mut a1 = 0;
    for (c, m) in w.classes.iter().enumerate() {
        let cc = c as u64;
        let nctors = len(m.ctors.len());
        let entry = [
            ("c", cc),
            ("a1", a1),
            ("ind", cx.slot(m.ind)),
            ("lvls", cx.ls(&m.lvls)),
            ("ds", cx.es(&m.ds)),
            ("npc", m.n_pc),
            ("nidx", m.n_idx),
            ("member", m.member.map_or(0, |t| t + 1)),
            ("nctors", nctors),
            ("formerty", cx.e(&w.gen.former_tys[c])),
        ];
        a1 += nctors;
        cx.keyed("np-header-cls", &cat(&[&hdr, &entry]));
        for (j, (cv, nf)) in m.ctors.iter().enumerate() {
            let slot = cx.slot(cv.name);
            let jj = j as u64;
            cx.keyed(
                "np-header-clsctor",
                &[("c", cc), ("j", jj), ("slot", slot), ("nf", *nf)],
            );
        }
        for (j, g) in w.gen.ctors[c].iter().enumerate() {
            let jj = j as u64;
            let s = w
                .read
                .slots
                .iter()
                .position(
                    |x| matches!(x, ClassSlot::Minor(c2, k2, _) if *c2 == cc && *k2 == g.cv.name),
                )
                .expect("the minor slot of a generated constructor");
            let gc = [
                ("c", cc),
                ("j", jj),
                ("slot", cx.slot(g.cv.name)),
                ("nf", g.n_f),
                ("tyd", cx.e(&g.ty_d)),
                ("tyn", cx.e(&g.ty_n)),
                ("s", s as u64),
            ];
            cx.keyed("np-header-genctor", &gc);
            for i in 0..g.n_f {
                let (code, t, tele) = match g.kinds.get(i as usize) {
                    None | Some(ClassField::Ordinary) => (0, 0, 0),
                    Some(ClassField::Recursive(t, tele)) => (1, *t, *tele),
                };
                cx.keyed(
                    "np-header-kind",
                    &[
                        ("c", cc),
                        ("j", jj),
                        ("i", i),
                        ("code", code),
                        ("t", t),
                        ("tele", tele),
                    ],
                );
            }
        }
    }

    // Projection tables and their bodies.
    for (t, tb) in w.tables.iter().enumerate() {
        let tt = t as u64;
        let member = sh
            .member_names()
            .iter()
            .position(|&n| n == tb.struct_name)
            .expect("a table of a block member");
        let ctor = cx.slot(tb.ctor);
        cx.keyed(
            "np-header-tbl",
            &[
                ("t", tt),
                ("member", member as u64),
                ("ctor", ctor),
                ("nfields", tb.num_fields),
            ],
        );
        for i in 0..tb.num_fields {
            let body = cx.e(&tb.bodies[i as usize]);
            cx.keyed("np-header-tblbody", &[("t", tt), ("i", i), ("body", body)]);
        }
    }
}

/// The names `const(c, [])` of the constants `cs`.
fn cx_names(cx: &mut Cx, cs: &[Name]) -> Vec<Id> {
    let lnil = cx.la(&[]);
    cs.iter()
        .map(|&c| {
            let slot = cx.slot(c);
            cx.cnst(slot, lnil)
        })
        .collect()
}

/// `np-header-aux` and its `np-header-auxrule` rows for the auxiliary recursor `r` (C12,
/// `NestedPublicRelaxedCertificate.lean:200–205`).
fn aux(
    cx: &mut Cx,
    hdr: &[(&'static str, u64)],
    h: &[u64; 16],
    r: usize,
    entry: &[(&'static str, u64)],
    names: &[Id],
    slots: &[Id],
) {
    let x = cx.x;
    let sh = shape(&x.p, &x.w.sort);
    let rs = cx.a2().to_vec();
    let rec = &sh.recs[r];
    let a = r as u64 - h[4];
    let first = cx.key[1];
    // `PiTail a.constant.type (p.recPrefix + a.numIndices) (.pi dom body)`.
    let n = h[12] + x.p.recursors()[r].num_indices;
    let mut ts = vec![rec.cv_r.ty.clone()];
    for _ in 0..n {
        let Expr::ForallE(_, body) = ts.last().unwrap() else {
            panic!("the auxiliary recursor's type has too few binders");
        };
        let body = (**body).clone();
        ts.push(body);
    }
    let ids: Vec<Id> = ts.iter().map(|t| cx.e_in(t, &rs)).collect();
    let tail = catalog::pi_tail(cx, &ids);
    let Expr::ForallE(dom, body) = ts.last().unwrap() else {
        panic!("no major premise after the auxiliary recursor's prefix");
    };
    let (head, args) = main::spine(cx, dom);
    let mut f = &**dom;
    while let Expr::App(g, _) = f {
        f = g;
    }
    let Expr::Const(m, us) = f else {
        panic!("the major premise's type is not headed by a constant");
    };
    let m = *m;
    let m_slot = cx.slot(m);
    assert_eq!(
        catalog::ind_member(cx, m_slot, names, slots),
        0,
        "the auxiliary's container is a block member"
    );
    let ConstantInfo::IndInfo(_, caps) = cx.view(0).find(m).expect("the container in the view")
    else {
        panic!("the container is not an inductive");
    };
    let grec = x
        .src
        .entries
        .iter()
        .find_map(|e| match e {
            SourceEntry::Former(g, mm) if mm.former.index == m => Some(g.recursive),
            _ => None,
        })
        .expect("the container's source group");
    let i_m = caps
        .all
        .iter()
        .position(|&n| n == m)
        .expect("the container in its block") as u64;
    let (gnp, gnctors) = (caps.nparams, len(caps.ctors.len()));
    let rank = cx.rank(m_slot);
    let mut fields = cat(&[&[("block", cx.key[0]), ("first", first)], hdr]);
    fields.push(("a", a));
    fields.extend(
        entry
            .iter()
            .filter(|(n, _)| ["slot", "nidx", "tgt", "nrules", "type", "cls", "gty"].contains(n)),
    );
    let us = cx.ls(us);
    let dom_i = cx.e_in(dom, &rs);
    let body_i = cx.e_in(body, &rs);
    fields.extend([
        ("tail", tail),
        ("dom", dom_i),
        ("body", body_i),
        ("head", head),
        ("us", us),
        ("args", args),
        ("m", m_slot),
        ("gnp", gnp),
        ("gnidx", caps.n_idx),
        ("gnctors", gnctors),
        ("grec", u64::from(grec)),
        ("premise_0_rank", rank),
    ]);
    cx.ranked("np-header-aux", first, &fields);
    let gens = &x.w.gens[r];
    for (j, row) in rec.rules.iter().enumerate() {
        catalog::ctor_of(cx, row.ctor, m, i_m, j as u64);
        let ctor = cx.slot(row.ctor);
        let rank = cx.rank(ctor);
        let mut fields = cat(&[&[("block", cx.key[0]), ("first", first)], hdr]);
        let rhs = cx.e_in(&row.rhs, &rs);
        let gen = cx.e(&gens[j]);
        fields.extend([
            ("a", a),
            ("j", j as u64),
            ("m", m_slot),
            ("gnp", gnp),
            ("gnctors", gnctors),
            ("ctor", ctor),
            ("nf", row.nfields),
            ("rhs", rhs),
            ("gen", gen),
            ("premise_0_rank", rank),
        ]);
        cx.ranked("np-header-auxrule", first, &fields);
    }
}
