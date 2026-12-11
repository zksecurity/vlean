//! The `header` rows (`docs/nested-public/header.json`): the anchored header of the block and the
//! witness tables as provide-once chains (`docs/nested-public/contract.md` §1.6), from the shape
//! `shape p w.sort` (`NestedPublicLayout.lean:30–49`) and the witness `w`. The whole header is
//! emitted once, by the first reader or by the family's root.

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
/// sort, isProp, recursive)`: the 16 fields after `K` (`docs/nested-public/contract.md` §1.6,
/// `np-header-hdr`). The first call emits the header and its tables.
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
    let (nu, np, large) = (b.num_universes, b.num_params, cx.large());
    let k = len(b.members.len());
    let hdr: Fields = HDR.iter().copied().zip(h.iter().copied()).collect();
    let (lnil, zero) = (cx.la(&[]), cx.l(&Level::Zero));
    let ps = sh.lps();
    let sh_levels: Vec<Level> = ps.iter().map(|&p| Level::Param(p)).collect();

    // `np-header-hdr`: the arrays, `w.gen.pre` and its variables.
    super::seal::anchor(cx);
    let params: Vec<Id> = w.params.iter().map(|e| cx.e(e)).collect();
    let params_a = cx.ea(&params);
    let shlv = catalog::level_params(cx, large, nu);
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
    let a = hdr_a_of(cx);
    assert_eq!(
        [a[0], a[2], a[6], a[10], a[11]],
        [params_a, tholes_a, shlv, recs, memberapps],
        "the header's arrays"
    );
    let hdra: Fields = [
        "params",
        "holes",
        "tholes",
        "phs",
        "chs",
        "idlv",
        "shlv",
        "reclv",
        "elim",
        "",
        "recs",
        "memberapps",
    ]
    .into_iter()
    .zip(a)
    .filter(|(n, _)| !n.is_empty())
    .collect();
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
        let mem: Fields = ["slot", "nidx", "nctors", "type", "typer"]
            .into_iter()
            .zip(mem_of(cx, t))
            .collect();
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
        for (j, (cv, _)) in m.ctors.iter().enumerate() {
            catalog::ctor_of(cx, cv.name, m.cv_t.name, tt, j as u64);
            let [slot, nf, ty, typer] = ctor_e_of(cx, t, j);
            let ctor = [
                ("t", tt),
                ("j", j as u64),
                ("slot", slot),
                ("nf", nf),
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
        let [slot, nidx, tgt, nrules, ty, cls, gty] = rec_e_of(cx, r);
        assert_eq!(slot, rec_slots[r]);
        let entry = [
            ("r", r as u64),
            ("a1", a1),
            ("slot", slot),
            ("nidx", nidx),
            ("tgt", tgt),
            ("nrules", nrules),
            ("type", ty),
            ("cls", cls),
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
        for (j, _) in rec.rules.iter().enumerate() {
            let [ctor, nf, rhs, gen] = rule_e_of(cx, r, j);
            let rule = [
                ("r", r as u64),
                ("j", j as u64),
                ("ctor", ctor),
                ("nf", nf),
                ("rhs", rhs),
                ("gen", gen),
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
    for (s, slot) in w.read.slots.iter().enumerate() {
        let s = s as u64;
        let v = pvars[(np + s) as usize];
        main::get(cx, &pvars, (np + s) as usize);
        let var = [("v", v), ("vty", sort0_i), ("vlv", zero)];
        let sums = [("s", s), ("a1", motives), ("a2", minors)];
        let f = slot_of(cx, s as usize);
        match slot {
            ClassSlot::Motive(_) => {
                assert_eq!(f.cls, motives);
                let entry = [
                    ("ind", f.ind),
                    ("lvls", f.lvls),
                    ("ds", f.ds),
                    ("cls", f.cls),
                    ("ctor", f.ctor),
                ];
                cx.keyed(
                    "np-header-slot-motive",
                    &cat(&[&hdr, &gen, &sums, &entry, &var]),
                );
                motives += 1;
            }
            ClassSlot::Minor(_, _, ihs) => {
                let entry = [
                    ("ind", f.ind),
                    ("lvls", f.lvls),
                    ("ds", f.ds),
                    ("cls", f.cls),
                    ("ctor", f.ctor),
                    ("nihs", f.n_ihs),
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
        let f = cls_of(cx, c);
        let nctors = f.n_ctors;
        let entry = [
            ("c", cc),
            ("a1", a1),
            ("ind", f.ind),
            ("lvls", f.lvls),
            ("ds", f.ds),
            ("npc", f.n_pc),
            ("nidx", f.n_idx),
            ("member", f.member),
            ("nctors", nctors),
            ("formerty", f.former_ty),
        ];
        a1 += nctors;
        cx.keyed("np-header-cls", &cat(&[&hdr, &entry]));
        for j in 0..m.ctors.len() {
            let (slot, nf) = cls_ctor_of(cx, c, j);
            cx.keyed(
                "np-header-clsctor",
                &[("c", cc), ("j", j as u64), ("slot", slot), ("nf", nf)],
            );
        }
        for (j, g) in w.gen.ctors[c].iter().enumerate() {
            let jj = j as u64;
            let [slot, nf, tyd, tyn, s] = gen_ctor_of(cx, c, j);
            let gc = [
                ("c", cc),
                ("j", jj),
                ("slot", slot),
                ("nf", nf),
                ("tyd", tyd),
                ("tyn", tyn),
                ("s", s),
            ];
            cx.keyed("np-header-genctor", &gc);
            for i in 0..g.n_f {
                let (code, t, tele) = kind_of(cx, c, j, i as usize);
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
        let [member, ctor, nfields] = tbl_of(cx, t);
        cx.keyed(
            "np-header-tbl",
            &[
                ("t", tt),
                ("member", member),
                ("ctor", ctor),
                ("nfields", nfields),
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

// The header's facts as their readers see them. Each reader calls one of these: it emits the
// header (once) and returns the fact's fields after `K` and its indices, computed as the header's
// own rows carry them.

/// `NpHdrA(K, params, holes, tHoles, phs, chs, idLv, shLv, recLv, elim, names, recs,
/// memberApps)`: the 12 fields after `K` (`names` is the block, `K`'s first id).
pub fn hdr_a(cx: &mut Cx) -> [Id; 12] {
    hdr(cx);
    hdr_a_of(cx)
}

fn hdr_a_of(cx: &mut Cx) -> [Id; 12] {
    let x = cx.x;
    let (b, w) = (&x.p.original, &x.w);
    let sh = shape(&x.p, &w.sort);
    let (nu, np, large) = (b.num_universes, b.num_params, cx.large());
    let k = len(b.members.len());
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
    let elim = if large == 1 {
        cx.param(0)
    } else {
        cx.l(&Level::Zero)
    };
    let mut tholes = vec![];
    let mut apps = vec![];
    for t in 0..sh.members.len() {
        let [slot, _, _, _, typer] = mem_of(cx, t);
        tholes.push(cx.fvar(np + len(t), typer));
        let head = cx.cnst(slot, shlv);
        apps.push(main::apps(cx, head, &params));
    }
    let (tholes, memberapps) = (cx.ea(&tholes), cx.ea(&apps));
    let lnil = cx.la(&[]);
    let recs: Vec<Id> = sh
        .recs
        .iter()
        .map(|r| {
            let slot = cx.slot(r.cv_r.name);
            cx.cnst(slot, lnil)
        })
        .collect();
    let recs = cx.ea(&recs);
    [
        params_a, holes, tholes, phs, chs, idlv, shlv, reclv, elim, cx.key[0], recs, memberapps,
    ]
}

/// The A2 image of a block entry's stored type (`NpLInst(type, shLv)`).
fn typer(cx: &mut Cx, ty: &Expr) -> Id {
    let sh = shape(&cx.x.p, &cx.x.w.sort);
    let ps = sh.lps();
    let us: Vec<Level> = ps.iter().map(|&p| Level::Param(p)).collect();
    let r = shift::linst(cx, &ps, ty, &us);
    cx.e(&r)
}

/// `NpMem(K, t, slot, nIdx, nCtors, type, typeR)`: member `t`, `type` raw over `formals nu` and
/// `typeR` its A2 image.
pub fn mem(cx: &mut Cx, t: usize) -> [Id; 5] {
    hdr(cx);
    mem_of(cx, t)
}

fn mem_of(cx: &mut Cx, t: usize) -> [Id; 5] {
    let sh = shape(&cx.x.p, &cx.x.w.sort);
    let m = &sh.members[t];
    [
        cx.slot(m.cv_t.name),
        m.n_idx,
        len(m.ctors.len()),
        cx.e_in(&m.cv_t.ty, &m.cv_t.level_params),
        typer(cx, &m.cv_t.ty),
    ]
}

/// `NpCtorE(K, t, j, slot, nF, type, typeR)`: constructor `j` of member `t`.
pub fn ctor_e(cx: &mut Cx, t: usize, j: usize) -> [Id; 4] {
    hdr(cx);
    ctor_e_of(cx, t, j)
}

fn ctor_e_of(cx: &mut Cx, t: usize, j: usize) -> [Id; 4] {
    let sh = shape(&cx.x.p, &cx.x.w.sort);
    let (cv, nf) = &sh.members[t].ctors[j];
    [
        cx.slot(cv.name),
        *nf,
        cx.e_in(&cv.ty, &cv.level_params),
        typer(cx, &cv.ty),
    ]
}

/// `NpRecE(K, r, slot, nIdx, tgt, nRules, type, cls, gty)`: recursor `r` of `shape.recs`, with
/// `recCls[r]` and `gtys[r]`.
pub fn rec_e(cx: &mut Cx, r: usize) -> [Id; 7] {
    hdr(cx);
    rec_e_of(cx, r)
}

fn rec_e_of(cx: &mut Cx, r: usize) -> [Id; 7] {
    let x = cx.x;
    let sh = shape(&x.p, &x.w.sort);
    let rec = &sh.recs[r];
    [
        cx.slot(rec.cv_r.name),
        x.p.recursors()[r].num_indices,
        rec.tgt,
        len(rec.rules.len()),
        cx.e_in(&rec.cv_r.ty, &rec.cv_r.level_params),
        x.w.read.rec_cls[r],
        cx.e(&x.w.gtys[r]),
    ]
}

/// `NpRuleE(K, r, j, ctor, nf, rhs, gen)`: rule `j` of `shape.recs[r]` with the generated
/// right-hand side `gens[r][j]`.
pub fn rule_e(cx: &mut Cx, r: usize, j: usize) -> [Id; 4] {
    hdr(cx);
    rule_e_of(cx, r, j)
}

fn rule_e_of(cx: &mut Cx, r: usize, j: usize) -> [Id; 4] {
    let x = cx.x;
    let sh = shape(&x.p, &x.w.sort);
    let row = &sh.recs[r].rules[j];
    let rs = cx.a2().to_vec();
    [
        cx.slot(row.ctor),
        row.nfields,
        cx.e_in(&row.rhs, &rs),
        cx.e(&x.w.gens[r][j]),
    ]
}

/// The fields of an `NpSlot` fact after `K, s`.
#[derive(Clone, Copy)]
pub struct Slot {
    pub motive: u64,
    pub ind: Id,
    pub lvls: Id,
    pub ds: Id,
    pub cls: u64,
    pub ctor: Id,
    pub n_ihs: u64,
}

/// `NpSlot(K, s, motive, ind, lvls, ds, cls, ctor, nIhs)`: `w.read.slots[s]`, a motive with its
/// class ordinal (`ctor = ind`, `nIhs = 0`) or a minor (`ind = ctor`, no `lvls`/`ds`).
pub fn slot(cx: &mut Cx, s: usize) -> Slot {
    hdr(cx);
    slot_of(cx, s)
}

fn slot_of(cx: &mut Cx, s: usize) -> Slot {
    let slots = &cx.x.w.read.slots;
    match &slots[s] {
        ClassSlot::Motive(k) => {
            let ind = cx.slot(k.ind);
            Slot {
                motive: 1,
                ind,
                lvls: cx.ls(&k.lvls),
                ds: cx.es(&k.ds),
                cls: len(slots[..s]
                    .iter()
                    .filter(|s| matches!(s, ClassSlot::Motive(_)))
                    .count()),
                ctor: ind,
                n_ihs: 0,
            }
        }
        ClassSlot::Minor(c, ctor, ihs) => {
            let ctor = cx.slot(*ctor);
            Slot {
                motive: 0,
                ind: ctor,
                lvls: cx.la(&[]),
                ds: cx.ea(&[]),
                cls: *c,
                ctor,
                n_ihs: len(ihs.len()),
            }
        }
    }
}

/// `NpIh(K, s, l, field, cls)`: IH `l` of minor slot `s`; returns `(field, cls)`.
pub fn ih(cx: &mut Cx, s: usize, l: usize) -> (u64, u64) {
    hdr(cx);
    let ClassSlot::Minor(_, _, ihs) = &cx.x.w.read.slots[s] else {
        panic!("slot {s} is no minor");
    };
    ihs[l]
}

/// The fields of an `NpCls` fact after `K, c`.
#[derive(Clone, Copy)]
pub struct Cls {
    pub ind: Id,
    pub lvls: Id,
    pub ds: Id,
    pub n_pc: u64,
    pub n_idx: u64,
    pub member: u64,
    pub n_ctors: u64,
    pub former_ty: Id,
}

impl Cls {
    /// The row fields `ind`, `lvls`, `ds`, `n_pc`, `n_idx`, `n_ctors`, `former_ty` (and `member`
    /// when `member`), with `prefix`.
    pub fn fields(&self, prefix: &str, member: bool) -> Vec<(String, u64)> {
        let mut f = vec![
            ("ind", self.ind),
            ("lvls", self.lvls),
            ("ds", self.ds),
            ("n_pc", self.n_pc),
            ("n_idx", self.n_idx),
            ("n_ctors", self.n_ctors),
            ("former_ty", self.former_ty),
        ];
        if member {
            f.push(("member", self.member));
        }
        f.into_iter()
            .map(|(k, v)| (format!("{prefix}{k}"), v))
            .collect()
    }
}

/// `NpCls(K, c, ind, lvls, ds, nPc, nIdx, member, nCtors, formerTy)`: `w.classes[c]` with
/// `formerTy = w.gen.formerTys[c]` and `member` the member's index plus one (0 outside).
pub fn cls(cx: &mut Cx, c: usize) -> Cls {
    hdr(cx);
    cls_of(cx, c)
}

fn cls_of(cx: &mut Cx, c: usize) -> Cls {
    let x = cx.x;
    let m = &x.w.classes[c];
    Cls {
        ind: cx.slot(m.ind),
        lvls: cx.ls(&m.lvls),
        ds: cx.es(&m.ds),
        n_pc: m.n_pc,
        n_idx: m.n_idx,
        member: m.member.map_or(0, |t| t + 1),
        n_ctors: len(m.ctors.len()),
        former_ty: cx.e(&x.w.gen.former_tys[c]),
    }
}

/// `NpClsCtor(K, c, j, slot, nF)`: `w.classes[c].ctors[j]`; returns `(slot, nF)`.
pub fn cls_ctor(cx: &mut Cx, c: usize, j: usize) -> (Id, u64) {
    hdr(cx);
    cls_ctor_of(cx, c, j)
}

fn cls_ctor_of(cx: &mut Cx, c: usize, j: usize) -> (Id, u64) {
    let (cv, nf) = &cx.x.w.classes[c].ctors[j];
    (cx.slot(cv.name), *nf)
}

/// `NpGenCtor(K, c, j, slot, nF, tyD, tyN, s)`: `w.gen.ctors[c][j]` with its minor slot `s`.
pub fn gen_ctor(cx: &mut Cx, c: usize, j: usize) -> [Id; 5] {
    hdr(cx);
    gen_ctor_of(cx, c, j)
}

fn gen_ctor_of(cx: &mut Cx, c: usize, j: usize) -> [Id; 5] {
    let w = &cx.x.w;
    let g = &w.gen.ctors[c][j];
    let s = w
        .read
        .slots
        .iter()
        .position(|x| matches!(x, ClassSlot::Minor(c2, k2, _) if *c2 == len(c) && *k2 == g.cv.name))
        .expect("the minor slot of a generated constructor");
    [
        cx.slot(g.cv.name),
        g.n_f,
        cx.e(&g.ty_d),
        cx.e(&g.ty_n),
        len(s),
    ]
}

/// `NpKind(K, c, j, i, code, t, tele)`: `kinds[i]` of `w.gen.ctors[c][j]` (`code` 0 ordinary or
/// past the kinds, 1 recursive; `t = tele = 0` for an ordinary field).
pub fn kind(cx: &mut Cx, c: usize, j: usize, i: usize) -> (u64, u64, u64) {
    hdr(cx);
    kind_of(cx, c, j, i)
}

fn kind_of(cx: &Cx, c: usize, j: usize, i: usize) -> (u64, u64, u64) {
    match cx.x.w.gen.ctors[c][j].kinds.get(i) {
        None | Some(ClassField::Ordinary) => (0, 0, 0),
        Some(ClassField::Recursive(t, tele)) => (1, *t, *tele),
    }
}

/// `NpTbl(K, tb, member, ctor, nFields)`: table `tb` of `w.tables`, its member's index.
pub fn tbl(cx: &mut Cx, tb: usize) -> [Id; 3] {
    hdr(cx);
    tbl_of(cx, tb)
}

fn tbl_of(cx: &mut Cx, tb: usize) -> [Id; 3] {
    let x = cx.x;
    let t = &x.w.tables[tb];
    let member =
        x.p.original
            .members
            .iter()
            .position(|m| m.former.index == t.struct_name)
            .expect("a table of a block member");
    [len(member), cx.slot(t.ctor), t.num_fields]
}

/// `NpTblBody(K, tb, i, body)`: body `i` of table `tb`.
pub fn tbl_body(cx: &mut Cx, tb: usize, i: usize) -> Id {
    hdr(cx);
    let body = &cx.x.w.tables[tb].bodies[i];
    cx.e(body)
}

/// The block's former constants `const(c, [])` (`names`, the block id of `K`), as con-leche terms.
pub fn names(cx: &Cx) -> Vec<Expr> {
    cx.x.p
        .original
        .members
        .iter()
        .map(|m| Expr::Const(m.former.index, vec![]))
        .collect()
}
