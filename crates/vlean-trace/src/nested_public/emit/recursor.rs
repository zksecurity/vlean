//! The `recursor` rows (`docs/nested-public/recursor.json`, `docs/nested-public/contract.md`
//! §1.15): the stream recursors against the generated family, C13 and C37–C45 of the relaxed
//! certificate (`NestedPublicRelaxedCertificate.lean:207, 261–302`), one row per conjunct group and
//! per case of the con-leche functions they read (`Option.getD`, `recKExpected`, `generatedFire`,
//! `streamNestedOk`), with the derivations of the certificate's `streamTyped`, `generatedTypes`,
//! `generatedRules`, `streamTypes` and `streamRules`.

use vlean_conleche::env::RecRuleFire;
use vlean_conleche::expr::{self, Expr};
use vlean_conleche::generator as gen;
use vlean_conleche::layout::shape;
use vlean_conleche::len;
use vlean_conleche::level::Level;

use super::cx::Cx;
use super::fields::{self, Row};
use super::shift::Op;
use super::sink::Id;
use super::{compare, generator, header, infer, main, occur, shift, tables, tele};

/// Whether this module emits the family's rows (rather than stating its facts).
pub const EMITS: bool = true;

/// The family's roots among the certificate's judgments: C13 and C37–C45 for every stream
/// recursor (`NpRecsDone`).
pub fn roots(cx: &mut Cx) {
    done(cx);
}

/// The bundle codes `ctorRec` and `rules` (`docs/nested-public/contract.md` §0) and the view level
/// of `ctorView`.
const CTOR_REC: u64 = 3;
const STREAM: u64 = 4;
const CTOR_VIEW: u64 = 2;

/// The row fields of `NpRecE(K, r, …)` (unprefixed) with `r`.
fn rec_fields(cx: &mut Cx, r: usize) -> (Row, [Id; 7]) {
    let e = header::rec_e(cx, r);
    let [slot, n_idx, tgt, n_rules, ty, cls, gty] = e;
    let row = Row::new()
        .n("r", len(r))
        .n("slot", slot)
        .n("n_idx", n_idx)
        .n("tgt", tgt)
        .n("n_rules", n_rules)
        .n("ty", ty)
        .n("cls", cls)
        .n("gty", gty);
    (row, e)
}

/// The row fields of `NpRuleE(K, r, j, …)` (unprefixed).
fn rule_fields(cx: &mut Cx, r: usize, j: usize, suffix: &str) -> (Row, [Id; 4]) {
    let e = header::rule_e(cx, r, j);
    let [ctor, nf, rhs, gen] = e;
    let row = Row::new()
        .n(&format!("ctor{suffix}"), ctor)
        .n(&format!("nf{suffix}"), nf)
        .n(&format!("rhs{suffix}"), rhs)
        .n(&format!("gen{suffix}"), gen);
    (row, e)
}

/// `e.looseBVarsBounded 0 ∧ e.hasFvar = false ∧ e.allLevelParamsDefined recursorFormals`.
fn closed(cx: &mut Cx, e: &Expr) {
    let hi = cx.x.p.original.num_universes + cx.large();
    occur::lbb(cx, e, 0);
    occur::no_fv(cx, e);
    occur::lp_in(cx, e, 0, hi);
}

/// `NpShape(K, r, j)`: C41 `ruleShapes` over the rules below `j`.
fn shape_upto(cx: &mut Cx, r: usize, j: usize) {
    if j == 0 {
        Row::new().n("r", len(r)).keyed(cx, "np-recursor-shape-nil");
        return;
    }
    shape_upto(cx, r, j - 1);
    let (row, e) = rec_fields(cx, r);
    let (rule, [ctor, nf, ..]) = rule_fields(cx, r, j - 1, "");
    let c = e[5] as usize;
    assert_eq!(header::cls_ctor(cx, c, j - 1), (ctor, nf), "ruleShapes");
    row.n("j", len(j - 1))
        .all(rule.into_fields())
        .keyed(cx, "np-recursor-shape-step");
}

/// `NpKeys(K, r, j, j2)`: C13, rule `j`'s constructor differs from the rules below `j2`.
fn keys(cx: &mut Cx, r: usize, j: usize, j2: usize) {
    let base = Row::new().n("r", len(r)).n("j", len(j));
    if j2 == 0 {
        base.keyed(cx, "np-recursor-keys-nil");
        return;
    }
    keys(cx, r, j, j2 - 1);
    let (rule, [ctor, ..]) = rule_fields(cx, r, j, "");
    let (rule2, [ctor2, ..]) = rule_fields(cx, r, j2 - 1, "2");
    assert_ne!(ctor, ctor2, "ruleKeys");
    base.n("j2", len(j2 - 1))
        .all(rule.into_fields())
        .all(rule2.into_fields())
        .keyed(cx, "np-recursor-keys-step");
}

/// The class fields `c_*` of `NpCls(K, c, …)`.
fn cls_fields(cx: &mut Cx, c: usize) -> (Vec<(String, u64)>, header::Cls) {
    let m = header::cls(cx, c);
    (m.fields("c_", true), m)
}

/// `NpNestedOk(K, r)`: C42 `streamNestedOk rc.cvR.type rc.mI rc.rP (generatedFire M rc.rP)`.
fn nested_ok(cx: &mut Cx, r: usize) {
    let x = cx.x;
    let sh = shape(&x.p, &x.w.sort);
    let rc = &sh.recs[r];
    let (row, e) = rec_fields(cx, r);
    let c = e[5] as usize;
    let (cf, _) = cls_fields(cx, c);
    let m = &x.w.classes[c];
    let fire = gen::generated_fire(m, rc.r_p);
    assert!(gen::stream_nested_ok(&rc.cv_r.ty, rc.m_i, rc.r_p, &fire));
    let row = row.all(cf);
    match fire {
        // `| some _ => .plain`, `| .plain => true`
        RecRuleFire::Plain => row.keyed(cx, "np-recursor-nested-plain"),
        // `| none => auxRuleFire M rP`, `| .nested lvls pins => …`
        RecRuleFire::Nested(..) => {
            let pins = shift::map(cx, Op::AbsPre { n: rc.r_p, c: 0 }, &m.ds);
            let (pre, body) = tele::strip(cx, false, &rc.cv_r.ty, rc.m_i).expect("stripPis");
            let Expr::ForallE(dom, _) = &body else {
                panic!("the major binder");
            };
            let (head, args) = main::spine(cx, dom);
            let n = rc.m_i - rc.r_p;
            let lifted = shift::map(cx, Op::Lift { n, c: 0 }, &pins);
            let bv = tele::bvar_seq(cx, n, n);
            let (li, bi) = (ids(cx, &lifted), ids(cx, &bv));
            assert_eq!(main::concat(cx, &li, &bi), args, "the major's arguments");
            let (ea, la) = (cx.ea(&[]), cx.la(&[]));
            let (pinsi, liftedi, bvi, prei, bodyi, domi) = (
                cx.es(&pins),
                cx.ea(&li),
                cx.ea(&bi),
                cx.es(&pre),
                cx.e(&body),
                cx.e(dom),
            );
            let hdr = fields::hdr(cx, "h_");
            row.n("ea", ea)
                .n("la", la)
                .n("pins", pinsi)
                .n("lifted", liftedi)
                .n("bv", bvi)
                .n("pre", prei)
                .n("body", bodyi)
                .n("dom", domi)
                .n("head", head)
                .n("args", args)
                .all(hdr)
                .keyed(cx, "np-recursor-nested-aux");
        }
        RecRuleFire::Levels(_) => unreachable!("generatedFire is plain or nested"),
    }
}

fn ids(cx: &mut Cx, xs: &[Expr]) -> Vec<Id> {
    xs.iter().map(|x| cx.e(x)).collect()
}

/// `NpRecTyDom(K, r, j)`: `RecTypeAt.opened`'s domains below `j`.
fn rectydom(cx: &mut Cx, r: usize, j: usize, t: &vlean_conleche::cert::RecTypeAt) {
    if j == 0 {
        Row::new()
            .n("r", len(r))
            .keyed(cx, "np-recursor-rectydom-nil");
        return;
    }
    rectydom(cx, r, j - 1, t);
    let x = cx.x;
    let sh = shape(&x.p, &x.w.sort);
    let rc = &sh.recs[r];
    let n = rc.m_i + 1;
    let (row, _) = rec_fields(cx, r);
    let (sfvs, srest) = tele::open(cx, &rc.cv_r.ty, n, 0).expect("opened");
    let (gfvs, grest) = tele::open(cx, &x.w.gtys[r], n, 0).expect("opened");
    let (si, gi) = (ids(cx, &sfvs), ids(cx, &gfvs));
    let xi = main::get(cx, &si, j - 1);
    let yi = main::get(cx, &gi, j - 1);
    let (xt, yt) = (
        expr::fvar_type_d(&sfvs[j - 1]),
        expr::fvar_type_d(&gfvs[j - 1]),
    );
    let st_h = compare::stream(cx, STREAM, len(j - 1), &xt, &yt, &t.domains[j - 1]);
    let (sfvsi, srest, gfvsi, grest) = (cx.ea(&si), cx.e(&srest), cx.ea(&gi), cx.e(&grest));
    let hdr = fields::hdr(cx, "h_");
    row.n("j", len(j - 1))
        .n("sfvs", sfvsi)
        .n("srest", srest)
        .n("gfvs", gfvsi)
        .n("grest", grest)
        .n("x", xi)
        .n("y", yi)
        .n("st_h", st_h)
        .all(hdr)
        .keyed(cx, "np-recursor-rectydom-step");
}

/// `NpRecTy(K, r)`: `RecTypeAt source streamBundle lps (rc.mI + 1) rc.cvR.type t`
/// (`NestedPublicRelaxedCertificate.lean:145–157`).
fn recty(cx: &mut Cx, r: usize, t: &vlean_conleche::cert::RecTypeAt) {
    let x = cx.x;
    let sh = shape(&x.p, &x.w.sort);
    let rc = &sh.recs[r];
    let (s, g) = (&rc.cv_r.ty, &x.w.gtys[r]);
    let (row, _) = rec_fields(cx, r);
    closed(cx, s);
    occur::no_fv(cx, g);
    let u = expr::sort(t.u.clone());
    let inf_h = infer::infer(cx, STREAM, 0, s, &u, &t.typed);
    let n = rc.m_i + 1;
    let (sfvs, srest) = tele::open(cx, s, n, 0).expect("opened");
    let (gfvs, grest) = tele::open(cx, g, n, 0).expect("opened");
    assert_eq!(len(t.domains.len()), n);
    rectydom(cx, r, n as usize, t);
    let st_h = compare::stream(cx, STREAM, n, &srest, &grest, &t.rest);
    let (ui, sfvsi, sresti, gfvsi, gresti) = (
        cx.e(&u),
        cx.es(&sfvs),
        cx.e(&srest),
        cx.es(&gfvs),
        cx.e(&grest),
    );
    let hdr = fields::hdr(cx, "h_");
    row.n("inf_h", inf_h)
        .n("inf_ty", ui)
        .n("sfvs", sfvsi)
        .n("srest", sresti)
        .n("gfvs", gfvsi)
        .n("grest", gresti)
        .n("st_h", st_h)
        .all(hdr)
        .keyed(cx, "np-recursor-recty");
}

/// `NpRecOk(K, r)`: C37, C38, C40–C42 and C44 for the stream recursor `r`, one rule per case of
/// `getD`/`recKExpected` and per disjunct of C44.
fn rec_ok(cx: &mut Cx, r: usize) {
    let x = cx.x;
    let sh = shape(&x.p, &x.w.sort);
    let rc = &sh.recs[r];
    let (row, e) = rec_fields(cx, r);
    let c = e[5] as usize;
    let (cf, m) = cls_fields(cx, c);
    let gty = &x.w.gtys[r];
    // C37
    let (u, inf) = &x.t.stream_typed[r];
    let inf_ty = expr::sort(u.clone());
    let inf_h = infer::infer(cx, CTOR_REC, 0, &rc.cv_r.ty, &inf_ty, inf);
    // C38
    assert_eq!(&generator::gen_rec_ty(cx, len(c)), gty, "classGenRecTy");
    closed(cx, gty);
    let (gu, ginf, cmp) = &x.t.generated_types[r];
    let g_ty = expr::sort(gu.clone());
    let g_h = infer::infer(cx, CTOR_REC, 0, gty, &g_ty, ginf);
    compare::compare_at(cx, CTOR_REC, 0, &rc.cv_r.ty, gty, cmp);
    // C41, C42
    shape_upto(cx, r, rc.rules.len());
    nested_ok(cx, r);
    // C44
    let st = &x.t.stream_types[r];
    let disjunct = match st {
        None => "eq",
        Some(t) => {
            recty(cx, r, t);
            "at"
        }
    };
    // C38a, C40
    let cls = &x.w.classes[c];
    assert!(!gen::rec_k_expected(&sh, cls));
    let mut row = row.all(cf);
    let case = match cls.member {
        None => "outside",
        Some(_) if m.n_ctors != 1 => "many",
        Some(_) if sh.k() != 1 => "k",
        Some(_) if !sh.is_prop => "prop",
        Some(_) => {
            let (slot, nf) = header::cls_ctor(cx, c, 0);
            row = row.n("k0_slot", slot).n("k0_nf", nf);
            "fields"
        }
    };
    let (inf_tyi, g_tyi) = (cx.e(&inf_ty), cx.e(&g_ty));
    let hdr = fields::hdr(cx, "h_");
    row.n("inf_h", inf_h)
        .n("inf_ty", inf_tyi)
        .n("g_h", g_h)
        .n("g_ty", g_tyi)
        .all(hdr)
        .keyed(cx, &format!("np-recursor-rec-{case}-{disjunct}"));
}

/// `NpResAll(K, r, j, rbs, i)`: `∀ b ∈ rbs.drop i, ResolvesAt before.1 ctorView b`.
fn res_all(
    cx: &mut Cx,
    r: usize,
    j: usize,
    rbs: &[Expr],
    i: usize,
    ts: &[vlean_conleche::judgment::readings::ResolvesAt],
) {
    let rbi = ids(cx, rbs);
    let rbsi = cx.ea(&rbi);
    let base = Row::new().n("r", len(r)).n("j", len(j)).n("rbs", rbsi);
    if i == rbs.len() {
        base.n("len", len(i)).keyed(cx, "np-recursor-resall-nil");
        return;
    }
    res_all(cx, r, j, rbs, i + 1, ts);
    let b = main::get(cx, &rbi, i);
    tables::res(cx, CTOR_VIEW, &rbs[i], &ts[i]);
    base.n("i", len(i))
        .n("b", b)
        .keyed(cx, "np-recursor-resall-step");
}

/// `NpRuleAgree(K, r, j)`: `RuleAgreeAt source streamBundle lps rule.rhs g`
/// (`NestedPublicRelaxedCertificate.lean:159–164`).
fn agree(cx: &mut Cx, r: usize, j: usize, t: &vlean_conleche::cert::RuleAgreeAt) {
    let x = cx.x;
    let sh = shape(&x.p, &x.w.sort);
    let (s, g) = (&sh.recs[r].rules[j].rhs, &x.w.gens[r][j]);
    let (rule, _) = rule_fields(cx, r, j, "");
    closed(cx, s);
    occur::no_fv(cx, g);
    let h1 = infer::infer(cx, STREAM, 0, s, &t.ts, &t.s_typed);
    let h2 = infer::infer(cx, STREAM, 0, g, &t.tg, &t.g_typed);
    let h3 = compare::stream(cx, STREAM, 0, &t.ts, &t.tg, &t.types);
    let h4 = compare::stream(cx, STREAM, 0, s, g, &t.terms);
    let (ts, tg) = (cx.e(&t.ts), cx.e(&t.tg));
    let hdr = fields::hdr(cx, "h_");
    Row::new()
        .n("r", len(r))
        .n("j", len(j))
        .all(rule.into_fields())
        .n("ts", ts)
        .n("tg", tg)
        .n("h1", h1)
        .n("h2", h2)
        .n("h3", h3)
        .n("h4", h4)
        .all(hdr)
        .keyed(cx, "np-recursor-agree");
}

/// `NpRuleOk(K, r, j)`: C39, C43, C45 and C13 for rule `j` of the stream recursor `r`.
fn rule_ok(cx: &mut Cx, r: usize, j: usize) {
    let x = cx.x;
    let sh = shape(&x.p, &x.w.sort);
    let rc = &sh.recs[r];
    let np = x.p.original.num_params;
    let (rule, [_, nf, ..]) = rule_fields(cx, r, j, "");
    let (row, e) = rec_fields(cx, r);
    let c = e[5] as usize;
    let a = fields::hdra(cx, "a_");
    // `(w.gen.ctors.getD c [])[j]? = some x`
    let [x_slot, x_nf, x_ty_d, x_ty_n, x_s] = header::gen_ctor(cx, c, j);
    // C39b–e
    let g = &x.w.gens[r][j];
    let rlvls: Vec<Level> = cx.a2().iter().map(|&n| Level::Param(n)).collect();
    assert_eq!(
        &generator::gen_rule(cx, len(c), len(j), &rlvls),
        g,
        "classGenRule"
    );
    closed(cx, g);
    // C39f
    let n_slots = len(x.w.read.slots.len());
    let (rbs, gbody) = tele::strip(cx, true, g, np + n_slots + x_nf).expect("stripLams");
    let (rbs_t, ty, inf) = &x.t.generated_rules[r][j];
    res_all(cx, r, j, &rbs, 0, rbs_t);
    // C39g
    let inf_h = infer::infer(cx, STREAM, 0, g, ty, inf);
    // C43
    let rl = &rc.rules[j];
    let (rds, rbody) = tele::strip(cx, true, &rl.rhs, rc.r_p + nf).expect("ruleBinders");
    // C45
    let disjunct = match &x.t.stream_rules[r][j] {
        None => "eq",
        Some(t) => {
            agree(cx, r, j, t);
            "at"
        }
    };
    // C13
    keys(cx, r, j, j);
    let (rbsi, gbodyi, rdsi, rbodyi, tyi) = (
        cx.es(&rbs),
        cx.e(&gbody),
        cx.es(&rds),
        cx.e(&rbody),
        cx.e(ty),
    );
    let hdr = fields::hdr(cx, "h_");
    Row::new()
        .n("j", len(j))
        .all(rule.into_fields())
        .all(row.into_fields())
        .all(a)
        .n("x_slot", x_slot)
        .n("x_nf", x_nf)
        .n("x_ty_d", x_ty_d)
        .n("x_ty_n", x_ty_n)
        .n("x_s", x_s)
        .n("rbs", rbsi)
        .n("gbody", gbodyi)
        .n("rds", rdsi)
        .n("rbody", rbodyi)
        .n("inf_h", inf_h)
        .n("inf_ty", tyi)
        .all(hdr)
        .keyed(cx, &format!("np-recursor-rule-{disjunct}"));
}

/// `NpRecsDone(K)`: the loop over the stream recursors and their rules, closed at `nRecs`.
pub fn done(cx: &mut Cx) {
    if !cx.first("NpRecsDone", &[]) {
        return;
    }
    Row::new().keyed(cx, "np-recursor-recsstep-nil");
    let n_recs = cx.x.p.recursors().len();
    for r in 0..n_recs {
        let n_rules = shape(&cx.x.p, &cx.x.w.sort).recs[r].rules.len();
        for j in 0..n_rules {
            rule_ok(cx, r, j);
            Row::new()
                .n("r", len(r))
                .n("j", len(j))
                .keyed(cx, "np-recursor-recsstep-rule");
        }
        rec_ok(cx, r);
        let (row, _) = rec_fields(cx, r);
        row.n("j", len(n_rules))
            .keyed(cx, "np-recursor-recsstep-next");
    }
    let hdr = fields::hdr(cx, "h_");
    Row::new().all(hdr).keyed(cx, "np-recursor-done");
}
