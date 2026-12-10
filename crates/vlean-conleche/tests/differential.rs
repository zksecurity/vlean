//! The mirror against the real con-leche: `tests/fixtures/corpus.sexp` is the output of
//! `tests/lean/Corpus.lean`, which runs the con-leche functions on a deterministic corpus. Every
//! case is replayed here on the mirror and must give the same result. The inputs are read from
//! the fixture, never restated.

use std::collections::{BTreeMap, BTreeSet, HashMap};

use vlean_conleche::classes::*;
use vlean_conleche::env::*;
use vlean_conleche::expr::{self, Expr, Literal, NatLit};
use vlean_conleche::generator::{self, ClassCtor, ClassField, ClassGen};
use vlean_conleche::install;
use vlean_conleche::iota::{self, IotaParts};
use vlean_conleche::level::{self, Level, PropWhen};
use vlean_conleche::positivity::{self as pos, NestCtorNf, NestCtx, NestHole, NestKey};
use vlean_conleche::{CheckError, Name, Nat, ANONYMOUS};

/// An s-expression: an atom, a `( … )` form or a `[ … ]` list.
#[derive(Clone, PartialEq, Eq, Debug)]
enum S {
    A(String),
    F(Vec<S>),
    L(Vec<S>),
}

fn parse(text: &str) -> S {
    fn go(toks: &[&str], i: &mut usize) -> S {
        let t = toks[*i];
        *i += 1;
        match t {
            "(" | "[" => {
                let close = if t == "(" { ")" } else { "]" };
                let mut out = Vec::new();
                while toks[*i] != close {
                    out.push(go(toks, i));
                }
                *i += 1;
                if t == "(" {
                    S::F(out)
                } else {
                    S::L(out)
                }
            }
            _ => S::A(t.to_string()),
        }
    }
    let spaced = text
        .replace('(', " ( ")
        .replace(')', " ) ")
        .replace('[', " [ ")
        .replace(']', " ] ");
    let toks: Vec<&str> = spaced.split_whitespace().collect();
    let mut i = 0;
    let s = go(&toks, &mut i);
    assert_eq!(i, toks.len(), "trailing input in {text}");
    s
}

fn a(s: &str) -> S {
    S::A(s.to_string())
}

fn f(tag: &str, xs: Vec<S>) -> S {
    let mut v = vec![a(tag)];
    v.extend(xs);
    S::F(v)
}

/// Decoding, with `(ref id)` resolved against the fixture's definitions.
struct D<'a> {
    defs: &'a HashMap<String, S>,
}

impl D<'_> {
    fn r<'b>(&'b self, s: &'b S) -> &'b S {
        match s {
            S::F(v) if v.len() == 2 && v[0] == a("ref") => {
                let S::A(id) = &v[1] else { panic!("ref {s:?}") };
                self.defs.get(id).unwrap_or_else(|| panic!("no def {id}"))
            }
            _ => s,
        }
    }

    fn form<'b>(&'b self, s: &'b S, tag: &str) -> &'b [S] {
        match self.r(s) {
            S::F(v) if v[0] == a(tag) => &v[1..],
            other => panic!("expected ({tag} …), got {other:?}"),
        }
    }

    fn atom<'b>(&'b self, s: &'b S) -> &'b str {
        match self.r(s) {
            S::A(x) => x,
            other => panic!("expected an atom, got {other:?}"),
        }
    }

    fn nat(&self, s: &S) -> Nat {
        self.atom(s).parse().unwrap()
    }

    fn int(&self, s: &S) -> i64 {
        self.atom(s).parse().unwrap()
    }

    fn bool(&self, s: &S) -> bool {
        match self.atom(s) {
            "true" => true,
            "false" => false,
            x => panic!("bool {x}"),
        }
    }

    fn name(&self, s: &S) -> Name {
        match self.atom(s) {
            "anon" => ANONYMOUS,
            x => x.parse().unwrap(),
        }
    }

    fn list<T>(&self, s: &S, g: impl Fn(&Self, &S) -> T) -> Vec<T> {
        match self.r(s) {
            S::L(v) => v.iter().map(|x| g(self, x)).collect(),
            other => panic!("expected a list, got {other:?}"),
        }
    }

    fn names(&self, s: &S) -> Vec<Name> {
        self.list(s, |d, x| d.name(x))
    }

    fn nats(&self, s: &S) -> Vec<Nat> {
        self.list(s, |d, x| d.nat(x))
    }

    fn level(&self, s: &S) -> Level {
        match self.r(s) {
            S::A(x) if x == "z" => Level::Zero,
            S::F(v) => match (&v[0], &v[1..]) {
                (S::A(t), [x]) if t == "s" => level::succ(self.level(x)),
                (S::A(t), [x]) if t == "p" => Level::Param(self.name(x)),
                (S::A(t), [x, y]) if t == "max" => level::max(self.level(x), self.level(y)),
                (S::A(t), [x, y]) if t == "imax" => level::imax(self.level(x), self.level(y)),
                _ => panic!("level {s:?}"),
            },
            _ => panic!("level {s:?}"),
        }
    }

    fn levels(&self, s: &S) -> Vec<Level> {
        self.list(s, |d, x| d.level(x))
    }

    fn expr(&self, s: &S) -> Expr {
        let S::F(v) = self.r(s) else {
            panic!("expr {s:?}")
        };
        let S::A(tag) = &v[0] else {
            panic!("expr {s:?}")
        };
        let x = &v[1..];
        match tag.as_str() {
            "bv" => expr::bvar(self.nat(&x[0])),
            "fv" => expr::fvar(self.nat(&x[0]), self.expr(&x[1])),
            "sort" => expr::sort(self.level(&x[0])),
            "c" => expr::cnst(self.name(&x[0]), self.levels(&x[1])),
            "app" => expr::app(self.expr(&x[0]), self.expr(&x[1])),
            "lam" => expr::lam(self.expr(&x[0]), self.expr(&x[1])),
            "pi" => expr::pi(self.expr(&x[0]), self.expr(&x[1])),
            "let" => expr::let_e(self.expr(&x[0]), self.expr(&x[1]), self.expr(&x[2])),
            "nat" => Expr::Lit(Literal::NatVal(NatLit::from_u128(
                self.atom(&x[0]).parse().unwrap(),
            ))),
            "str" => Expr::Lit(Literal::StrVal(self.atom(&x[0]).to_string())),
            "proj" => expr::proj(self.name(&x[0]), self.nat(&x[1]), self.expr(&x[2])),
            _ => panic!("expr {s:?}"),
        }
    }

    fn exprs(&self, s: &S) -> Vec<Expr> {
        self.list(s, |d, x| d.expr(x))
    }

    fn pair<A, B>(&self, s: &S, g: impl Fn(&Self, &S) -> A, h: impl Fn(&Self, &S) -> B) -> (A, B) {
        let x = self.form(s, "t");
        (g(self, &x[0]), h(self, &x[1]))
    }

    fn cv(&self, s: &S) -> ConstantVal {
        let x = self.form(s, "cv");
        ConstantVal {
            name: self.name(&x[0]),
            level_params: self.names(&x[1]),
            ty: self.expr(&x[2]),
        }
    }

    fn caps(&self, s: &S) -> IndCaps {
        let x = self.form(s, "caps");
        IndCaps {
            eta: self.bool(&x[0]),
            all: self.names(&x[1]),
            nparams: self.nat(&x[2]),
            n_idx: self.nat(&x[3]),
            ctors: self.names(&x[4]),
            never_zero: self.bool(&x[5]),
        }
    }

    fn fire(&self, s: &S) -> RecRuleFire {
        match self.r(s) {
            S::A(x) if x == "plain" => RecRuleFire::Plain,
            _ => match self.r(s) {
                S::F(v) if v[0] == a("nested") => {
                    RecRuleFire::Nested(self.levels(&v[1]), self.exprs(&v[2]))
                }
                S::F(v) if v[0] == a("levels") => RecRuleFire::Levels(self.levels(&v[1])),
                _ => panic!("fire {s:?}"),
            },
        }
    }

    fn rule(&self, s: &S) -> RecRule {
        let x = self.form(s, "rule");
        RecRule {
            ctor: self.name(&x[0]),
            nfields: self.nat(&x[1]),
            fire: self.fire(&x[2]),
            rhs: self.expr(&x[3]),
        }
    }

    fn hint(&self, s: &S) -> ReducibilityHint {
        match self.r(s) {
            S::A(x) if x == "opaque" => ReducibilityHint::Opaque,
            S::A(x) if x == "abbrev" => ReducibilityHint::Abbrev,
            _ => ReducibilityHint::Regular(self.nat(&self.form(s, "regular")[0])),
        }
    }

    fn ci(&self, s: &S) -> ConstantInfo {
        let S::F(v) = self.r(s) else {
            panic!("ci {s:?}")
        };
        let x = &v[1..];
        match self.atom(&v[0]) {
            "axiom" => ConstantInfo::AxiomInfo(self.cv(&x[0])),
            "defn" => ConstantInfo::DefnInfo(self.cv(&x[0]), self.expr(&x[1]), self.hint(&x[2])),
            "thm" => ConstantInfo::ThmInfo(self.cv(&x[0])),
            "ind" => ConstantInfo::IndInfo(self.cv(&x[0]), self.caps(&x[1])),
            "ctor" => ConstantInfo::CtorInfo(
                self.cv(&x[0]),
                self.nat(&x[1]),
                self.nat(&x[2]),
                self.name(&x[3]),
            ),
            "rec" => ConstantInfo::RecInfo(
                self.cv(&x[0]),
                self.nat(&x[1]),
                self.nat(&x[2]),
                self.bool(&x[3]),
                self.list(&x[4], |d, y| d.rule(y)),
            ),
            t => panic!("ci {t}"),
        }
    }

    fn table(&self, s: &S) -> ProjTable {
        let x = self.form(s, "table");
        ProjTable {
            struct_name: self.name(&x[0]),
            level_params: self.names(&x[1]),
            num_params: self.nat(&x[2]),
            ctor: self.name(&x[3]),
            num_fields: self.nat(&x[4]),
            bodies: self.exprs(&x[5]),
        }
    }

    fn env(&self, s: &S) -> Env {
        let x = self.form(s, "env");
        Env {
            consts: self.list(&x[0], |d, y| d.ci(y)),
            tables: self.list(&x[1], |d, y| d.table(y)),
        }
    }

    fn ctors(&self, s: &S) -> Vec<(ConstantVal, Nat)> {
        self.list(s, |d, y| d.pair(y, |d, z| d.cv(z), |d, z| d.nat(z)))
    }

    fn member(&self, s: &S) -> MemberShape {
        let x = self.form(s, "member");
        MemberShape {
            cv_t: self.cv(&x[0]),
            declared: self.cv(&x[1]),
            n_idx: self.nat(&x[2]),
            ctors: self.ctors(&x[3]),
        }
    }

    fn recshape(&self, s: &S) -> RecShape {
        let x = self.form(s, "recshape");
        RecShape {
            cv_r: self.cv(&x[0]),
            r_p: self.nat(&x[1]),
            m_i: self.nat(&x[2]),
            tgt: self.nat(&x[3]),
            rules: self.list(&x[4], |d, y| d.rule(y)),
            is_k: self.bool(&x[5]),
        }
    }

    fn block(&self, s: &S) -> BlockShape {
        let x = self.form(s, "block");
        BlockShape {
            members: self.list(&x[0], |d, y| d.member(y)),
            recs: self.list(&x[1], |d, y| d.recshape(y)),
            n_p: self.nat(&x[2]),
            elim: self.name(&x[3]),
            res_sort: self.level(&x[4]),
            large: self.bool(&x[5]),
            is_prop: self.bool(&x[6]),
        }
    }

    fn key(&self, s: &S) -> NestKey {
        let x = self.form(s, "key");
        NestKey {
            cname: self.name(&x[0]),
            lvls: self.levels(&x[1]),
            ds: self.exprs(&x[2]),
        }
    }

    fn hole(&self, s: &S) -> NestHole {
        let x = self.form(s, "hole");
        NestHole {
            key: self.key(&x[0]),
            base: self.nat(&x[1]),
            n_idx: self.nat(&x[2]),
        }
    }

    fn holes(&self, s: &S) -> Vec<NestHole> {
        self.list(s, |d, y| d.hole(y))
    }

    fn nf(&self, s: &S) -> NestCtorNf {
        let x = self.form(s, "ctornf");
        NestCtorNf {
            ctor: self.name(&x[0]),
            lvls: self.levels(&x[1]),
            ds: self.exprs(&x[2]),
            ty: self.expr(&x[3]),
        }
    }

    fn ckey(&self, s: &S) -> ClassKey {
        let x = self.form(s, "ckey");
        ClassKey {
            ind: self.name(&x[0]),
            lvls: self.levels(&x[1]),
            ds: self.exprs(&x[2]),
        }
    }

    fn slot(&self, s: &S) -> ClassSlot {
        let S::F(v) = self.r(s) else {
            panic!("slot {s:?}")
        };
        match self.atom(&v[0]) {
            "motive" => ClassSlot::Motive(self.ckey(&v[1])),
            "minor" => ClassSlot::Minor(
                self.nat(&v[1]),
                self.name(&v[2]),
                self.list(&v[3], |d, y| d.pair(y, |d, z| d.nat(z), |d, z| d.nat(z))),
            ),
            t => panic!("slot {t}"),
        }
    }

    fn cread(&self, s: &S) -> ClassRead {
        let x = self.form(s, "cread");
        ClassRead {
            slots: self.list(&x[0], |d, y| d.slot(y)),
            rec_cls: self.nats(&x[1]),
        }
    }

    fn major(&self, s: &S) -> TargetMajor {
        let x = self.form(s, "major");
        TargetMajor {
            ind: self.name(&x[0]),
            lvls: self.levels(&x[1]),
            ds: self.exprs(&x[2]),
            n_pc: self.nat(&x[3]),
            n_idx: self.nat(&x[4]),
            ctors: self.ctors(&x[5]),
            member: self.opt(&x[6], |d, y| d.nat(y)),
            nfs: self.list(&x[7], |d, y| d.nf(y)),
            pfvs: self.exprs(&x[8]),
        }
    }

    fn opt<T>(&self, s: &S, g: impl Fn(&Self, &S) -> T) -> Option<T> {
        match self.r(s) {
            S::A(x) if x == "none" => None,
            S::F(v) if v[0] == a("some") => Some(g(self, &v[1])),
            other => panic!("option {other:?}"),
        }
    }

    fn field(&self, s: &S) -> ClassField {
        match self.r(s) {
            S::A(x) if x == "ordinary" => ClassField::Ordinary,
            _ => {
                let x = self.form(s, "recursive");
                ClassField::Recursive(self.nat(&x[0]), self.nat(&x[1]))
            }
        }
    }

    fn cctor(&self, s: &S) -> ClassCtor {
        let x = self.form(s, "cctor");
        ClassCtor {
            cv: self.cv(&x[0]),
            n_f: self.nat(&x[1]),
            kinds: self.list(&x[2], |d, y| d.field(y)),
            ty_d: self.expr(&x[3]),
            ty_n: self.expr(&x[4]),
        }
    }

    fn gen(&self, s: &S) -> ClassGen {
        let x = self.form(s, "gen");
        ClassGen {
            n_p: self.nat(&x[0]),
            params: self.exprs(&x[1]),
            cls: self.list(&x[2], |d, y| d.major(y)),
            former_tys: self.exprs(&x[3]),
            slots: self.list(&x[4], |d, y| d.slot(y)),
            ctors: self.list(&x[5], |d, y| d.list(y, |d, z| d.cctor(z))),
            elim: self.level(&x[6]),
            pre: self.exprs(&x[7]),
        }
    }

    /// A context and the environment its lookup reads.
    fn ctx(&self, s: &S, env: &S) -> NestCtx {
        let x = self.form(s, "ctx");
        NestCtx {
            names: self.names(&x[0]),
            lps: self.names(&x[1]),
            n_p: self.nat(&x[2]),
            n_idxs: self.nats(&x[3]),
            params: self.exprs(&x[4]),
            sort: self.level(&x[5]),
            find: pos::env_find(&self.env(env)),
            formers: self.list(&x[6], |d, y| d.cv(y)),
        }
    }
}

// Encoding, the Lean program's serialization.

fn nm(n: Name) -> S {
    if n == ANONYMOUS {
        a("anon")
    } else {
        a(&n.to_string())
    }
}

fn na(n: Nat) -> S {
    a(&n.to_string())
}

fn bo(b: bool) -> S {
    a(if b { "true" } else { "false" })
}

fn ls<T>(xs: &[T], g: impl Fn(&T) -> S) -> S {
    S::L(xs.iter().map(g).collect())
}

fn op<T>(x: Option<T>, g: impl Fn(&T) -> S) -> S {
    match x {
        None => a("none"),
        Some(x) => f("some", vec![g(&x)]),
    }
}

fn t2(x: S, y: S) -> S {
    f("t", vec![x, y])
}

fn er<T>(x: Result<T, CheckError>, g: impl Fn(&T) -> S) -> S {
    match x {
        Ok(x) => f("ok", vec![g(&x)]),
        Err(CheckError::Invalid(_)) => f("err", vec![a("invalid")]),
        Err(CheckError::Internal(_)) => f("err", vec![a("internal")]),
        Err(CheckError::NotImplemented(_)) => f("err", vec![a("notimpl")]),
    }
}

fn lv(l: &Level) -> S {
    match l {
        Level::Zero => a("z"),
        Level::Succ(u) => f("s", vec![lv(u)]),
        Level::Max(x, y) => f("max", vec![lv(x), lv(y)]),
        Level::IMax(x, y) => f("imax", vec![lv(x), lv(y)]),
        Level::Param(n) => f("p", vec![nm(*n)]),
    }
}

fn lvs(us: &[Level]) -> S {
    ls(us, lv)
}

fn ex(e: &Expr) -> S {
    match e {
        Expr::BVar(i) => f("bv", vec![na(*i)]),
        Expr::FVar(i, t) => f("fv", vec![na(*i), ex(t)]),
        Expr::Sort(u) => f("sort", vec![lv(u)]),
        Expr::Const(n, us) => f("c", vec![nm(*n), lvs(us)]),
        Expr::App(x, y) => f("app", vec![ex(x), ex(y)]),
        Expr::Lam(x, y) => f("lam", vec![ex(x), ex(y)]),
        Expr::ForallE(x, y) => f("pi", vec![ex(x), ex(y)]),
        Expr::LetE(x, y, z) => f("let", vec![ex(x), ex(y), ex(z)]),
        Expr::Lit(Literal::NatVal(n)) => {
            let v = n
                .limbs()
                .iter()
                .rev()
                .fold(0u128, |acc, l| (acc << 32) | *l as u128);
            f("nat", vec![a(&v.to_string())])
        }
        Expr::Lit(Literal::StrVal(s)) => f("str", vec![a(s)]),
        Expr::Proj(s, i, x) => f("proj", vec![nm(*s), na(*i), ex(x)]),
    }
}

fn exs(es: &[Expr]) -> S {
    ls(es, ex)
}

fn cv(c: &ConstantVal) -> S {
    f(
        "cv",
        vec![nm(c.name), ls(&c.level_params, |n| nm(*n)), ex(&c.ty)],
    )
}

fn caps(c: &IndCaps) -> S {
    f(
        "caps",
        vec![
            bo(c.eta),
            ls(&c.all, |n| nm(*n)),
            na(c.nparams),
            na(c.n_idx),
            ls(&c.ctors, |n| nm(*n)),
            bo(c.never_zero),
        ],
    )
}

fn fire(x: &RecRuleFire) -> S {
    match x {
        RecRuleFire::Plain => a("plain"),
        RecRuleFire::Nested(l, p) => f("nested", vec![lvs(l), exs(p)]),
        RecRuleFire::Levels(l) => f("levels", vec![lvs(l)]),
    }
}

fn rule(r: &RecRule) -> S {
    f(
        "rule",
        vec![nm(r.ctor), na(r.nfields), fire(&r.fire), ex(&r.rhs)],
    )
}

fn hint(h: &ReducibilityHint) -> S {
    match h {
        ReducibilityHint::Opaque => a("opaque"),
        ReducibilityHint::Abbrev => a("abbrev"),
        ReducibilityHint::Regular(n) => f("regular", vec![na(*n)]),
    }
}

fn ci(c: &ConstantInfo) -> S {
    match c {
        ConstantInfo::AxiomInfo(v) => f("axiom", vec![cv(v)]),
        ConstantInfo::DefnInfo(v, e, h) => f("defn", vec![cv(v), ex(e), hint(h)]),
        ConstantInfo::ThmInfo(v) => f("thm", vec![cv(v)]),
        ConstantInfo::IndInfo(v, c) => f("ind", vec![cv(v), caps(c)]),
        ConstantInfo::CtorInfo(v, p, n, i) => f("ctor", vec![cv(v), na(*p), na(*n), nm(*i)]),
        ConstantInfo::RecInfo(v, m, r, k, rs) => {
            f("rec", vec![cv(v), na(*m), na(*r), bo(*k), ls(rs, rule)])
        }
    }
}

fn tbl(t: &ProjTable) -> S {
    f(
        "table",
        vec![
            nm(t.struct_name),
            ls(&t.level_params, |n| nm(*n)),
            na(t.num_params),
            nm(t.ctor),
            na(t.num_fields),
            exs(&t.bodies),
        ],
    )
}

fn env_s(e: &Env) -> S {
    f("env", vec![ls(&e.consts, ci), ls(&e.tables, tbl)])
}

fn ctors_s(cs: &[(ConstantVal, Nat)]) -> S {
    ls(cs, |(c, n)| t2(cv(c), na(*n)))
}

fn key(k: &NestKey) -> S {
    f("key", vec![nm(k.cname), lvs(&k.lvls), exs(&k.ds)])
}

fn hole(h: &NestHole) -> S {
    f("hole", vec![key(&h.key), na(h.base), na(h.n_idx)])
}

fn nf(n: &NestCtorNf) -> S {
    f(
        "ctornf",
        vec![nm(n.ctor), lvs(&n.lvls), exs(&n.ds), ex(&n.ty)],
    )
}

fn ckey(k: &ClassKey) -> S {
    f("ckey", vec![nm(k.ind), lvs(&k.lvls), exs(&k.ds)])
}

fn ihs_s(ihs: &[(Nat, Nat)]) -> S {
    ls(ihs, |(x, y)| t2(na(*x), na(*y)))
}

fn slot(s: &ClassSlot) -> S {
    match s {
        ClassSlot::Motive(k) => f("motive", vec![ckey(k)]),
        ClassSlot::Minor(c, n, ihs) => f("minor", vec![na(*c), nm(*n), ihs_s(ihs)]),
    }
}

fn cread(r: &ClassRead) -> S {
    f(
        "cread",
        vec![ls(&r.slots, slot), ls(&r.rec_cls, |n| na(*n))],
    )
}

fn field(k: &ClassField) -> S {
    match k {
        ClassField::Ordinary => a("ordinary"),
        ClassField::Recursive(c, t) => f("recursive", vec![na(*c), na(*t)]),
    }
}

fn parts(p: &IotaParts) -> S {
    f(
        "parts",
        vec![exs(&p.field_doms), exs(&p.idx), lvs(&p.us), exs(&p.params)],
    )
}

fn pw(p: &PropWhen) -> S {
    match p {
        PropWhen::Never => a("never"),
        PropWhen::IfAllZero(ps) => f("ifallzero", vec![ls(ps, |n| nm(*n))]),
    }
}

fn ctx_s(c: &NestCtx) -> S {
    f(
        "ctx",
        vec![
            ls(&c.names, |n| nm(*n)),
            ls(&c.lps, |n| nm(*n)),
            na(c.n_p),
            ls(&c.n_idxs, |n| na(*n)),
            exs(&c.params),
            lv(&c.sort),
            ls(&c.formers, cv),
        ],
    )
}

fn container(x: Option<(Nat, Vec<(ConstantVal, Nat)>)>) -> S {
    op(x, |(n, cs)| t2(na(*n), ctors_s(cs)))
}

fn pis(x: Option<(Vec<Expr>, Expr)>) -> S {
    op(x, |(xs, e)| t2(exs(xs), ex(e)))
}

/// The closure an input names: a canonical substitution, a parameter-count reader or a
/// recursor-of-class reader.
fn canon_sub(d: &D, s: &S) -> impl Fn(Name, &[Level]) -> Option<Expr> {
    let x = d.form(s, "canonsub");
    pos::nest_canon_sub(&d.names(&x[0]), &d.levels(&x[1]), d.nat(&x[2]))
}

fn npc_of(d: &D, s: &S) -> impl Fn(Name) -> Nat {
    let x = d.form(s, "npcof");
    let p = d.block(&x[0]);
    let fe = d.env(&x[1]);
    move |i| class_n_pc_of(&p, &fe, i)
}

fn rec_of(d: &D, s: &S) -> impl Fn(Nat) -> Option<Name> {
    let x = d.form(s, "recof");
    let rec_cls = d.nats(&x[0]);
    let cvs = d.list(&x[1], |d, y| d.cv(y));
    move |t| generator::class_rec_of(&rec_cls, &cvs, t)
}

/// One case: the mirror's result for `fun` on `x`.
fn run(d: &D, fun: &str, x: &[S]) -> S {
    let e = |i: usize| d.expr(&x[i]);
    let n = |i: usize| d.nat(&x[i]);
    let es = |i: usize| d.exprs(&x[i]);
    let l = |i: usize| d.level(&x[i]);
    let names = |i: usize| d.names(&x[i]);
    let ctx = || d.ctx(&x[0], &x[1]);
    match fun {
        "instantiate1" => ex(&expr::instantiate1(&e(0), &e(1), n(2))),
        "instantiateList" => ex(&expr::instantiate_list(&e(0), &es(1), n(2))),
        "liftLooseBVars" => ex(&expr::lift_loose_bvars(n(0), n(1), &e(2))),
        "instantiateLift" => ex(&expr::instantiate_lift(&e(0), &es(1), n(2))),
        "dropVars" => ex(&expr::drop_vars(n(0), &e(1))),
        "abstract1" => ex(&expr::abstract1(&e(0), n(1), n(2))),
        "closeTelescope" => ex(&expr::close_telescope(&es(0), n(1), &e(2))),
        "closeLams" => ex(&expr::close_lams(&es(0), n(1), &e(2))),
        "openPisAtFvars" => pis(expr::open_pis_at_fvars(n(0), &e(1), n(2))),
        "stripPis" => pis(expr::strip_pis(n(0), &e(1))),
        "stripLams" => pis(expr::strip_lams(n(0), &e(1))),
        "piResult" => ex(expr::pi_result(&e(0))),
        "piBinders" => {
            let (xs, b) = expr::pi_binders(&e(0));
            t2(exs(&xs), ex(&b))
        }
        "getAppFn" => ex(expr::get_app_fn(&e(0))),
        "getAppArgs" => exs(&expr::get_app_args(&e(0))),
        "mkAppN" => ex(&expr::mk_app_n(e(0), &es(1))),
        "fvarTypeD" => ex(&expr::fvar_type_d(&e(0))),
        "looseBVarsBounded" => bo(expr::loose_bvars_bounded(n(0), &e(1))),
        "hasFvar" => bo(expr::has_fvar(&e(0))),
        "bvarB" => na(expr::bvar_b(&e(0))),
        "fvarB" => na(expr::fvar_b(&e(0))),
        "depth" => na(expr::depth(&e(0))),
        "whnfWalkFuel" => na(expr::whnf_walk_fuel(&e(0))),
        "replaceFVars" => {
            let tab = d.list(&x[0], |d, y| d.pair(y, |d, z| d.nat(z), |d, z| d.expr(z)));
            let fun = |i: Nat| tab.iter().find(|(j, _)| *j == i).map(|(_, v)| v.clone());
            ex(&expr::replace_fvars(&fun, &e(1)))
        }
        "eraseFVarTys" => ex(&expr::erase_fvar_tys(&e(0))),
        "nestOcc" => bo(expr::nest_occ(&names(0), n(1), n(2), &e(3))),
        "structUsedLater" => bo(expr::struct_used_later(&e(0), n(1), n(2))),
        "hasLooseBVarB" => bo(expr::has_loose_bvar_b(n(0), &e(1))),
        "formerResSort" => op(expr::former_res_sort(&e(0)), lv),
        "formerDefHeaded" => bo(expr::former_def_headed(&d.cv(&x[0]))),
        "instantiateLevelParams" => ex(&expr::instantiate_level_params(
            &names(0),
            &d.levels(&x[1]),
            &e(2),
        )),
        "allLevelParamsDefined" => bo(expr::all_level_params_defined(&names(0), &e(1))),
        "nodup" => bo(level::name_nodup(&names(0))),
        "lvlEq" => bo(expr::lvl_eq(&e(0), &e(1))),
        "listRel" => bo(expr::list_rel(
            &|p: &Expr, q: &Expr| expr::lvl_eq(p, q),
            &es(0),
            &es(1),
        )),
        "instPisWith" => op(expr::inst_pis_with(&es(0), &e(1)), ex),
        "targetPiDomsWith" => op(expr::target_pi_doms_with(&es(0), &e(1)), |v| exs(v)),
        "abstractPrefix" => ex(&expr::abstract_prefix(n(0), n(1), &e(2))),
        "wscopedB" => bo(expr::wscoped_b(n(0), &e(1))),
        "subst" => lv(&level::subst(&names(0), &d.levels(&x[1]), &l(2))),
        "allParamsDefined" => bo(level::all_params_defined(&names(0), &l(1))),
        "combining" => lv(&level::combining(l(0), l(1))),
        "simplify" => lv(&level::simplify(&l(0))),
        "leqCore" => op(level::leq_core(n(0), &l(1), &l(2), d.int(&x[3])), |b| {
            bo(*b)
        }),
        "rest" => op(level::rest(n(0), &l(1), &l(2), d.int(&x[3])), |b| bo(*b)),
        "imaxRules" => op(level::imax_rules(n(0), &l(1), &l(2), d.int(&x[3])), |b| {
            bo(*b)
        }),
        "byCases" => op(
            level::by_cases(n(0), d.name(&x[1]), &l(2), &l(3), d.int(&x[4])),
            |b| bo(*b),
        ),
        "leq" => op(level::leq(&l(0), &l(1)), |b| bo(*b)),
        "isEquiv" => op(level::is_equiv(&l(0), &l(1)), |b| bo(*b)),
        "isEquivList" => op(
            level::is_equiv_list(&d.levels(&x[0]), &d.levels(&x[1])),
            |b| bo(*b),
        ),
        "isNeverZero" => bo(level::is_never_zero(&l(0))),
        "zeronessOf" => pw(&level::zeroness_of(&l(0))),
        "phApp" => op(pos::ph_app(n(0), &e(1), n(2)), |(c, us)| {
            t2(nm(*c), lvs(us))
        }),
        "appHole" => op(pos::app_hole(&canon_sub(d, &x[0]), n(1), n(2), &e(3)), ex),
        "replaceApps" => ex(&pos::replace_apps(&canon_sub(d, &x[0]), n(1), n(2), &e(3))),
        "nestPhs" => exs(&pos::nest_phs(n(0))),
        "nestCanonSub" => {
            let sub = pos::nest_canon_sub(&names(0), &d.levels(&x[1]), n(2));
            op(sub(d.name(&x[3]), &d.levels(&x[4])), ex)
        }
        "nestCanonCrest" => op(
            pos::nest_canon_crest(&names(0), &d.levels(&x[1]), n(2), &e(3)),
            ex,
        ),
        "nestKeyMap" => op(pos::nest_key_map(&es(0), &es(1), n(2)), ex),
        "nestCrest" => op(
            pos::nest_crest(&names(0), &d.levels(&x[1]), &es(2), &es(3), &e(4)),
            ex,
        ),
        "nestResHead" => bo(pos::nest_res_head(&e(0))),
        "piDomsOcc" => bo(pos::pi_doms_occ(&names(0), n(1), n(2), n(3), &e(4))),
        "targetCanonParams" => match d.r(&x[1]) {
            S::L(_) => exs(&es(1)
                .iter()
                .map(|y| target_canon_params(&es(0), y))
                .collect::<Vec<_>>()),
            _ => ex(&target_canon_params(&es(0), &e(1))),
        },
        "targetAbs" => ex(&target_abs(&names(0), &d.levels(&x[1]), &es(2), &e(3))),
        "targetHoles" => exs(&target_holes(&es(0), n(1))),
        "structElimLevel" => lv(&generator::struct_elim_level(d.name(&x[0]), d.bool(&x[1]))),
        "structProjPs" => exs(&install::struct_proj_ps(n(0))),
        "structProjArgP" => ex(&install::struct_proj_arg_p(d.name(&x[0]), n(1))),
        "structProjBodiesGo" => op(
            install::struct_proj_bodies_go(d.name(&x[0]), &es(1), n(2), n(3), &e(4)),
            |v| exs(v),
        ),
        "structProjBodies" => op(
            install::struct_proj_bodies(d.name(&x[0]), n(1), n(2), &e(3)),
            |v| exs(v),
        ),
        "piTele" => {
            let (k, b) = iota::pi_tele(&e(0));
            t2(na(k), ex(&b))
        }
        "motiveLevel" => op(iota::motive_level(&es(0), n(1), &e(2)), lv),
        "minorsOf" => ls(&iota::minors_of(&es(0), n(1)), |k| na(*k)),
        "piDomsMentionAny" => bo(install::pi_doms_mention_any(&names(0), &e(1))),
        "mentionsAnyConst" => bo(expr::mentions_any_const(&names(0), &e(1))),
        // install
        "pushDelta" => env_s(&install::push_delta(
            &d.env(&x[0]),
            &d.list(&x[1], |d, y| d.ci(y)),
            &d.list(&x[2], |d, y| d.table(y)),
        )),
        "blockConstants" => ls(&install::block_constants(&d.block(&x[0])), ci),
        "blockCtors" => ls(&install::block_ctors(&d.block(&x[0])), ci),
        "blockRecs" => {
            let p = d.block(&x[0]);
            ls(&install::block_recs(&p, &p.recs), ci)
        }
        "blockFormers" => ls(&install::block_formers(&d.block(&x[0]), d.bool(&x[1])), ci),
        "blockCapsAt" => caps(&install::block_caps_at(
            &d.block(&x[0]),
            n(1),
            d.bool(&x[2]),
        )),
        "blockIsRec" => bo(install::block_is_rec(&d.block(&x[0]))),
        "formerZ" => pw(&install::former_z(&d.cv(&x[0]))),
        "structCtor" => op(struct_ctor(&d.member(&x[0])), |(c, k)| t2(cv(c), na(*k))),
        "blockTables" => {
            let p = d.block(&x[0]);
            op(install::block_tables(&p, &p.members), |v| ls(v, tbl))
        }
        "recFire" => fire(&install::rec_fire(&d.block(&x[0]), &d.recshape(&x[1]))),
        "find" => op(d.env(&x[0]).find(d.name(&x[1])), ci),
        "fenvFind" => op(mk_fenv(&d.env(&x[0])).find(d.name(&x[1])), ci),
        "blockNestCtx" => er(
            install::block_nest_ctx(&d.block(&x[0]), pos::env_find(&d.env(&x[1]))),
            |(c, hs)| t2(ctx_s(c), exs(hs)),
        ),
        "nestCtx" => ctx_s(&install::block_shape_nest_ctx(
            &d.block(&x[0]),
            &es(1),
            pos::env_find(&d.env(&x[2])),
        )),
        // positivity
        "hiAt" => na(pos::hi_at(&ctx(), n(2))),
        "rootHoles" => ls(&pos::root_holes(&ctx()), hole),
        "nestHoles" => op(pos::nest_holes(&ctx()), |v| exs(v)),
        "nestContainer" => container(pos::nest_container(&ctx(), d.name(&x[2]))),
        "targetCtorsOf" => container(pos::target_ctors_of(&d.env(&x[0]), d.name(&x[1]))),
        "nestBlockOf" => ls(&pos::nest_block_of(&ctx(), d.name(&x[2])), |k| nm(*k)),
        "nestFrameMates" => ls(&pos::nest_frame_mates(&ctx(), d.name(&x[2])), |k| nm(*k)),
        "nestCtorEntry" => op(
            pos::nest_ctor_entry(d.name(&x[0]), &d.ci(&x[1])),
            |(c, p, k)| f("t", vec![cv(c), na(*p), na(*k)]),
        ),
        "nestRootCanon" => op(pos::nest_root_canon(&ctx(), &d.cv(&x[2])), ex),
        "nestUniformOk" => bo(pos::nest_uniform_ok(&ctx(), &d.cv(&x[2]))),
        "groupCtors" => op(pos::group_ctors(&ctx(), n(2), &names(3)), |v| ctors_s(v)),
        "nestHoleImg" => op(pos::nest_hole_img(&ctx(), &d.holes(&x[2]), n(3)), ex),
        "nestHoleAt" => op(pos::nest_hole_at(&ctx(), &d.holes(&x[2]), n(3)), hole),
        "nestWalkStack" => ls(&pos::nest_walk_stack(&ctx(), &d.holes(&x[2]), &es(3)), hole),
        "nestCtorNf" => nf(&pos::nest_ctor_nf(
            &ctx(),
            &d.holes(&x[2]),
            n(3),
            &d.levels(&x[4]),
            &es(5),
            &d.cv(&x[6]),
            &es(7),
            &e(8),
        )),
        "grpKeys" | "grpNews" | "grpHoles" => {
            let gi = if fun == "grpHoles" {
                1
            } else if fun == "grpNews" {
                3
            } else {
                2
            };
            let grp = d.list(&x[gi], |d, y| d.pair(y, |d, z| d.name(z), |d, z| d.expr(z)));
            match fun {
                "grpKeys" => ls(&pos::grp_keys(&d.levels(&x[0]), &es(1), &grp), key),
                "grpNews" => ls(&pos::grp_news(&d.levels(&x[0]), &es(1), n(2), &grp), hole),
                _ => exs(&pos::grp_holes(n(0), &grp)),
            }
        }
        "classSeeds" => {
            let ms = d.list(&x[3], |d, y| d.major(y));
            ls(&class_seeds(&ctx(), &es(2), &ms), |(k, c)| {
                t2(key(k), na(*c))
            })
        }
        "nestSeedOf" => {
            let (k, c) = pos::nest_seed_of(
                &ctx(),
                &es(2),
                d.name(&x[3]),
                &d.levels(&x[4]),
                &es(5),
                n(6),
            );
            t2(key(&k), na(c))
        }
        // classes
        "classNPcOf" => na(class_n_pc_of(&d.block(&x[0]), &d.env(&x[1]), d.name(&x[2]))),
        "classRead" => {
            let npc = npc_of(d, &x[1]);
            op(
                class_read(n(0), &npc, &d.list(&x[2], |d, y| d.recshape(y))),
                cread,
            )
        }
        "classes" => ls(&classes(&d.cread(&x[0])), ckey),
        "motiveSlot" => op(motive_slot(&d.cread(&x[0]), n(1)), |k| na(*k)),
        "classOfMotiveVar" => op(class_of_motive_var(n(0), &d.nats(&x[1]), n(2)), |k| na(*k)),
        "classReadMinor" => op(class_read_minor(n(0), &d.nats(&x[1]), n(2), &e(3)), slot),
        "classReadSlots" => {
            let npc = npc_of(d, &x[0]);
            op(
                class_read_slots(&npc, n(1), n(2), &d.nats(&x[3]), n(4), &e(5)),
                |v| ls(v, slot),
            )
        }
        "classKeyCanon" => ckey(&class_key_canon(&es(0), &d.ckey(&x[1]))),
        "classKeyOf" => er(class_key_of(n(0), &es(1), &d.ckey(&x[2])), ckey),
        "recKExpected" => bo(generator::rec_k_expected(&d.block(&x[0]), &d.major(&x[1]))),
        "auxRuleFire" => fire(&generator::aux_rule_fire(&d.major(&x[0]), n(1))),
        "generatedFire" => fire(&generator::generated_fire(&d.major(&x[0]), n(1))),
        "targetCtorAt" => ex(&target_ctor_at(&d.major(&x[0]), &d.cv(&x[1]))),
        "streamNestedOk" => bo(generator::stream_nested_ok(
            &e(0),
            n(1),
            n(2),
            &d.fire(&x[3]),
        )),
        "blockLargeElimAllowed" => bo(generator::block_large_elim_allowed(
            &d.block(&x[0]),
            d.bool(&x[1]),
        )),
        "classMinorSlot" => er(
            generator::class_minor_slot(&d.cread(&x[0]), n(1), d.name(&x[2])),
            |(s, ihs)| t2(na(*s), ihs_s(ihs)),
        ),
        "classFieldsOf" => {
            let ihs = d.list(&x[2], |d, y| d.pair(y, |d, z| d.nat(z), |d, z| d.nat(z)));
            er(
                generator::class_fields_of(&d.block(&x[0]), d.name(&x[1]), &ihs, n(3), &es(4)),
                |v| ls(v, field),
            )
        }
        "isMinor" => bo(generator::is_minor(&d.slot(&x[0]))),
        "prefixBinders" => op(d.gen(&x[0]).prefix_binders(), |v| exs(v)),
        "slotVar" => ex(&d.gen(&x[0]).slot_var(n(1))),
        "motVar" => ex(&d.gen(&x[0]).mot_var(n(1))),
        "binder" => ex(&d.gen(&x[0]).binder(&e(1))),
        "classBinder" => ex(&generator::class_binder(&e(0))),
        "major" => pis(d.gen(&x[0]).major(n(1), n(2))),
        "motiveTy" => op(d.gen(&x[0]).motive_ty(n(1), n(2)), ex),
        "classGenRecTy" => op(generator::class_gen_rec_ty(&d.gen(&x[0]), n(1)), ex),
        "classRecOf" => op(
            generator::class_rec_of(&d.nats(&x[0]), &d.list(&x[1], |d, y| d.cv(y)), n(2)),
            |k| nm(*k),
        ),
        "minorTy" => op(d.gen(&x[0]).minor_ty(n(1), &d.cctor(&x[2]), n(3)), ex),
        "classGenRule" => {
            let r = rec_of(d, &x[1]);
            op(
                generator::class_gen_rule(
                    &d.gen(&x[0]),
                    &r,
                    &d.levels(&x[2]),
                    n(3),
                    &d.cctor(&x[4]),
                ),
                ex,
            )
        }
        "ihParts" => op(
            d.gen(&x[0]).ih_parts(n(1), n(2), &e(3), n(4)),
            |(xs, ys)| t2(exs(xs), exs(ys)),
        ),
        // iota
        "iotaFrame" => op(
            iota::iota_frame(&d.cv(&x[0]), n(1), n(2)),
            |(p, q, b, u)| f("t", vec![exs(p), exs(q), ex(b), lv(u)]),
        ),
        "iotaPartsOf" => op(
            iota::iota_parts_of(&d.cv(&x[0]), n(1), n(2), n(3), &d.rule(&x[4])),
            parts,
        ),
        "ctorLevels" => lvs(&iota::rec_rule_ctor_levels(&d.rule(&x[0]), &names(1))),
        "iotaParams" => exs(&iota::rec_rule_iota_params(&d.rule(&x[0]), n(1), n(2))),
        "iotaPartsAt" => op(
            iota::iota_parts_at(&d.cv(&x[0]), n(1), n(2), n(3), &d.rule(&x[4])),
            parts,
        ),
        other => panic!("no mirror for {other}"),
    }
}

/// The K items no case can exercise: records only (K37, K58), and a `Prop` (K57, whose `Bool`
/// form `wscopedB` is K56).
const UNCOVERABLE: [u32; 3] = [37, 57, 58];

#[test]
fn the_mirror_agrees_with_con_leche_on_the_corpus() {
    // The corpus holds a level 10001 successors deep (fuel exhaustion); recursion needs room.
    std::thread::Builder::new()
        .stack_size(1 << 30)
        .spawn(replay)
        .unwrap()
        .join()
        .unwrap();
}

fn replay() {
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/fixtures/corpus.sexp");
    let text = std::fs::read_to_string(path).unwrap();
    let mut defs = HashMap::new();
    let mut per_k: BTreeMap<u32, usize> = BTreeMap::new();
    let mut mismatches: BTreeMap<String, (usize, String)> = BTreeMap::new();
    for line in text.lines() {
        let S::F(v) = parse(line) else {
            panic!("line {line}")
        };
        match &v[0] {
            S::A(t) if t == "def" => {
                let S::A(id) = &v[1] else { panic!() };
                defs.insert(id.clone(), v[2].clone());
            }
            S::A(t) if t == "case" => {
                let S::A(k) = &v[1] else { panic!() };
                let S::A(fun) = &v[2] else { panic!() };
                let S::F(args) = &v[3] else { panic!() };
                let d = D { defs: &defs };
                let got = run(&d, fun, &args[1..]);
                *per_k.entry(k[1..].parse().unwrap()).or_default() += 1;
                if got != v[4] {
                    let entry = mismatches
                        .entry(format!("{k} {fun}"))
                        .or_insert((0, String::new()));
                    if entry.0 == 0 {
                        entry.1 = format!("{line}\n  mirror: {got:?}");
                    }
                    entry.0 += 1;
                }
            }
            other => panic!("line kind {other:?}"),
        }
    }
    let missing: BTreeSet<u32> = (1..=97)
        .filter(|k| !per_k.contains_key(k) && !UNCOVERABLE.contains(k))
        .collect();
    let report: Vec<String> = mismatches
        .iter()
        .map(|(k, (n, first))| format!("{k}: {n} cases, first:\n{first}"))
        .collect();
    assert!(
        mismatches.is_empty(),
        "{} functions disagree:\n{}",
        mismatches.len(),
        report.join("\n")
    );
    assert!(missing.is_empty(), "K items without a case: {missing:?}");
}
