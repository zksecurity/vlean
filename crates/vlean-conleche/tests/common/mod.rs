//! The s-expression reader and the con-leche printers shared by the differential tests.
#![allow(dead_code)]

pub mod vlean;

use std::collections::HashMap;

use vlean_conleche::classes::*;
use vlean_conleche::env::*;
use vlean_conleche::expr::{self, Expr, Literal, NatLit};
use vlean_conleche::generator::{self, ClassCtor, ClassField, ClassGen};
use vlean_conleche::iota::IotaParts;
use vlean_conleche::level::{self, Level, PropWhen};
use vlean_conleche::positivity::{self as pos, NestCtorNf, NestCtx, NestHole, NestKey};
use vlean_conleche::{CheckError, Name, Nat, ANONYMOUS, MOTIVE};

/// An s-expression: an atom, a `( … )` form or a `[ … ]` list.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum S {
    A(String),
    F(Vec<S>),
    L(Vec<S>),
}

pub fn parse(text: &str) -> S {
    pub fn go(toks: &[&str], i: &mut usize) -> S {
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

pub fn a(s: &str) -> S {
    S::A(s.to_string())
}

pub fn f(tag: &str, xs: Vec<S>) -> S {
    let mut v = vec![a(tag)];
    v.extend(xs);
    S::F(v)
}

/// Decoding, with `(ref id)` resolved against the fixture's definitions.
pub struct D<'a> {
    pub defs: &'a HashMap<String, S>,
}

impl D<'_> {
    pub fn r<'b>(&'b self, s: &'b S) -> &'b S {
        match s {
            S::F(v) if v.len() == 2 && v[0] == a("ref") => {
                let S::A(id) = &v[1] else { panic!("ref {s:?}") };
                self.defs.get(id).unwrap_or_else(|| panic!("no def {id}"))
            }
            _ => s,
        }
    }

    /// `s` with every `(ref id)` replaced by its definition, recursively.
    pub fn expand(&self, s: &S) -> S {
        match self.r(s) {
            S::A(x) => S::A(x.clone()),
            S::F(v) => S::F(v.iter().map(|x| self.expand(x)).collect()),
            S::L(v) => S::L(v.iter().map(|x| self.expand(x)).collect()),
        }
    }

    pub fn form<'b>(&'b self, s: &'b S, tag: &str) -> &'b [S] {
        match self.r(s) {
            S::F(v) if v[0] == a(tag) => &v[1..],
            other => panic!("expected ({tag} …), got {other:?}"),
        }
    }

    pub fn atom<'b>(&'b self, s: &'b S) -> &'b str {
        match self.r(s) {
            S::A(x) => x,
            other => panic!("expected an atom, got {other:?}"),
        }
    }

    pub fn nat(&self, s: &S) -> Nat {
        self.atom(s).parse().unwrap()
    }

    pub fn int(&self, s: &S) -> i64 {
        self.atom(s).parse().unwrap()
    }

    pub fn bool(&self, s: &S) -> bool {
        match self.atom(s) {
            "true" => true,
            "false" => false,
            x => panic!("bool {x}"),
        }
    }

    pub fn name(&self, s: &S) -> Name {
        match self.atom(s) {
            "anon" => ANONYMOUS,
            "motive" => MOTIVE,
            x => x.parse().unwrap(),
        }
    }

    pub fn list<T>(&self, s: &S, g: impl Fn(&Self, &S) -> T) -> Vec<T> {
        match self.r(s) {
            S::L(v) => v.iter().map(|x| g(self, x)).collect(),
            other => panic!("expected a list, got {other:?}"),
        }
    }

    pub fn names(&self, s: &S) -> Vec<Name> {
        self.list(s, |d, x| d.name(x))
    }

    pub fn nats(&self, s: &S) -> Vec<Nat> {
        self.list(s, |d, x| d.nat(x))
    }

    pub fn level(&self, s: &S) -> Level {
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

    pub fn levels(&self, s: &S) -> Vec<Level> {
        self.list(s, |d, x| d.level(x))
    }

    pub fn expr(&self, s: &S) -> Expr {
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

    pub fn exprs(&self, s: &S) -> Vec<Expr> {
        self.list(s, |d, x| d.expr(x))
    }

    pub fn pair<A, B>(
        &self,
        s: &S,
        g: impl Fn(&Self, &S) -> A,
        h: impl Fn(&Self, &S) -> B,
    ) -> (A, B) {
        let x = self.form(s, "t");
        (g(self, &x[0]), h(self, &x[1]))
    }

    pub fn cv(&self, s: &S) -> ConstantVal {
        let x = self.form(s, "cv");
        ConstantVal {
            name: self.name(&x[0]),
            level_params: self.names(&x[1]),
            ty: self.expr(&x[2]),
        }
    }

    pub fn caps(&self, s: &S) -> IndCaps {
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

    pub fn fire(&self, s: &S) -> RecRuleFire {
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

    pub fn rule(&self, s: &S) -> RecRule {
        let x = self.form(s, "rule");
        RecRule {
            ctor: self.name(&x[0]),
            nfields: self.nat(&x[1]),
            fire: self.fire(&x[2]),
            rhs: self.expr(&x[3]),
        }
    }

    pub fn hint(&self, s: &S) -> ReducibilityHint {
        match self.r(s) {
            S::A(x) if x == "opaque" => ReducibilityHint::Opaque,
            S::A(x) if x == "abbrev" => ReducibilityHint::Abbrev,
            _ => ReducibilityHint::Regular(self.nat(&self.form(s, "regular")[0])),
        }
    }

    pub fn ci(&self, s: &S) -> ConstantInfo {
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

    pub fn table(&self, s: &S) -> ProjTable {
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

    pub fn env(&self, s: &S) -> Env {
        let x = self.form(s, "env");
        Env {
            consts: self.list(&x[0], |d, y| d.ci(y)),
            tables: self.list(&x[1], |d, y| d.table(y)),
        }
    }

    pub fn ctors(&self, s: &S) -> Vec<(ConstantVal, Nat)> {
        self.list(s, |d, y| d.pair(y, |d, z| d.cv(z), |d, z| d.nat(z)))
    }

    pub fn member(&self, s: &S) -> MemberShape {
        let x = self.form(s, "member");
        MemberShape {
            cv_t: self.cv(&x[0]),
            declared: self.cv(&x[1]),
            n_idx: self.nat(&x[2]),
            ctors: self.ctors(&x[3]),
        }
    }

    pub fn recshape(&self, s: &S) -> RecShape {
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

    pub fn block(&self, s: &S) -> BlockShape {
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

    pub fn key(&self, s: &S) -> NestKey {
        let x = self.form(s, "key");
        NestKey {
            cname: self.name(&x[0]),
            lvls: self.levels(&x[1]),
            ds: self.exprs(&x[2]),
        }
    }

    pub fn hole(&self, s: &S) -> NestHole {
        let x = self.form(s, "hole");
        NestHole {
            key: self.key(&x[0]),
            base: self.nat(&x[1]),
            n_idx: self.nat(&x[2]),
        }
    }

    pub fn holes(&self, s: &S) -> Vec<NestHole> {
        self.list(s, |d, y| d.hole(y))
    }

    pub fn nf(&self, s: &S) -> NestCtorNf {
        let x = self.form(s, "ctornf");
        NestCtorNf {
            ctor: self.name(&x[0]),
            lvls: self.levels(&x[1]),
            ds: self.exprs(&x[2]),
            ty: self.expr(&x[3]),
        }
    }

    pub fn ckey(&self, s: &S) -> ClassKey {
        let x = self.form(s, "ckey");
        ClassKey {
            ind: self.name(&x[0]),
            lvls: self.levels(&x[1]),
            ds: self.exprs(&x[2]),
        }
    }

    pub fn slot(&self, s: &S) -> ClassSlot {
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

    pub fn cread(&self, s: &S) -> ClassRead {
        let x = self.form(s, "cread");
        ClassRead {
            slots: self.list(&x[0], |d, y| d.slot(y)),
            rec_cls: self.nats(&x[1]),
        }
    }

    pub fn major(&self, s: &S) -> TargetMajor {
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

    pub fn opt<T>(&self, s: &S, g: impl Fn(&Self, &S) -> T) -> Option<T> {
        match self.r(s) {
            S::A(x) if x == "none" => None,
            S::F(v) if v[0] == a("some") => Some(g(self, &v[1])),
            other => panic!("option {other:?}"),
        }
    }

    pub fn field(&self, s: &S) -> ClassField {
        match self.r(s) {
            S::A(x) if x == "ordinary" => ClassField::Ordinary,
            _ => {
                let x = self.form(s, "recursive");
                ClassField::Recursive(self.nat(&x[0]), self.nat(&x[1]))
            }
        }
    }

    pub fn cctor(&self, s: &S) -> ClassCtor {
        let x = self.form(s, "cctor");
        ClassCtor {
            cv: self.cv(&x[0]),
            n_f: self.nat(&x[1]),
            kinds: self.list(&x[2], |d, y| d.field(y)),
            ty_d: self.expr(&x[3]),
            ty_n: self.expr(&x[4]),
        }
    }

    pub fn gen(&self, s: &S) -> ClassGen {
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
    pub fn ctx(&self, s: &S, env: &S) -> NestCtx {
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

pub fn nm(n: Name) -> S {
    if n == ANONYMOUS {
        a("anon")
    } else if n == MOTIVE {
        a("motive")
    } else {
        a(&n.to_string())
    }
}

pub fn na(n: Nat) -> S {
    a(&n.to_string())
}

pub fn bo(b: bool) -> S {
    a(if b { "true" } else { "false" })
}

pub fn ls<T>(xs: &[T], g: impl Fn(&T) -> S) -> S {
    S::L(xs.iter().map(g).collect())
}

pub fn op<T>(x: Option<T>, g: impl Fn(&T) -> S) -> S {
    match x {
        None => a("none"),
        Some(x) => f("some", vec![g(&x)]),
    }
}

pub fn t2(x: S, y: S) -> S {
    f("t", vec![x, y])
}

pub fn er<T>(x: Result<T, CheckError>, g: impl Fn(&T) -> S) -> S {
    match x {
        Ok(x) => f("ok", vec![g(&x)]),
        Err(CheckError::Invalid(_)) => f("err", vec![a("invalid")]),
        Err(CheckError::Internal(_)) => f("err", vec![a("internal")]),
        Err(CheckError::NotImplemented(_)) => f("err", vec![a("notimpl")]),
    }
}

pub fn lv(l: &Level) -> S {
    match l {
        Level::Zero => a("z"),
        Level::Succ(u) => f("s", vec![lv(u)]),
        Level::Max(x, y) => f("max", vec![lv(x), lv(y)]),
        Level::IMax(x, y) => f("imax", vec![lv(x), lv(y)]),
        Level::Param(n) => f("p", vec![nm(*n)]),
    }
}

pub fn lvs(us: &[Level]) -> S {
    ls(us, lv)
}

pub fn ex(e: &Expr) -> S {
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

pub fn exs(es: &[Expr]) -> S {
    ls(es, ex)
}

pub fn cv(c: &ConstantVal) -> S {
    f(
        "cv",
        vec![nm(c.name), ls(&c.level_params, |n| nm(*n)), ex(&c.ty)],
    )
}

pub fn caps(c: &IndCaps) -> S {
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

pub fn fire(x: &RecRuleFire) -> S {
    match x {
        RecRuleFire::Plain => a("plain"),
        RecRuleFire::Nested(l, p) => f("nested", vec![lvs(l), exs(p)]),
        RecRuleFire::Levels(l) => f("levels", vec![lvs(l)]),
    }
}

pub fn rule(r: &RecRule) -> S {
    f(
        "rule",
        vec![nm(r.ctor), na(r.nfields), fire(&r.fire), ex(&r.rhs)],
    )
}

pub fn hint(h: &ReducibilityHint) -> S {
    match h {
        ReducibilityHint::Opaque => a("opaque"),
        ReducibilityHint::Abbrev => a("abbrev"),
        ReducibilityHint::Regular(n) => f("regular", vec![na(*n)]),
    }
}

pub fn ci(c: &ConstantInfo) -> S {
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

pub fn tbl(t: &ProjTable) -> S {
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

pub fn env_s(e: &Env) -> S {
    f("env", vec![ls(&e.consts, ci), ls(&e.tables, tbl)])
}

pub fn ctors_s(cs: &[(ConstantVal, Nat)]) -> S {
    ls(cs, |(c, n)| t2(cv(c), na(*n)))
}

pub fn key(k: &NestKey) -> S {
    f("key", vec![nm(k.cname), lvs(&k.lvls), exs(&k.ds)])
}

pub fn hole(h: &NestHole) -> S {
    f("hole", vec![key(&h.key), na(h.base), na(h.n_idx)])
}

pub fn nf(n: &NestCtorNf) -> S {
    f(
        "ctornf",
        vec![nm(n.ctor), lvs(&n.lvls), exs(&n.ds), ex(&n.ty)],
    )
}

pub fn ckey(k: &ClassKey) -> S {
    f("ckey", vec![nm(k.ind), lvs(&k.lvls), exs(&k.ds)])
}

pub fn ihs_s(ihs: &[(Nat, Nat)]) -> S {
    ls(ihs, |(x, y)| t2(na(*x), na(*y)))
}

pub fn slot(s: &ClassSlot) -> S {
    match s {
        ClassSlot::Motive(k) => f("motive", vec![ckey(k)]),
        ClassSlot::Minor(c, n, ihs) => f("minor", vec![na(*c), nm(*n), ihs_s(ihs)]),
    }
}

pub fn cread(r: &ClassRead) -> S {
    f(
        "cread",
        vec![ls(&r.slots, slot), ls(&r.rec_cls, |n| na(*n))],
    )
}

pub fn field(k: &ClassField) -> S {
    match k {
        ClassField::Ordinary => a("ordinary"),
        ClassField::Recursive(c, t) => f("recursive", vec![na(*c), na(*t)]),
    }
}

pub fn parts(p: &IotaParts) -> S {
    f(
        "parts",
        vec![exs(&p.field_doms), exs(&p.idx), lvs(&p.us), exs(&p.params)],
    )
}

pub fn pw(p: &PropWhen) -> S {
    match p {
        PropWhen::Never => a("never"),
        PropWhen::IfAllZero(ps) => f("ifallzero", vec![ls(ps, |n| nm(*n))]),
    }
}

pub fn ctx_s(c: &NestCtx) -> S {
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

pub fn container(x: Option<(Nat, Vec<(ConstantVal, Nat)>)>) -> S {
    op(x, |(n, cs)| t2(na(*n), ctors_s(cs)))
}

pub fn pis(x: Option<(Vec<Expr>, Expr)>) -> S {
    op(x, |(xs, e)| t2(exs(xs), ex(e)))
}

/// The closure an input names: a canonical substitution, a parameter-count reader or a
/// recursor-of-class reader.
pub fn canon_sub(d: &D, s: &S) -> impl Fn(Name, &[Level]) -> Option<Expr> {
    let x = d.form(s, "canonsub");
    pos::nest_canon_sub(&d.names(&x[0]), &d.levels(&x[1]), d.nat(&x[2]))
}

pub fn npc_of(d: &D, s: &S) -> impl Fn(Name) -> Nat {
    let x = d.form(s, "npcof");
    let p = d.block(&x[0]);
    let fe = d.env(&x[1]);
    move |i| class_n_pc_of(&p, &fe, i)
}

pub fn rec_of(d: &D, s: &S) -> impl Fn(Nat) -> Option<Name> {
    let x = d.form(s, "recof");
    let rec_cls = d.nats(&x[0]);
    let cvs = d.list(&x[1], |d, y| d.cv(y));
    move |t| generator::class_rec_of(&rec_cls, &cvs, t)
}
