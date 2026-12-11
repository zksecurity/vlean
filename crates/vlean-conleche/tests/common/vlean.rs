//! The decoders and printers of the vlean-side values `tests/lean/Nested.lean` prints.

use std::collections::HashMap;
use std::rc::Rc;

use super::*;

use vlean_conleche::block::*;
use vlean_conleche::context::{self, Context, QuotPin, SlotKind, StringPin};
use vlean_conleche::expr::NatLit;
use vlean_conleche::layout::{RelaxedWitness, SourceEntry, Sources};
use vlean_conleche::vlean::{DeclName, Expr as VExpr, Level as VLevel};

/// The `(def id value)` lines of a fixture.
pub fn load_defs(path: &str) -> HashMap<String, S> {
    let text = std::fs::read_to_string(path).unwrap();
    let mut defs = HashMap::new();
    for line in text.lines().filter(|l| l.starts_with("(def ")) {
        let S::F(v) = parse(line) else { panic!() };
        let S::A(id) = &v[1] else { panic!() };
        defs.insert(id.clone(), v[2].clone());
    }
    defs
}

/// The vlean-side decoders.
pub trait VD {
    fn vlevel(&self, s: &S) -> VLevel;
    fn vexpr(&self, s: &S) -> VExpr;
    fn dname(&self, s: &S) -> DeclName;
    fn konst(&self, s: &S) -> Constant;
    fn ctor(&self, s: &S) -> Constructor;
    fn vmember(&self, s: &S) -> Member;
    fn vblock(&self, s: &S) -> Block;
    fn rec_record(&self, s: &S) -> RecursorRecord;
    fn public(&self, s: &S) -> PublicBlock;
    fn smember(&self, s: &S) -> SourceMember;
    fn group(&self, s: &S) -> SourceGroup;
    fn entry(&self, s: &S) -> SourceEntry;
    fn sources(&self, s: &S) -> Sources;
    fn witness(&self, s: &S) -> RelaxedWitness;
    fn context(&self, s: &S) -> Context;
}

impl VD for D<'_> {
    fn vlevel(&self, s: &S) -> VLevel {
        match self.r(s) {
            S::A(x) if x == "z" => VLevel::Zero,
            S::F(v) => match (&v[0], &v[1..]) {
                (S::A(t), [x]) if t == "s" => VLevel::Succ(Box::new(self.vlevel(x))),
                (S::A(t), [x]) if t == "p" => VLevel::Param(self.nat(x)),
                (S::A(t), [x, y]) if t == "max" => {
                    VLevel::Max(Box::new(self.vlevel(x)), Box::new(self.vlevel(y)))
                }
                (S::A(t), [x, y]) if t == "imax" => {
                    VLevel::IMax(Box::new(self.vlevel(x)), Box::new(self.vlevel(y)))
                }
                _ => panic!("level {s:?}"),
            },
            _ => panic!("level {s:?}"),
        }
    }

    fn vexpr(&self, s: &S) -> VExpr {
        let S::F(v) = self.r(s) else {
            panic!("expr {s:?}")
        };
        let S::A(tag) = &v[0] else {
            panic!("expr {s:?}")
        };
        let x = &v[1..];
        let e = |i: usize| Rc::new(self.vexpr(&x[i]));
        match tag.as_str() {
            "bv" => VExpr::BVar(self.nat(&x[0])),
            "fv" => VExpr::FVar(self.nat(&x[0]), e(1)),
            "sort" => VExpr::Sort(self.vlevel(&x[0])),
            "c" => VExpr::Const(self.nat(&x[0]), self.list(&x[1], |d, y| d.vlevel(y))),
            "app" => VExpr::App(e(0), e(1)),
            "lam" => VExpr::Lam(e(0), e(1)),
            "pi" => VExpr::Pi(e(0), e(1)),
            "let" => VExpr::LetE(e(0), e(1), e(2)),
            "nat" => VExpr::NatLit(NatLit::from_u128(self.atom(&x[0]).parse().unwrap())),
            "str" => VExpr::StrLit(self.atom(&x[0]).to_string()),
            "proj" => VExpr::Proj(self.nat(&x[0]), self.nat(&x[1]), e(2)),
            _ => panic!("expr {s:?}"),
        }
    }

    fn dname(&self, s: &S) -> DeclName {
        match self.r(s) {
            S::A(x) if x == "anon" => DeclName::Anonymous,
            S::F(v) => match (&v[0], &v[1..]) {
                (S::A(t), [p, x]) if t == "s" => self.dname(p).str(self.atom(x)),
                (S::A(t), [p, x]) if t == "n" => self.dname(p).num(self.nat(x)),
                _ => panic!("name {s:?}"),
            },
            _ => panic!("name {s:?}"),
        }
    }

    fn konst(&self, s: &S) -> Constant {
        let x = self.form(s, "k");
        Constant {
            index: self.nat(&x[0]),
            name: self.dname(&x[1]),
            ty: self.vexpr(&x[2]),
        }
    }

    fn ctor(&self, s: &S) -> Constructor {
        let x = self.form(s, "kc");
        Constructor {
            constant: self.konst(&x[0]),
            num_fields: self.nat(&x[1]),
            rhs: self.vexpr(&x[2]),
        }
    }

    fn vmember(&self, s: &S) -> Member {
        let x = self.form(s, "m");
        Member {
            former: self.konst(&x[0]),
            num_indices: self.nat(&x[1]),
            ctors: self.list(&x[2], |d, y| d.ctor(y)),
            recursor: self.konst(&x[3]),
            is_k: self.bool(&x[4]),
        }
    }

    fn vblock(&self, s: &S) -> Block {
        let x = self.form(s, "b");
        Block {
            num_universes: self.nat(&x[0]),
            num_params: self.nat(&x[1]),
            members: self.list(&x[2], |d, y| d.vmember(y)),
            recursive: self.bool(&x[3]),
            large: self.bool(&x[4]),
        }
    }

    fn rec_record(&self, s: &S) -> RecursorRecord {
        let x = self.form(s, "rr");
        RecursorRecord {
            constant: self.konst(&x[0]),
            num_indices: self.nat(&x[1]),
            rules: self.list(&x[2], |d, y| {
                let r = d.form(y, "row");
                RuleRecord {
                    ctor: d.nat(&r[0]),
                    num_fields: d.nat(&r[1]),
                    rhs: d.vexpr(&r[2]),
                }
            }),
        }
    }

    fn public(&self, s: &S) -> PublicBlock {
        let x = self.form(s, "pb");
        PublicBlock {
            original: self.vblock(&x[0]),
            auxiliary: self.list(&x[1], |d, y| d.rec_record(y)),
        }
    }

    fn smember(&self, s: &S) -> SourceMember {
        let x = self.form(s, "sm");
        SourceMember {
            former: self.konst(&x[0]),
            num_indices: self.nat(&x[1]),
            ctors: self.list(&x[2], |d, y| d.konst(y)),
        }
    }

    fn group(&self, s: &S) -> SourceGroup {
        let x = self.form(s, "g");
        SourceGroup {
            num_params: self.nat(&x[0]),
            num_universes: self.nat(&x[1]),
            members: self.list(&x[2], |d, y| d.smember(y)),
            recursive: self.bool(&x[3]),
        }
    }

    fn entry(&self, s: &S) -> SourceEntry {
        let S::F(v) = self.r(s) else {
            panic!("entry {s:?}")
        };
        let x = &v[1..];
        match &v[0] {
            S::A(t) if t == "typeOnly" => {
                SourceEntry::TypeOnly(self.nat(&x[0]), self.nat(&x[1]), self.vexpr(&x[2]))
            }
            S::A(t) if t == "former" => SourceEntry::Former(self.group(&x[0]), self.smember(&x[1])),
            S::A(t) if t == "ctor" => SourceEntry::Ctor(
                self.group(&x[0]),
                self.smember(&x[1]),
                self.konst(&x[2]),
                self.nat(&x[3]),
                self.nat(&x[4]),
            ),
            S::A(t) if t == "alias" => {
                SourceEntry::Alias(self.nat(&x[0]), self.nat(&x[1]), self.vlevel(&x[2]))
            }
            S::A(t) if t == "definition" => SourceEntry::Definition(
                self.nat(&x[0]),
                self.nat(&x[1]),
                self.vexpr(&x[2]),
                self.vexpr(&x[3]),
            ),
            _ => panic!("entry {s:?}"),
        }
    }

    fn sources(&self, s: &S) -> Sources {
        Sources {
            entries: self.list(s, |d, y| d.entry(y)),
        }
    }

    fn witness(&self, s: &S) -> RelaxedWitness {
        let x = self.form(s, "witness");
        RelaxedWitness {
            sort: self.level(&x[0]),
            params: self.exprs(&x[1]),
            holes: self.exprs(&x[2]),
            read: self.cread(&x[3]),
            classes: self.list(&x[4], |d, y| d.major(y)),
            gen: self.gen(&x[5]),
            tables: self.list(&x[6], |d, y| d.table(y)),
            data: self.list(&x[7], |d, y| d.exprs(y)),
            gtys: self.exprs(&x[8]),
            gens: self.list(&x[9], |d, y| d.exprs(y)),
        }
    }

    fn context(&self, s: &S) -> Context {
        let S::F(v) = self.r(s) else {
            panic!("context {s:?}")
        };
        let S::A(tag) = &v[0] else {
            panic!("context {s:?}")
        };
        let x = &v[1..];
        let roles: Roles = &context::no_roles;
        match tag.as_str() {
            "ctx-empty" => Context::empty(),
            "ctx-point" => context::publish(
                &self.context(&x[4]),
                self.nat(&x[0]),
                self.nat(&x[1]),
                &self.vexpr(&x[2]),
                Some(&self.vexpr(&x[3])),
                SlotKind::Definition,
                0,
                false,
                false,
                None,
                None,
            ),
            "ctx-published" => context::published(roles, &self.context(&x[1]), &self.vblock(&x[0])),
            "ctx-pub-nested" => self.public(&x[0]).published(&self.context(&x[1]), roles),
            "formerStage" => {
                context::former_stage(&self.context(&x[1]), &self.public(&x[0]), roles)
            }
            "ctorStage" => context::ctor_stage(&self.context(&x[1]), &self.public(&x[0]), roles),
            "ruleStage" => context::rule_stage(&self.context(&x[1]), &self.public(&x[0]), roles),
            "columns" => self.public(&x[0]).columns(&self.context(&x[1]), roles),
            "withTypesNone" => {
                let p = self.public(&x[0]);
                context::with_types(&self.context(&x[1]), &p.original, roles, &[])
            }
            _ => panic!("context {s:?}"),
        }
    }
}

// The vlean-side printers, `Nested.lean`'s serialization.

pub fn vlv(u: &VLevel) -> S {
    match u {
        VLevel::Zero => a("z"),
        VLevel::Param(i) => f("p", vec![na(*i)]),
        VLevel::Succ(u) => f("s", vec![vlv(u)]),
        VLevel::Max(u, v) => f("max", vec![vlv(u), vlv(v)]),
        VLevel::IMax(u, v) => f("imax", vec![vlv(u), vlv(v)]),
    }
}

pub fn vex(e: &VExpr) -> S {
    match e {
        VExpr::BVar(i) => f("bv", vec![na(*i)]),
        VExpr::FVar(i, t) => f("fv", vec![na(*i), vex(t)]),
        VExpr::Sort(u) => f("sort", vec![vlv(u)]),
        VExpr::Const(c, us) => f("c", vec![na(*c), S::L(us.iter().map(vlv).collect())]),
        VExpr::App(x, y) => f("app", vec![vex(x), vex(y)]),
        VExpr::Lam(x, y) => f("lam", vec![vex(x), vex(y)]),
        VExpr::Pi(x, y) => f("pi", vec![vex(x), vex(y)]),
        VExpr::LetE(x, y, z) => f("let", vec![vex(x), vex(y), vex(z)]),
        VExpr::NatLit(n) => {
            let v = n
                .limbs()
                .iter()
                .rev()
                .fold(0u128, |acc, l| (acc << 32) | u128::from(*l));
            f("nat", vec![a(&v.to_string())])
        }
        VExpr::StrLit(s) => f("str", vec![a(s)]),
        VExpr::Proj(c, i, t) => f("proj", vec![na(*c), na(*i), vex(t)]),
    }
}

pub fn dn(n: &DeclName) -> S {
    match n {
        DeclName::Anonymous => a("anon"),
        DeclName::Str(p, s) => f("s", vec![dn(p), a(s)]),
        DeclName::Num(p, k) => f("n", vec![dn(p), na(*k)]),
    }
}

pub fn kc(c: &Constant) -> S {
    f("k", vec![na(c.index), dn(&c.name), vex(&c.ty)])
}

pub fn kpos(p: &Position) -> S {
    match p {
        Position::Former(i) => f("former", vec![na(*i)]),
        Position::Ctor(i, j) => f("ctor", vec![na(*i), na(*j)]),
        Position::Recursor(i) => f("recursor", vec![na(*i)]),
    }
}

pub fn kent(e: &Entry) -> S {
    f(
        "entry",
        vec![kc(&e.constant), kpos(&e.position), na(e.universes)],
    )
}

pub fn ksm(m: &SourceMember) -> S {
    f(
        "sm",
        vec![
            kc(&m.former),
            na(m.num_indices),
            S::L(m.ctors.iter().map(kc).collect()),
        ],
    )
}

pub fn kgroup(g: &SourceGroup) -> S {
    f(
        "g",
        vec![
            na(g.num_params),
            na(g.num_universes),
            S::L(g.members.iter().map(ksm).collect()),
            bo(g.recursive),
        ],
    )
}

pub fn krec(r: &RecursorRecord) -> S {
    let rows = r
        .rules
        .iter()
        .map(|x| f("row", vec![na(x.ctor), na(x.num_fields), vex(&x.rhs)]))
        .collect();
    f("rr", vec![kc(&r.constant), na(r.num_indices), S::L(rows)])
}

pub fn kkind(k: SlotKind) -> S {
    a(match k {
        SlotKind::Definition => "definition",
        SlotKind::TheoremSlot => "theorem",
        SlotKind::OpaqueSlot => "opaque",
        SlotKind::AxiomSlot => "axiom",
        SlotKind::CtorSlot => "ctor",
        SlotKind::RecursorSlot => "recursor",
        SlotKind::QuotMkSlot => "quotMk",
        SlotKind::QuotLiftSlot => "quotLift",
        SlotKind::QuotIndSlot => "quotInd",
        SlotKind::Other => "other",
    })
}

pub fn kpin(p: &StringPin) -> S {
    a(match p {
        StringPin::StringType => "stringType",
        StringPin::OfList => "ofList",
        StringPin::ListNil => "listNil",
        StringPin::ListCons => "listCons",
        StringPin::CharType => "charType",
        StringPin::CharOfNat => "charOfNat",
    })
}

pub fn kqpin(p: &QuotPin) -> S {
    a(match p {
        QuotPin::Mk => "mk",
        QuotPin::Lift => "lift",
        QuotPin::Ind => "ind",
    })
}

pub fn columns_at(g: &Context, c: u64) -> S {
    let e = &g.env;
    f(
        "cols",
        vec![
            kkind(e.kind.at(c)),
            na(e.nat_op_class.at(c)),
            bo(e.eliminator.at(c)),
            bo(e.eager_reduce.at(c)),
            bo(e.nat_address.at(c)),
            op(e.nat_ctor_address.at(c), |b| bo(*b)),
            op(e.bool_ctor_address.at(c), |b| bo(*b)),
            op(e.string_address.at(c), kpin),
            op(e.quot_address.at(c), kqpin),
            vex(&e.slot_type.at(c)),
            bo(e.slot_private.at(c)),
            na(g.decls.universe_count.at(c)),
            bo(g.decls.is_ind.at(c)),
        ],
    )
}

pub fn block_s(p: &vlean_conleche::classes::BlockShape) -> S {
    let mem = |m: &vlean_conleche::classes::MemberShape| {
        f(
            "member",
            vec![cv(&m.cv_t), cv(&m.declared), na(m.n_idx), ctors_s(&m.ctors)],
        )
    };
    let rec = |r: &vlean_conleche::classes::RecShape| {
        f(
            "recshape",
            vec![
                cv(&r.cv_r),
                na(r.r_p),
                na(r.m_i),
                na(r.tgt),
                S::L(r.rules.iter().map(rule).collect()),
                bo(r.is_k),
            ],
        )
    };
    f(
        "block",
        vec![
            S::L(p.members.iter().map(mem).collect()),
            S::L(p.recs.iter().map(rec).collect()),
            na(p.n_p),
            nm(p.elim),
            lv(&p.res_sort),
            bo(p.large),
            bo(p.is_prop),
        ],
    )
}
