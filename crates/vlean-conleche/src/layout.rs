//! The encoding of vlean terms and of the block into con-leche, the source view's records, the
//! stage views, the witness and the stage bundles (`fv/Spec/CoreSoundness/Translation.lean`,
//! `fv/Spec/Rules/Families/NestedSources.lean`, `NestedPublicLayout.lean`,
//! `NestedPublicWalk.lean`, `NestedPublicRelaxedCertificate.lean`).
//!
//! Names: `indexNames.constant c` and the formal `num j` are the mirror names `c` and `j`, and
//! `motiveName` is `MOTIVE`. `valid::validate_vlean` refuses a slot or arity that would reach
//! `MOTIVE` or `ANONYMOUS`, so the encoding stays injective.

use crate::block::{Block, Constant, PublicBlock, SourceGroup, SourceMember};
use crate::classes::{BlockShape, ClassRead, MemberShape, RecShape, TargetMajor};
use crate::context::Context;
use crate::env::ReducibilityHint;
use crate::env::{ConstantInfo, ConstantVal, Env, IndCaps, ProjTable, RecRule, RecRuleFire};
use crate::expr::{self, Expr as CExpr, Literal};
use crate::generator::ClassGen;
use crate::install;
use crate::level::{self as clevel, Level as CLevel};
use crate::positivity::{self, NestCtx};
use crate::vlean::{Expr, Level};
use crate::{add, get, len, Name, Nat, ANONYMOUS, MOTIVE};

// fv/Spec/Rules/Families/NestedSources.lean indexNames (constant)
pub fn constant_name(c: Nat) -> Name {
    c
}

// fv/Spec/Rules/Families/NestedSources.lean formals
pub fn formals(arity: Nat) -> Vec<Name> {
    (0..arity).collect()
}

// fv/Spec/CoreSoundness/Translation.lean level (at declarationNames indexNames ps)
pub fn encode_level(ps: &[Name], u: &Level) -> CLevel {
    match u {
        Level::Zero => CLevel::Zero,
        Level::Param(i) => CLevel::Param(get(ps, *i).copied().unwrap_or(ANONYMOUS)),
        Level::Succ(u) => clevel::succ(encode_level(ps, u)),
        Level::Max(u, v) => clevel::max(encode_level(ps, u), encode_level(ps, v)),
        Level::IMax(u, v) => clevel::imax(encode_level(ps, u), encode_level(ps, v)),
    }
}

// fv/Spec/Rules/Families/NestedSources.lean encode (Translation.lean term at index = id)
pub fn encode(ps: &[Name], e: &Expr) -> CExpr {
    match e {
        Expr::BVar(i) => CExpr::BVar(*i),
        Expr::FVar(i, t) => expr::fvar(*i, encode(ps, t)),
        Expr::Sort(u) => CExpr::Sort(encode_level(ps, u)),
        Expr::Const(c, us) => CExpr::Const(
            constant_name(*c),
            us.iter().map(|u| encode_level(ps, u)).collect(),
        ),
        Expr::App(f, x) => expr::app(encode(ps, f), encode(ps, x)),
        Expr::Lam(a, b) => expr::lam(encode(ps, a), encode(ps, b)),
        Expr::Pi(a, b) => expr::pi(encode(ps, a), encode(ps, b)),
        Expr::LetE(t, v, b) => expr::let_e(encode(ps, t), encode(ps, v), encode(ps, b)),
        Expr::Proj(c, i, t) => expr::proj(constant_name(*c), *i, encode(ps, t)),
        Expr::NatLit(n) => CExpr::Lit(Literal::NatVal(n.clone())),
        Expr::StrLit(s) => CExpr::Lit(Literal::StrVal(s.clone())),
    }
}

/// fv/Spec/Rules/Families/NestedSources.lean SourceEntry
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum SourceEntry {
    TypeOnly(Nat, Nat, Expr),
    Former(SourceGroup, SourceMember),
    /// The group, the member, the constructor, its position and its field count.
    Ctor(SourceGroup, SourceMember, Constant, Nat, Nat),
    /// The slot, the target slot and the sort.
    Alias(Nat, Nat, Level),
    /// The slot, the arity, the type and the body.
    Definition(Nat, Nat, Expr, Expr),
}

impl SourceEntry {
    // fv/Spec/Rules/Families/NestedSources.lean SourceEntry.index
    pub fn index(&self) -> Nat {
        match self {
            SourceEntry::TypeOnly(i, ..)
            | SourceEntry::Alias(i, ..)
            | SourceEntry::Definition(i, ..) => *i,
            SourceEntry::Former(_, m) => m.former.index,
            SourceEntry::Ctor(_, _, c, ..) => c.index,
        }
    }

    // fv/Spec/Rules/Families/NestedSources.lean SourceEntry.arity
    pub fn arity(&self) -> Nat {
        match self {
            SourceEntry::TypeOnly(_, u, _) => *u,
            SourceEntry::Former(g, _) | SourceEntry::Ctor(g, ..) => g.num_universes,
            SourceEntry::Alias(..) => 0,
            SourceEntry::Definition(_, u, ..) => *u,
        }
    }

    // fv/Spec/Rules/Families/NestedSources.lean SourceEntry.type
    pub fn ty(&self) -> Expr {
        match self {
            SourceEntry::TypeOnly(_, _, t) => t.clone(),
            SourceEntry::Former(_, m) => m.former.ty.clone(),
            SourceEntry::Ctor(_, _, c, ..) => c.ty.clone(),
            SourceEntry::Alias(_, _, u) => Expr::Sort(u.clone()),
            SourceEntry::Definition(_, _, t, _) => t.clone(),
        }
    }

    // fv/Spec/Rules/Families/NestedSources.lean SourceEntry.value
    pub fn value(&self) -> ConstantVal {
        let ps = formals(self.arity());
        ConstantVal {
            name: constant_name(self.index()),
            ty: encode(&ps, &self.ty()),
            level_params: ps,
        }
    }

    // fv/Spec/Rules/Families/NestedSources.lean SourceEntry.record
    pub fn record(&self) -> ConstantInfo {
        match self {
            SourceEntry::TypeOnly(..) => ConstantInfo::ThmInfo(self.value()),
            SourceEntry::Former(g, m) => ConstantInfo::IndInfo(
                self.value(),
                IndCaps {
                    all: g
                        .members
                        .iter()
                        .map(|x| constant_name(x.former.index))
                        .collect(),
                    nparams: g.num_params,
                    n_idx: m.num_indices,
                    ctors: m.ctors.iter().map(|x| constant_name(x.index)).collect(),
                    ..IndCaps::default()
                },
            ),
            SourceEntry::Ctor(g, m, _, _, nf) => ConstantInfo::CtorInfo(
                self.value(),
                g.num_params,
                *nf,
                constant_name(m.former.index),
            ),
            SourceEntry::Alias(_, target, _) => ConstantInfo::DefnInfo(
                self.value(),
                CExpr::Const(constant_name(*target), vec![]),
                ReducibilityHint::Abbrev,
            ),
            SourceEntry::Definition(_, arity, _, body) => ConstantInfo::DefnInfo(
                self.value(),
                encode(&formals(*arity), body),
                ReducibilityHint::Abbrev,
            ),
        }
    }
}

/// fv/Spec/Rules/Families/NestedSources.lean Sources: the entries; the three premises on them
/// are checked by `sources::check`.
#[derive(Clone, PartialEq, Eq, Hash, Debug, Default)]
pub struct Sources {
    pub entries: Vec<SourceEntry>,
}

impl Sources {
    // fv/Spec/Rules/Families/NestedSources.lean Sources.environment
    pub fn environment(&self) -> Env {
        Env {
            consts: self.entries.iter().map(SourceEntry::record).collect(),
            tables: vec![],
        }
    }
}

// fv/Spec/Rules/Families/NestedPublicLayout.lean motiveName
pub const MOTIVE_NAME: Name = MOTIVE;

// fv/Spec/Rules/Families/NestedPublicLayout.lean recursorFormals
pub fn recursor_formals(b: &Block) -> Vec<Name> {
    let mut out = if b.large { vec![MOTIVE_NAME] } else { vec![] };
    out.extend(formals(b.num_universes));
    out
}

// fv/Spec/Rules/Families/NestedPublicLayout.lean encodeConstant
pub fn encode_constant(ps: &[Name], c: &Constant) -> ConstantVal {
    ConstantVal {
        name: constant_name(c.index),
        level_params: ps.to_vec(),
        ty: encode(ps, &c.ty),
    }
}

// fv/Spec/Rules/Families/NestedPublicLayout.lean shape
pub fn shape(p: &PublicBlock, s: &CLevel) -> BlockShape {
    let b = &p.original;
    let ps = formals(b.num_universes);
    let rs = recursor_formals(b);
    let pre = p.rec_prefix();
    BlockShape {
        members: b
            .members
            .iter()
            .map(|m| MemberShape {
                cv_t: encode_constant(&ps, &m.former),
                declared: encode_constant(&ps, &m.former),
                n_idx: m.num_indices,
                ctors: m
                    .ctors
                    .iter()
                    .map(|k| (encode_constant(&ps, &k.constant), k.num_fields))
                    .collect(),
            })
            .collect(),
        recs: p
            .recursors()
            .iter()
            .enumerate()
            .map(|(i, r)| RecShape {
                cv_r: encode_constant(&rs, &r.constant),
                r_p: pre,
                m_i: add(pre, r.num_indices),
                tgt: len(i).min(len(b.members.len())),
                rules: r
                    .rules
                    .iter()
                    .map(|row| RecRule {
                        ctor: constant_name(row.ctor),
                        nfields: row.num_fields,
                        fire: RecRuleFire::Plain,
                        rhs: encode(&rs, &row.rhs),
                    })
                    .collect(),
                is_k: false,
            })
            .collect(),
        n_p: b.num_params,
        elim: if b.large { MOTIVE_NAME } else { ANONYMOUS },
        res_sort: s.clone(),
        large: b.large,
        is_prop: clevel::is_equiv(s, &CLevel::Zero) == Some(true),
    }
}

// fv/Spec/Rules/Families/NestedPublicWalk.lean typedEntry
pub fn typed_entry(ps: &[Name], c: &Constant) -> ConstantInfo {
    ConstantInfo::ThmInfo(ConstantVal {
        name: constant_name(c.index),
        level_params: ps.to_vec(),
        ty: encode(ps, &c.ty),
    })
}

// fv/Spec/Rules/Families/NestedPublicWalk.lean extendView
pub fn extend_view(view: &Env, ps: &[Name], cs: &[Constant]) -> Env {
    let mut consts = view.consts.clone();
    consts.extend(cs.iter().map(|c| typed_entry(ps, c)));
    Env {
        consts,
        tables: view.tables.clone(),
    }
}

// fv/Spec/Rules/Families/NestedPublicLayout.lean formerView
pub fn former_view(src: &Sources, p: &PublicBlock) -> Env {
    let cs: Vec<Constant> = p
        .original
        .formers()
        .into_iter()
        .map(|e| e.constant)
        .collect();
    extend_view(&src.environment(), &formals(p.original.num_universes), &cs)
}

// fv/Spec/Rules/Families/NestedPublicLayout.lean ctorView
pub fn ctor_view(src: &Sources, p: &PublicBlock) -> Env {
    let mut es = p.original.formers();
    es.extend(p.original.constructors());
    let cs: Vec<Constant> = es.into_iter().map(|e| e.constant).collect();
    extend_view(&src.environment(), &formals(p.original.num_universes), &cs)
}

// fv/Spec/Rules/Families/NestedPublicLayout.lean mentionsAny
pub fn mentions_any(slots: &[Nat], e: &Expr) -> bool {
    match e {
        Expr::Const(c, _) => slots.contains(c),
        Expr::FVar(_, t) => mentions_any(slots, t),
        Expr::App(a, b) | Expr::Lam(a, b) | Expr::Pi(a, b) => {
            mentions_any(slots, a) || mentions_any(slots, b)
        }
        Expr::LetE(t, v, b) => {
            mentions_any(slots, t) || mentions_any(slots, v) || mentions_any(slots, b)
        }
        Expr::Proj(c, _, t) => slots.contains(c) || mentions_any(slots, t),
        _ => false,
    }
}

// fv/Spec/Rules/Families/NestedPublicLayout.lean piDomainsMention
pub fn pi_domains_mention(slots: &[Nat], e: &Expr) -> bool {
    match e {
        Expr::Pi(a, b) => mentions_any(slots, a) || pi_domains_mention(slots, b),
        _ => false,
    }
}

// fv/Spec/Rules/Families/NestedPublicLayout.lean syntacticRecursive
pub fn syntactic_recursive(b: &Block) -> bool {
    let slots: Vec<Nat> = b.members.iter().map(|m| m.former.index).collect();
    b.members.iter().any(|m| {
        m.ctors
            .iter()
            .any(|c| pi_domains_mention(&slots, &c.constant.ty))
    })
}

// fv/Spec/Rules/Families/NestedPublicLayout.lean leadingParams
pub fn leading_params(np: Nat, mi: Nat) -> Vec<Expr> {
    (0..np)
        .map(|j| Expr::BVar(crate::sub(crate::sub(mi, 1), j)))
        .collect()
}

/// fv/Spec/Rules/Families/NestedPublicLayout.lean Witness and
/// fv/Spec/Rules/Families/NestedPublicRelaxedCertificate.lean RelaxedWitness
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct RelaxedWitness {
    pub sort: CLevel,
    pub params: Vec<CExpr>,
    pub holes: Vec<CExpr>,
    pub read: ClassRead,
    pub classes: Vec<TargetMajor>,
    pub gen: ClassGen,
    pub tables: Vec<ProjTable>,
    pub data: Vec<Vec<CExpr>>,
    pub gtys: Vec<CExpr>,
    pub gens: Vec<Vec<CExpr>>,
}

// fv/Spec/Rules/Families/NestedPublicRelaxedCertificate.lean generatedConsts
pub fn generated_consts(recs: &[RecShape], gtys: &[CExpr]) -> Vec<ConstantVal> {
    recs.iter()
        .zip(gtys)
        .map(|(r, t)| ConstantVal {
            ty: t.clone(),
            ..r.cv_r.clone()
        })
        .collect()
}

// fv/Spec/Rules/Families/NestedPublicRelaxedCertificate.lean generatedView
pub fn generated_view(base: &Env, cvs: &[ConstantVal]) -> Env {
    let mut consts = base.consts.clone();
    consts.extend(cvs.iter().cloned().map(ConstantInfo::ThmInfo));
    Env {
        consts,
        tables: base.tables.clone(),
    }
}

/// fv/Spec/Rules/Families/NestedPublicRelaxedCertificate.lean StageBundle
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct StageBundle {
    pub stage: Context,
    pub formals: Vec<Name>,
    pub view: Env,
}

/// The six bundles of the certificate, which `bundles` computes once.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum BundleId {
    Before,
    Former,
    CtorRow,
    CtorRec,
    Rules,
    Stream,
}

// fv/Spec/Rules/Families/NestedPublicRelaxedCertificate.lean beforeBundle
pub fn before_bundle(before: &Context, src: &Sources, p: &PublicBlock) -> StageBundle {
    StageBundle {
        stage: before.clone(),
        formals: formals(p.original.num_universes),
        view: src.environment(),
    }
}

// fv/Spec/Rules/Families/NestedPublicRelaxedCertificate.lean formerBundle
pub fn former_bundle(
    before: &Context,
    roles: crate::block::Roles,
    src: &Sources,
    p: &PublicBlock,
) -> StageBundle {
    StageBundle {
        stage: crate::context::former_stage(before, p, roles),
        formals: formals(p.original.num_universes),
        view: former_view(src, p),
    }
}

// fv/Spec/Rules/Families/NestedPublicRelaxedCertificate.lean ctorRowBundle
pub fn ctor_row_bundle(
    before: &Context,
    roles: crate::block::Roles,
    src: &Sources,
    p: &PublicBlock,
) -> StageBundle {
    StageBundle {
        stage: crate::context::ctor_stage(before, p, roles),
        formals: formals(p.original.num_universes),
        view: ctor_view(src, p),
    }
}

// fv/Spec/Rules/Families/NestedPublicRelaxedCertificate.lean ctorRecBundle
pub fn ctor_rec_bundle(
    before: &Context,
    roles: crate::block::Roles,
    src: &Sources,
    p: &PublicBlock,
) -> StageBundle {
    StageBundle {
        stage: crate::context::ctor_stage(before, p, roles),
        formals: recursor_formals(&p.original),
        view: ctor_view(src, p),
    }
}

// fv/Spec/Rules/Families/NestedPublicRelaxedCertificate.lean rulesBundle (= streamBundle)
pub fn rules_bundle(
    before: &Context,
    roles: crate::block::Roles,
    src: &Sources,
    p: &PublicBlock,
    w: &RelaxedWitness,
) -> StageBundle {
    StageBundle {
        stage: crate::context::rule_stage(before, p, roles),
        formals: recursor_formals(&p.original),
        view: generated_view(
            &ctor_view(src, p),
            &generated_consts(&shape(p, &w.sort).recs, &w.gtys),
        ),
    }
}

// fv/Spec/Rules/Families/NestedPublicRelaxedCertificate.lean relaxedCtx
pub fn relaxed_ctx(src: &Sources, p: &PublicBlock, w: &RelaxedWitness) -> NestCtx {
    let env = src.environment();
    install::block_shape_nest_ctx(&shape(p, &w.sort), &w.params, positivity::env_find(&env))
}
