//! The emission context: the certificate being emitted, its key, its bundles, the translation of
//! its terms into store ids, and the rows and assumed facts emitted so far.
//!
//! **Term representation (`docs/nested-public/contract.md` §0).** A con-leche term judged at a
//! stage names its universe parameters by the block's formals: `MOTIVE` and the positions `j < nu`.
//! The circuit stores it in the A2 representation, where a name is its position in
//! `recursorFormals`: `motive ↦ param 0`, `j ↦ param (j + L)` ([`Cx::e`], [`Cx::l`]). A view
//! entry's term is stored **raw**: a name is its position in the entry's own `levelParams`
//! ([`Cx::e_in`], [`Cx::raw`]). Constants and projection structures are slots ([`Sink::slot`]);
//! fvars carry their annotation.

use std::collections::HashSet;
use std::rc::Rc;

use vlean_cert as c;
use vlean_conleche::block::PublicBlock;
use vlean_conleche::context::Context;
use vlean_conleche::env::{ConstantInfo, Env};
use vlean_conleche::expr::{Expr, Literal};
use vlean_conleche::layout::{self, StageBundle};
use vlean_conleche::level::Level;
use vlean_conleche::vlean::{Expr as VExpr, Level as VLevel};
use vlean_conleche::Name;

use super::roots::Root;
use super::sink::{Id, Sink, SourceBlock};
use crate::nested_public::Produced;

/// A bundle `b` of `docs/nested-public/contract.md` §0 "Bundles": 0 before, 1 former, 2 ctorRow, 3
/// ctorRec, 4 rules.
pub type B = u64;

/// `stage(b)`, equal to `view(b)`.
pub fn stage(b: B) -> u64 {
    [0, 1, 2, 2, 3][b as usize]
}

/// `ps(b)`: 0 for `formals nu`, 1 for `recursorFormals`.
pub fn ps(b: B) -> u64 {
    [0, 0, 0, 1, 1][b as usize]
}

/// The emission state of one certificate.
pub struct Cx<'a> {
    sink: &'a mut dyn Sink,
    /// The certificate and its inputs.
    pub x: &'a Produced,
    /// `K = (block, first)`.
    pub key: [Id; 2],
    /// The admission rank of the block (the seal row's `q`).
    pub q: u64,
    /// The five bundles, by `b`.
    pub bundles: Vec<StageBundle>,
    /// The block's shape at the witness's sort (`layout::shape`), computed once: it encodes every
    /// type and rule of the block, and the emitters read it at nearly every row.
    shape: Rc<vlean_conleche::classes::BlockShape>,
    /// `recursorFormals`: the A2 position of each universe name.
    a2: Vec<Name>,
    /// The judgment checks of the certificate (see [`super::roots`]).
    pub roots: Rc<Vec<Root>>,
    /// Whether the seal's rows are emitted (its family is among the roots), so that its facts
    /// (`NpAnchor`) are derived rather than stated.
    pub sealed: bool,
    rows: HashSet<String>,
    /// Translations of shared subterms: the id of the subterm at an `Rc` address under the
    /// universe names whose fingerprint is the second key. A weak reference is kept, so that the
    /// address is not reused for another term while the entry lives, yet a term no longer used
    /// elsewhere is still freed. Without it, every row re-translated its terms node by node, which
    /// made the emission quadratic in the size of the block's terms.
    terms: std::collections::HashMap<(usize, u64), (std::rc::Weak<Expr>, Id)>,
    /// The number of entries of `terms` whose term was alive at its last pruning: the entries of
    /// freed terms (most are opened bodies, used once) are dropped whenever the table doubles.
    live_terms: usize,
    /// The result of each fact already derived (a judgment's height, a list relation's output), by
    /// the fact's name and arguments: an emitter that returns one derives its fact once and returns
    /// that result afterwards, rather than walking its derivation again.
    results: std::collections::HashMap<(&'static str, Vec<u64>), u64>,
    assumed: Vec<(&'static str, Vec<Id>)>,
    assumed_set: HashSet<(&'static str, Vec<Id>)>,
    derived: HashSet<(&'static str, Vec<Id>)>,
}

impl<'a> Cx<'a> {
    /// The context of `x`, admitted from rank `first` to rank `q`.
    pub fn new(sink: &'a mut dyn Sink, x: &'a Produced, first: u64, q: u64) -> Cx<'a> {
        let roles = &vlean_conleche::context::no_roles;
        let (before, src, p) = (&x.before, &x.src, &x.p);
        let bundles = vec![
            layout::before_bundle(before, src, p),
            layout::former_bundle(before, roles, src, p),
            layout::ctor_row_bundle(before, roles, src, p),
            layout::ctor_rec_bundle(before, roles, src, p),
            layout::rules_bundle(before, roles, src, p, &x.w),
        ];
        let a2 = layout::recursor_formals(&p.original);
        let mut cx = Cx {
            sink,
            x,
            key: [0, first],
            q,
            bundles,
            shape: Rc::new(layout::shape(p, &x.w.sort)),
            a2,
            roots: Rc::new(vec![]),
            sealed: false,
            rows: HashSet::new(),
            terms: std::collections::HashMap::new(),
            live_terms: 0,
            results: std::collections::HashMap::new(),
            assumed: vec![],
            assumed_set: HashSet::new(),
            derived: HashSet::new(),
        };
        let nil = cx.la(&[]);
        let consts: Vec<Id> = p
            .original
            .members
            .iter()
            .map(|m| {
                let slot = cx.slot(m.former.index);
                cx.node(c::ExprNode::Const { slot, levels: nil })
            })
            .collect();
        cx.key[0] = cx.ea(&consts);
        cx.roots = Rc::new(super::roots::roots(x, &cx.bundles));
        cx
    }

    /// The block of the certificate.
    pub fn p(&self) -> &PublicBlock {
        &self.x.p
    }

    /// `recursorFormals`: a judged term's universe name is its position here (A2).
    pub fn a2(&self) -> &[Name] {
        &self.a2
    }

    /// Run `f` with [`Cx::e`]/[`Cx::l`] translating universe names by their positions in `ps`
    /// rather than in `recursorFormals`: a function of another family that takes judged terms,
    /// applied to a view entry's raw term over its own `ps` (structural relations do not depend on
    /// the representation).
    pub fn raw_in<R>(&mut self, ps: &[Name], f: impl FnOnce(&mut Self) -> R) -> R {
        let a2 = std::mem::replace(&mut self.a2, ps.to_vec());
        let r = f(self);
        self.a2 = a2;
        r
    }

    /// `L`: 1 for a large eliminator, else 0.
    pub fn large(&self) -> u64 {
        u64::from(self.x.p.original.large)
    }

    /// The view at level `v` (0 S0, 1 F1, 2 C2, 3 G3).
    pub fn view(&self, v: u64) -> &Env {
        &self.bundles[[0, 1, 2, 4][v as usize]].view
    }

    /// The stage context `s` (0 before, 1 former, 2 ctor, 3 rule).
    pub fn stage_ctx(&self, s: u64) -> &Context {
        &self.bundles[[0, 1, 2, 4][s as usize]].stage
    }

    /// The lowest view level at which `c` resolves, with its entry: the view family's `lvl` of
    /// the entry a reader at a higher view reads.
    pub fn entry(&self, c: Name) -> (u64, ConstantInfo) {
        (0..4)
            .find_map(|v| Some((v, self.view(v).find(c)?)))
            .unwrap_or_else(|| panic!("the constant {c} is in no view"))
    }

    /// The block's shape at the witness's sort (`layout::shape`).
    pub fn shape(&self) -> Rc<vlean_conleche::classes::BlockShape> {
        self.shape.clone()
    }

    // Rows and facts.

    /// Add an unranked row once.
    pub fn row(&mut self, rule: &str, fields: &[(&str, u64)]) {
        let key = format!("{rule}{fields:?}");
        if self.rows.insert(key) {
            self.sink.row(rule, fields, None);
        }
    }

    /// Add an unranked row whose first fields are the key `block`, `first`.
    pub fn keyed(&mut self, rule: &str, fields: &[(&str, u64)]) {
        let mut all = vec![("block", self.key[0]), ("first", self.key[1])];
        all.extend_from_slice(fields);
        self.row(rule, &all);
    }

    /// Add a ranked row once.
    pub fn ranked(&mut self, rule: &str, rank: u64, fields: &[(&str, u64)]) {
        let key = format!("{rule}@{rank}{fields:?}");
        if self.rows.insert(key) {
            self.sink.row(rule, fields, Some(rank));
        }
    }

    /// Add a row with digest fields once, ranked when `rank` is `Some`.
    pub fn row_with(
        &mut self,
        rule: &str,
        fields: &[(&str, u64)],
        digests: &[(&str, c::Field)],
        rank: Option<u64>,
    ) {
        let key = format!("{rule}@{rank:?}{fields:?}{digests:?}");
        if self.rows.insert(key) {
            self.sink.row_with(rule, fields, digests, rank);
        }
    }

    /// The rank of the ranked facts of `slot` (0 for an import).
    pub fn rank(&mut self, slot: Id) -> u64 {
        self.sink.rank(slot)
    }

    /// The kind of `slot`'s record.
    pub fn kind(&mut self, slot: Id) -> vlean_cert::SlotKind {
        self.sink.kind(slot)
    }

    /// The opening of the imported block of the constant `name`.
    pub fn source_block(&mut self, name: Name) -> SourceBlock {
        self.sink.source_block(name)
    }

    /// State the fact `bus(values…)` (contract field order, the key included) without emitting the
    /// rows that derive it; [`Cx::assumed`] returns these facts.
    pub fn assume(&mut self, bus: &'static str, values: &[Id]) {
        if self.assumed_set.insert((bus, values.to_vec())) {
            self.assumed.push((bus, values.to_vec()));
        }
    }

    /// Whether the fact of `bus` at the arguments `args` is met here for the first time: an
    /// emitter whose rows recurse over terms derives each fact once and skips it afterwards.
    pub fn first(&mut self, bus: &'static str, args: &[Id]) -> bool {
        self.derived.insert((bus, args.to_vec()))
    }

    /// The result of the fact `fact(args…)` if it was derived, or derive it with `derive`.
    pub fn memo(
        &mut self,
        fact: &'static str,
        args: Vec<u64>,
        derive: impl FnOnce(&mut Self) -> u64,
    ) -> u64 {
        if let Some(h) = self.results.get(&(fact, args.clone())) {
            return *h;
        }
        let h = derive(self);
        self.results.insert((fact, args), h);
        h
    }

    /// The facts stated by [`Cx::assume`], in order.
    pub fn assumed(&self) -> &[(&'static str, Vec<Id>)] {
        &self.assumed
    }

    /// The sink, read-only: its certificate and the slots' addresses (the seal's digests).
    pub fn sink(&self) -> &dyn Sink {
        &*self.sink
    }

    /// The axiom set of the union of the sets `ids`.
    pub fn axiom_union(&mut self, ids: &[Id]) -> Id {
        self.sink.axiom_union(ids)
    }

    // Store nodes.

    pub fn node(&mut self, node: c::ExprNode) -> Id {
        self.sink.expr(node)
    }

    pub fn level_node(&mut self, node: c::LevelNode) -> Id {
        self.sink.level(node)
    }

    pub fn slot(&mut self, name: Name) -> Id {
        self.sink.slot(name)
    }

    /// The expression array `[xs…]`.
    pub fn ea(&mut self, xs: &[Id]) -> Id {
        self.sink.expr_array(xs)
    }

    /// Extend a stored prefix without re-interning all of its entries.
    pub fn snoc(&mut self, prefix: Id, entry: Id) -> Id {
        self.sink.expr_snoc(prefix, entry)
    }

    /// The level array `[xs…]`.
    pub fn la(&mut self, xs: &[Id]) -> Id {
        self.sink.level_array(xs)
    }

    pub fn param(&mut self, index: u64) -> Id {
        self.level_node(c::LevelNode::Param { index })
    }

    pub fn sort(&mut self, level: Id) -> Id {
        self.node(c::ExprNode::Sort { level })
    }

    pub fn fvar(&mut self, level: u64, ty: Id) -> Id {
        self.node(c::ExprNode::Fvar { level, ty })
    }

    pub fn cnst(&mut self, slot: Id, levels: Id) -> Id {
        self.node(c::ExprNode::Const { slot, levels })
    }

    pub fn app(&mut self, function: Id, argument: Id) -> Id {
        self.node(c::ExprNode::App { function, argument })
    }

    // Translation.

    /// A judged term (A2).
    pub fn e(&mut self, e: &Expr) -> Id {
        let ps = self.a2.clone();
        self.e_in(e, &ps)
    }

    /// A judged level (A2).
    pub fn l(&mut self, l: &Level) -> Id {
        let ps = self.a2.clone();
        self.l_in(l, &ps)
    }

    /// Judged terms as an expression array (A2).
    pub fn es(&mut self, xs: &[Expr]) -> Id {
        let ids: Vec<Id> = xs.iter().map(|x| self.e(x)).collect();
        self.ea(&ids)
    }

    /// Judged levels as a level array (A2).
    pub fn ls(&mut self, xs: &[Level]) -> Id {
        let ids: Vec<Id> = xs.iter().map(|x| self.l(x)).collect();
        self.la(&ids)
    }

    /// A con-leche level whose universe names are positions in `ps`.
    pub fn l_in(&mut self, l: &Level, ps: &[Name]) -> Id {
        let node = match l {
            Level::Zero => c::LevelNode::Zero,
            Level::Succ(a) => c::LevelNode::Succ {
                level: self.l_in(a, ps),
            },
            Level::Max(a, b) => c::LevelNode::Max {
                left: self.l_in(a, ps),
                right: self.l_in(b, ps),
            },
            Level::IMax(a, b) => c::LevelNode::Imax {
                left: self.l_in(a, ps),
                right: self.l_in(b, ps),
            },
            Level::Param(n) => c::LevelNode::Param {
                index: ps
                    .iter()
                    .position(|x| x == n)
                    .unwrap_or_else(|| panic!("the universe name {n} is not in {ps:?}"))
                    as u64,
            },
        };
        self.level_node(node)
    }

    /// A con-leche term whose universe names are positions in `ps`.
    pub fn e_in(&mut self, e: &Expr, ps: &[Name]) -> Id {
        let fp = {
            use std::hash::{Hash, Hasher};
            let mut h = std::collections::hash_map::DefaultHasher::new();
            ps.hash(&mut h);
            h.finish()
        };
        self.e_node(e, ps, fp)
    }

    /// [`Cx::e_in`] of the shared subterm `e`, translated once per universe names.
    fn e_rc(&mut self, e: &Rc<Expr>, ps: &[Name], fp: u64) -> Id {
        let key = (Rc::as_ptr(e) as usize, fp);
        if let Some((_, id)) = self.terms.get(&key) {
            // The entry's weak reference keeps the address from being reused, so the term at it
            // is the one translated.
            return *id;
        }
        let id = self.e_node(e, ps, fp);
        self.terms.insert(key, (Rc::downgrade(e), id));
        if self.terms.len() > 2 * self.live_terms.max(1 << 16) {
            self.terms.retain(|_, (w, _)| w.strong_count() > 0);
            self.live_terms = self.terms.len();
        }
        id
    }

    fn e_node(&mut self, e: &Expr, ps: &[Name], fp: u64) -> Id {
        let node = match e {
            Expr::BVar(i) => c::ExprNode::Bvar { index: *i },
            Expr::FVar(i, ty) => c::ExprNode::Fvar {
                level: *i,
                ty: self.e_rc(ty, ps, fp),
            },
            Expr::Sort(u) => c::ExprNode::Sort {
                level: self.l_in(u, ps),
            },
            Expr::Const(n, us) => {
                let us: Vec<Id> = us.iter().map(|u| self.l_in(u, ps)).collect();
                c::ExprNode::Const {
                    slot: self.slot(*n),
                    levels: self.la(&us),
                }
            }
            Expr::App(f, a) => c::ExprNode::App {
                function: self.e_rc(f, ps, fp),
                argument: self.e_rc(a, ps, fp),
            },
            Expr::Lam(a, b) => c::ExprNode::Lam {
                domain: self.e_rc(a, ps, fp),
                body: self.e_rc(b, ps, fp),
            },
            Expr::ForallE(a, b) => c::ExprNode::Pi {
                domain: self.e_rc(a, ps, fp),
                body: self.e_rc(b, ps, fp),
            },
            Expr::LetE(t, v, b) => c::ExprNode::Let {
                ty: self.e_rc(t, ps, fp),
                value: self.e_rc(v, ps, fp),
                body: self.e_rc(b, ps, fp),
            },
            Expr::Lit(Literal::NatVal(n)) => c::ExprNode::Nat {
                digits: nat_digits(n.limbs()),
            },
            Expr::Lit(Literal::StrVal(s)) => c::ExprNode::Str { value: s.clone() },
            Expr::Proj(n, i, t) => c::ExprNode::Proj {
                structure: self.slot(*n),
                index: *i,
                target: self.e_rc(t, ps, fp),
            },
        };
        self.node(node)
    }

    /// The raw (positional) level of a vlean term.
    pub fn raw_l(&mut self, l: &VLevel) -> Id {
        let node = match l {
            VLevel::Zero => c::LevelNode::Zero,
            VLevel::Param(i) => c::LevelNode::Param { index: *i },
            VLevel::Succ(a) => c::LevelNode::Succ {
                level: self.raw_l(a),
            },
            VLevel::Max(a, b) => c::LevelNode::Max {
                left: self.raw_l(a),
                right: self.raw_l(b),
            },
            VLevel::IMax(a, b) => c::LevelNode::Imax {
                left: self.raw_l(a),
                right: self.raw_l(b),
            },
        };
        self.level_node(node)
    }

    /// A raw vlean term (`fv/Spec/Rules/Term.lean`): parameters by position, constants by slot.
    pub fn raw(&mut self, e: &VExpr) -> Id {
        let node = match e {
            VExpr::BVar(i) => c::ExprNode::Bvar { index: *i },
            VExpr::FVar(i, ty) => c::ExprNode::Fvar {
                level: *i,
                ty: self.raw(ty),
            },
            VExpr::Sort(u) => c::ExprNode::Sort {
                level: self.raw_l(u),
            },
            VExpr::Const(n, us) => {
                let us: Vec<Id> = us.iter().map(|u| self.raw_l(u)).collect();
                c::ExprNode::Const {
                    slot: self.slot(*n),
                    levels: self.la(&us),
                }
            }
            VExpr::App(f, a) => c::ExprNode::App {
                function: self.raw(f),
                argument: self.raw(a),
            },
            VExpr::Lam(a, b) => c::ExprNode::Lam {
                domain: self.raw(a),
                body: self.raw(b),
            },
            VExpr::Pi(a, b) => c::ExprNode::Pi {
                domain: self.raw(a),
                body: self.raw(b),
            },
            VExpr::LetE(t, v, b) => c::ExprNode::Let {
                ty: self.raw(t),
                value: self.raw(v),
                body: self.raw(b),
            },
            VExpr::Proj(n, i, t) => c::ExprNode::Proj {
                structure: self.slot(*n),
                index: *i,
                target: self.raw(t),
            },
            VExpr::NatLit(n) => c::ExprNode::Nat {
                digits: nat_digits(n.limbs()),
            },
            VExpr::StrLit(s) => c::ExprNode::Str { value: s.clone() },
        };
        self.node(node)
    }

    /// The raw term of a view entry's `type`: its universe names are its `levelParams`.
    pub fn entry_type(&mut self, ci: &ConstantInfo) -> Id {
        let cv = ci.to_constant_val().clone();
        self.e_in(&cv.ty, &cv.level_params)
    }
}

/// The certificate's natural digits (base `2^NAT_BASE_BITS`, little endian, no trailing zero) of
/// the 32-bit limbs `limbs`.
pub fn nat_digits(limbs: &[u32]) -> Vec<u32> {
    let bytes: Vec<u8> = limbs.iter().flat_map(|l| l.to_le_bytes()).collect();
    let mut digits: Vec<u32> = bytes
        .chunks(3)
        .map(|b| {
            b.iter()
                .enumerate()
                .fold(0, |w, (i, b)| w | u32::from(*b) << (8 * i))
        })
        .collect();
    while digits.last() == Some(&0) {
        digits.pop();
    }
    digits
}
