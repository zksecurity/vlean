//! Port of `kernel/type_checker.cpp`, with the reduction helpers of `inductive.h`,
//! `inductive.cpp` (`mk_nullary_cnstr`, `expand_eta_struct`, `nat_lit_to_constructor`,
//! `string_lit_to_constructor`, `is_non_rec_structure`), and `quot.h` (`quot_reduce_rec`), and
//! the declaration checks of `environment.cpp` (`add_axiom`, `add_definition`, `add_theorem`,
//! `add_opaque`). Function names in comments are the C++ originals.

use std::{collections::HashMap, sync::Arc};

use num_bigint::BigUint;
use num_integer::Integer;
use num_traits::{ToPrimitive, Zero};
use rustc_hash::{FxHashMap, FxHashSet};

use crate::{
    env::{compare_hints, ConstInfo, ConstKind, Env, QuotKind, RecRule},
    expr::{ExprNode, E, N},
    level::{LevelNode, L, ZERO},
};

#[derive(Debug, Clone)]
pub struct KernelError(pub String, ErrorKind, Refusal);

/// The certificate step an error refuses. Independent of `ErrorKind`: a tagged mismatch can
/// still backtrack.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refusal {
    NatOperation(&'static str),
    NatSuccLiteral,
    TheoremUnfolding,
    StructureEtaMajorMismatch,
    Other,
}
impl Refusal {
    pub fn label(self) -> &'static str {
        match self {
            Self::NatOperation(op) => op,
            Self::NatSuccLiteral => "Nat.succ",
            Self::TheoremUnfolding => "theorem-unfolding",
            Self::StructureEtaMajorMismatch => "structure-eta-major-mismatch",
            Self::Other => "other",
        }
    }
    pub fn uncovered(self) -> bool {
        !matches!(
            self,
            Self::Other
                | Self::StructureEtaMajorMismatch
                | Self::NatOperation(_)
                | Self::NatSuccLiteral
        )
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ErrorKind {
    Operational,
    NotApplicable,
    /// Unwind to the outermost speculative application comparison. Nested
    /// alternatives must propagate this just as they do operational errors.
    StopCongruence,
}
impl KernelError {
    pub(crate) fn stop_congruence(mut self) -> Self {
        debug_assert!(self.is_not_applicable());
        self.1 = ErrorKind::StopCongruence;
        self
    }

    pub(crate) fn stops_congruence(&self) -> bool {
        self.1 == ErrorKind::StopCongruence
    }

    pub fn operational(message: String) -> Self {
        Self(message, ErrorKind::Operational, Refusal::Other)
    }
    pub fn refusal(&self) -> Refusal {
        self.2
    }
    pub(crate) fn with_refusal(mut self, cause: Refusal) -> Self {
        self.2 = cause;
        self
    }
    /// A reconstruction rule does not apply or cannot be represented; try an alternative.
    pub(crate) fn not_applicable(message: impl Into<String>) -> Self {
        Self(message.into(), ErrorKind::NotApplicable, Refusal::Other)
    }
    pub(crate) fn is_not_applicable(&self) -> bool {
        self.1 == ErrorKind::NotApplicable
    }
}
impl std::fmt::Display for KernelError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.0)
    }
}
impl std::error::Error for KernelError {}

pub type R<T> = Result<T, KernelError>;

fn err<T>(m: impl Into<String>) -> R<T> {
    Err(KernelError::operational(m.into()))
}

/// `LEAN_NAT_MAX_SIZE` default: 128 MB.
const NAT_MAX_BYTES: u64 = vlean_hash::NAT_MAX_WORDS as u64 * 8;

fn nat_size_in_bytes(n: &BigUint) -> u64 {
    8 * n.bits().div_ceil(64).max(1)
}

/// Options that deliberately deviate from the official kernel.
#[derive(Clone, Copy, Debug)]
pub struct Options {
    /// The official kernel unfolds theorems (`has_value`); vlean treats them as opaque.
    pub unfold_theorems: bool,
}

impl Default for Options {
    fn default() -> Self {
        Self {
            unfold_theorems: true,
        }
    }
}

#[derive(Clone, Debug, Default)]
pub struct Stats {
    pub counts: HashMap<&'static str, u64>,
    pub theorem_unfolds: u64,
    pub unfolded_constants: std::collections::BTreeSet<N>,
}

impl Stats {
    pub fn bump(&mut self, k: &'static str) {
        #[cfg(feature = "recorder-metrics")]
        crate::emission::metrics::update(|m| m.native_events += 1);
        crate::fragment::observe_kernel_step(k);
        *self.counts.entry(k).or_default() += 1;
    }
}

pub struct TypeChecker<'a> {
    pub env: &'a mut Env,
    pub opts: Options,
    pub stats: Stats,
    recording: Option<crate::emission::Recording>,
    lparams: Option<Vec<N>>,
    infer_cache: [FxHashMap<E, E>; 2],
    whnf_core_cache: FxHashMap<E, E>,
    whnf_cache: FxHashMap<E, E>,
    unfold_cache: FxHashMap<E, E>,
    success: FxHashSet<(E, E)>,
    failure: FxHashSet<(E, E)>,
    // Only active inside a single reconstruction query, never for native admission.
    failed_subcomparisons: Option<FxHashSet<(E, E, bool)>>,
    /// Variables opened by `is_def_eq_binding`, by type, in creation order.
    binder_fvars: FxHashMap<E, Vec<E>>,
    /// Memo of `fvar_support`.
    fvar_supports: FxHashMap<E, Arc<[u32]>>,
    eager_reduce: bool,
    // Only the reconstruction oracle for one simple admission enables these caches.
    // Its declaration environment, parameter scope and arena handles are fixed.
    pub(crate) stuck_reductions: Option<FxHashMap<(E, crate::emission::Reduction), Refusal>>,
    pub(crate) refused_arguments: Option<FxHashSet<(E, E, bool)>>,
}

#[derive(PartialEq, Eq, Clone, Copy)]
enum LBool {
    True,
    False,
    Undef,
}

fn lb(b: bool) -> LBool {
    if b {
        LBool::True
    } else {
        LBool::False
    }
}

/// Union of two sorted identifier lists, sharing an argument that already contains the other.
fn merge_supports(a: Arc<[u32]>, b: Arc<[u32]>) -> Arc<[u32]> {
    let contains = |x: &[u32], y: &[u32]| y.iter().all(|id| x.binary_search(id).is_ok());
    if Arc::ptr_eq(&a, &b) || contains(&a, &b) {
        return a;
    }
    if contains(&b, &a) {
        return b;
    }
    let mut union = [&a[..], &b[..]].concat();
    union.sort_unstable();
    union.dedup();
    union.into()
}

enum ReductionStatus {
    Continue,
    DefUnknown,
    DefEqual,
    DefDiff,
}

impl<'a> TypeChecker<'a> {
    pub fn new(env: &'a mut Env, opts: Options) -> Self {
        Self {
            env,
            opts,
            stats: Stats::default(),
            recording: None,
            lparams: None,
            infer_cache: [FxHashMap::default(), FxHashMap::default()],
            whnf_core_cache: FxHashMap::default(),
            whnf_cache: FxHashMap::default(),
            unfold_cache: FxHashMap::default(),
            success: FxHashSet::default(),
            failure: FxHashSet::default(),
            failed_subcomparisons: None,
            binder_fvars: FxHashMap::default(),
            fvar_supports: FxHashMap::default(),
            eager_reduce: false,
            stuck_reductions: None,
            refused_arguments: None,
        }
    }

    pub(crate) fn cached_stuck_reduction(
        &self,
        subject: E,
        mode: impl Into<crate::emission::Reduction>,
        scope: &[N],
    ) -> Option<Refusal> {
        let cache = self.stuck_reductions.as_ref()?;
        debug_assert_eq!(scope, self.lparams.as_deref().unwrap_or_default());
        cache.get(&(subject, mode.into())).copied()
    }

    /// A checker that also records catalogue rules; its decisions are those of `new`.
    pub fn new_recording(env: &'a mut Env, opts: Options) -> Self {
        Self::with_recording(env, opts, crate::emission::Recording::new())
    }

    pub(crate) fn with_recording(
        env: &'a mut Env,
        opts: Options,
        recording: crate::emission::Recording,
    ) -> Self {
        let mut tc = Self::new(env, opts);
        tc.recording = Some(recording);
        tc
    }

    pub fn recording(&self) -> Option<&crate::emission::Recording> {
        self.recording.as_ref()
    }

    /// Register a free variable created outside the recording path. Dependencies
    /// in its carried type must be registered first; the level is never guessed.
    pub fn register_recording_fvar(&mut self, e: E, level: u64) -> R<()> {
        if self.recording.is_none() {
            return err("free-variable registration requires recording");
        }
        let scope =
            crate::emission::Recording::operation_scope(self, &[e], &[], self.lparams.as_deref())?;
        self.record(|r, tc| {
            r.set_scope(scope);
            r.register_fvar(tc, e, level)
        })
    }

    /// Move out declaration-local rows before the caller rolls back the kernel arena.
    pub fn take_recording(&mut self) -> Option<crate::emission::Recording> {
        self.recording.take()
    }

    fn record<T>(
        &mut self,
        f: impl FnOnce(&mut crate::emission::Recording, &mut Self) -> R<T>,
    ) -> R<T> {
        let mut recorder = self.recording.take().expect("recording enabled");
        let result = recorder.attempt(|r| f(r, self));
        self.recording = Some(recorder);
        result
    }

    /// Run reconstruction sub-decisions without changing the deciding port's
    /// caches, counters, parameter scope, or eager-reduction setting.
    pub(crate) fn oracle<T>(&mut self, f: impl FnOnce(&mut TypeChecker<'_>) -> R<T>) -> R<T> {
        let mut oracle = TypeChecker::new(self.env, self.opts);
        oracle.lparams = self.lparams.clone();
        oracle.eager_reduce = self.eager_reduce;
        f(&mut oracle)
    }

    // Keep recording enabled while higher-level helpers execute their nested
    // hooks. Kernel arenas/caches survive; only witness state is transactional.
    fn recording_transaction<T>(
        &mut self,
        f: impl FnOnce(&mut Self) -> R<T>,
        keep: impl FnOnce(&T) -> bool,
    ) -> R<T> {
        let cp = self.recording.as_mut().map(|r| r.checkpoint());
        let result = f(self);
        if let Some(cp) = cp {
            let r = self.recording.as_mut().expect("recording remains enabled");
            if result.as_ref().is_ok_and(keep) {
                r.commit(cp);
            } else {
                r.rollback(cp);
            }
        }
        result
    }

    fn record_scoped_bool(
        &mut self,
        exprs: &[E],
        levels: &[L],
        f: impl FnOnce(&mut crate::emission::Recording, &mut Self) -> R<bool>,
    ) -> R<bool> {
        self.recording_transaction(|tc| tc.record_scoped(exprs, levels, f), |yes| *yes)
    }

    fn record_scoped<T>(
        &mut self,
        exprs: &[E],
        levels: &[L],
        f: impl FnOnce(&mut crate::emission::Recording, &mut Self) -> R<T>,
    ) -> R<T> {
        let scope = crate::emission::Recording::operation_scope(
            self,
            exprs,
            levels,
            self.lparams.as_deref(),
        )?;
        self.record(|r, tc| {
            r.set_scope(scope);
            for &e in exprs {
                r.fvb(tc, e)?;
            }
            let start = r.scope_mark();
            let result = r.with_judgments(|r| f(r, tc))?;
            r.validate_scopes(tc, start)?;
            Ok(result)
        })
    }

    /// The pinned kernel's comparison decides success; successful comparisons also record
    /// the kernel's derivation of it (normal forms and `is_geq` branches).
    pub fn is_level_geq(&mut self, a: L, b: L) -> R<bool> {
        let order = self.lparams.clone().unwrap_or_default();
        let yes = self.env.store.levels.is_geq(a, b, &order);
        if yes && self.recording.is_some() {
            self.record_scoped(&[], &[a, b], |r, tc| r.level_leq(tc, b, a).map(|_| ()))?;
        }
        Ok(yes)
    }

    pub fn is_level_equivalent(&mut self, a: L, b: L) -> R<bool> {
        let order = self.lparams.clone().unwrap_or_default();
        let yes = self.env.store.levels.is_equivalent(a, b, &order);
        if yes && self.recording.is_some() {
            self.record_scoped(&[], &[a, b], |r, tc| r.level_eq(tc, a, b).map(|_| ()))?;
        }
        Ok(yes)
    }

    fn node(&self, e: E) -> ExprNode {
        self.env.store.node(e)
    }
    fn st(&mut self) -> &mut crate::expr::Store {
        &mut self.env.store
    }
    pub(crate) fn is_const_named(&self, e: E, n: Option<N>) -> bool {
        matches!(self.node(e), ExprNode::Const(c, _) if Some(c) == n)
    }
    fn const_info(&self, n: N) -> R<ConstInfo> {
        match self.env.get(n) {
            Some(c) => Ok(c.clone()),
            None => err(format!("unknown constant '{}'", self.env.name_string(n))),
        }
    }

    /// `ensure_sort_core`
    pub fn ensure_sort(&mut self, e: E) -> R<E> {
        self.recording_transaction(|tc| tc.ensure_sort_recorded(e), |_| true)
    }

    fn ensure_sort_recorded(&mut self, e: E) -> R<E> {
        if matches!(self.node(e), ExprNode::Sort(_)) {
            return Ok(e);
        }
        let n = self.whnf(e)?;
        if matches!(self.node(n), ExprNode::Sort(_)) {
            Ok(n)
        } else {
            err("type expected")
        }
    }

    /// `ensure_pi_core`
    pub fn ensure_pi(&mut self, e: E) -> R<E> {
        self.recording_transaction(|tc| tc.ensure_pi_recorded(e), |_| true)
    }

    fn ensure_pi_recorded(&mut self, e: E) -> R<E> {
        if matches!(self.node(e), ExprNode::Pi(..)) {
            return Ok(e);
        }
        let n = self.whnf(e)?;
        if matches!(self.node(n), ExprNode::Pi(..)) {
            Ok(n)
        } else {
            err("function expected")
        }
    }

    fn check_level(&self, l: L) -> R<()> {
        if let Some(ps) = &self.lparams {
            if let Some(n) = self.env.store.levels.undef_param(l, ps) {
                return err(format!(
                    "undefined universe level parameter '{}'",
                    self.env.name_string(n)
                ));
            }
        }
        Ok(())
    }

    fn infer_fvar(&self, e: E) -> R<E> {
        match self.env.store.local_decl(e) {
            Some(d) => Ok(d.ty),
            None => err("unknown free variable"),
        }
    }

    fn infer_constant(&mut self, e: E, infer_only: bool) -> R<E> {
        let ExprNode::Const(c, ls) = self.node(e) else {
            unreachable!()
        };
        let info = self.const_info(c)?;
        let ls: Vec<L> = self.env.store.llist(ls).to_vec();
        if info.lparams.len() != ls.len() {
            return err(format!(
                "incorrect number of universe levels for '{}'",
                self.env.name_string(c)
            ));
        }
        if !infer_only {
            for &l in &ls {
                self.check_level(l)?;
            }
        }
        self.stats.bump("infer_constant");
        Ok(self.instantiate_type_lparams(&info, &ls))
    }

    fn instantiate_type_lparams(&mut self, info: &ConstInfo, ls: &[L]) -> E {
        if ls.is_empty() || !self.env.store.has_lparam(info.ty) {
            return info.ty;
        }
        self.env
            .store
            .instantiate_lparams(info.ty, &info.lparams, ls)
    }

    /// `local_ctx::mk_binding` (`mk_pi` with `remove_dead_let`)
    pub fn mk_pi(&mut self, fvars: &[E], b: E, remove_dead_let: bool) -> E {
        let mut r = self.st().abstract_fvars(b, fvars);
        let mut i = fvars.len();
        while i > 0 {
            i -= 1;
            let d = self.env.store.local_decl(fvars[i]).unwrap();
            if let Some(v) = d.value {
                if !remove_dead_let || self.env.store.has_loose_bvar(r, 0) {
                    let t = self.st().abstract_fvars(d.ty, &fvars[..i]);
                    let v = self.st().abstract_fvars(v, &fvars[..i]);
                    r = self.st().mk(ExprNode::Let(t, v, r));
                } else {
                    r = self.st().lower_loose_bvars_from(r, 1, 1);
                }
            } else {
                let t = self.st().abstract_fvars(d.ty, &fvars[..i]);
                r = self.st().pi(t, r);
            }
        }
        r
    }

    /// `local_ctx::mk_lambda` (no let-variables)
    pub fn mk_lambda(&mut self, fvars: &[E], b: E) -> E {
        let mut r = self.st().abstract_fvars(b, fvars);
        let mut i = fvars.len();
        while i > 0 {
            i -= 1;
            let d = self.env.store.local_decl(fvars[i]).unwrap();
            let t = self.st().abstract_fvars(d.ty, &fvars[..i]);
            r = self.st().lam(t, r);
        }
        r
    }

    pub fn ensure_type(&mut self, e: E) -> R<E> {
        self.recording_transaction(
            |tc| {
                let t = tc.infer(e)?;
                tc.ensure_sort(t)
            },
            |_| true,
        )
    }

    fn infer_lambda(&mut self, e0: E, infer_only: bool) -> R<E> {
        let mut fvars = vec![];
        let mut e = e0;
        while let ExprNode::Lam(t, b) = self.node(e) {
            let d = self.st().instantiate_rev(t, &fvars);
            if !infer_only {
                let s = self.infer_type_core(d, infer_only)?;
                self.ensure_sort(s)?;
            }
            let fv = self.st().mk_fvar(d, None);
            fvars.push(fv);
            e = b;
        }
        let body = self.st().instantiate_rev(e, &fvars);
        let r = self.infer_type_core(body, infer_only)?;
        let r = self.st().cheap_beta_reduce(r);
        Ok(self.mk_pi(&fvars, r, false))
    }

    fn infer_pi(&mut self, e0: E, infer_only: bool) -> R<E> {
        let mut fvars = vec![];
        let mut us = vec![];
        let mut e = e0;
        while let ExprNode::Pi(t, b) = self.node(e) {
            let d = self.st().instantiate_rev(t, &fvars);
            let s = self.infer_type_core(d, infer_only)?;
            let s = self.ensure_sort(s)?;
            let ExprNode::Sort(u) = self.node(s) else {
                unreachable!()
            };
            us.push(u);
            let fv = self.st().mk_fvar(d, None);
            fvars.push(fv);
            e = b;
        }
        let body = self.st().instantiate_rev(e, &fvars);
        let s = self.infer_type_core(body, infer_only)?;
        let s = self.ensure_sort(s)?;
        let ExprNode::Sort(mut r) = self.node(s) else {
            unreachable!()
        };
        let mut i = us.len();
        while i > 0 {
            i -= 1;
            r = self.env.store.levels.imax(us[i], r);
        }
        Ok(self.st().sort(r))
    }

    /// Whether the checker compares in the kernel's eager-reduction mode.
    pub(crate) fn eager(&self) -> bool {
        self.eager_reduce
    }

    /// Set the eager-reduction mode and return the previous one.
    pub(crate) fn set_eager(&mut self, eager: bool) -> bool {
        std::mem::replace(&mut self.eager_reduce, eager)
    }

    pub(crate) fn is_eager_reduce(&self, e: E) -> bool {
        let f = self.env.store.app_fn(e);
        self.is_const_named(f, self.env.prims.eager_reduce) && self.env.store.app_num_args(e) == 2
    }

    fn infer_app(&mut self, e: E, infer_only: bool) -> R<E> {
        let ExprNode::App(f, a) = self.node(e) else {
            unreachable!()
        };
        if !infer_only {
            let ft = self.infer_type_core(f, infer_only)?;
            let ft = self.ensure_pi(ft)?;
            let at = self.infer_type_core(a, infer_only)?;
            let ExprNode::Pi(dt, body) = self.node(ft) else {
                unreachable!()
            };
            let ok = if self.is_eager_reduce(a) {
                let saved = self.eager_reduce;
                self.eager_reduce = true;
                let r = self.is_def_eq(at, dt);
                self.eager_reduce = saved;
                r?
            } else {
                self.is_def_eq(at, dt)?
            };
            if !ok {
                return err("application type mismatch");
            }
            Ok(self.st().instantiate1(body, a))
        } else {
            let fun = self.env.store.app_fn(e);
            let args = self.env.store.app_args(e);
            let mut ft = self.infer_type_core(fun, true)?;
            let mut j = 0;
            let nargs = args.len();
            for i in 0..nargs {
                if let ExprNode::Pi(_, b) = self.node(ft) {
                    ft = b;
                } else {
                    ft = self.st().instantiate_rev(ft, &args[j..i]);
                    ft = self.ensure_pi(ft)?;
                    let ExprNode::Pi(_, b) = self.node(ft) else {
                        unreachable!()
                    };
                    ft = b;
                    j = i;
                }
            }
            Ok(self.st().instantiate_rev(ft, &args[j..nargs]))
        }
    }

    fn infer_let(&mut self, e0: E, infer_only: bool) -> R<E> {
        let mut fvars = vec![];
        let mut e = e0;
        while let ExprNode::Let(t, v, b) = self.node(e) {
            let ty = self.st().instantiate_rev(t, &fvars);
            let val = self.st().instantiate_rev(v, &fvars);
            if !infer_only {
                let s = self.infer_type_core(ty, infer_only)?;
                self.ensure_sort(s)?;
                let vt = self.infer_type_core(val, infer_only)?;
                if !self.is_def_eq(vt, ty)? {
                    return err("let type mismatch");
                }
            }
            let fv = self.st().mk_fvar(ty, Some(val));
            fvars.push(fv);
            e = b;
        }
        let body = self.st().instantiate_rev(e, &fvars);
        let r = self.infer_type_core(body, infer_only)?;
        let r = self.st().cheap_beta_reduce(r);
        Ok(self.mk_pi(&fvars, r, true))
    }

    fn infer_proj(&mut self, e: E, infer_only: bool) -> R<E> {
        let ExprNode::Proj(sname, idx, s) = self.node(e) else {
            unreachable!()
        };
        let t = self.infer_type_core(s, infer_only)?;
        let ty = self.whnf(t)?;
        let args = self.env.store.app_args(ty);
        let i_fn = self.env.store.app_fn(ty);
        let ExprNode::Const(i_name, i_ls) = self.node(i_fn) else {
            return err("invalid projection");
        };
        if i_name != sname {
            return err("invalid projection");
        }
        let info = self.const_info(i_name)?;
        let ConstKind::Induct {
            num_params,
            num_indices,
            ctors,
            ..
        } = &info.kind
        else {
            return err("invalid projection");
        };
        if ctors.len() != 1 || args.len() != (num_params + num_indices) as usize {
            return err("invalid projection");
        }
        let c_info = self.const_info(ctors[0])?;
        let i_ls: Vec<L> = self.env.store.llist(i_ls).to_vec();
        let mut r = self.instantiate_type_lparams(&c_info, &i_ls);
        for &a in args.iter().take(*num_params as usize) {
            r = self.whnf(r)?;
            let ExprNode::Pi(_, b) = self.node(r) else {
                return err("invalid projection");
            };
            r = self.st().instantiate1(b, a);
        }
        let is_prop_type = self.is_prop(ty)?;
        for i in 0..idx {
            r = self.whnf(r)?;
            let ExprNode::Pi(d, b) = self.node(r) else {
                return err("invalid projection");
            };
            if self.env.store.has_loose_bvars(b) {
                if is_prop_type && !self.is_prop(d)? {
                    return err("invalid projection");
                }
                let p = self.st().mk(ExprNode::Proj(i_name, i, s));
                r = self.st().instantiate1(b, p);
            } else {
                r = b;
            }
        }
        r = self.whnf(r)?;
        let ExprNode::Pi(d, _) = self.node(r) else {
            return err("invalid projection");
        };
        if is_prop_type && !self.is_prop(d)? {
            return err("invalid projection");
        }
        self.stats.bump("infer_projection");
        Ok(d)
    }

    fn infer_lit(&mut self, e: E) -> R<E> {
        match self.node(e) {
            ExprNode::NatLit(i) => {
                if nat_size_in_bytes(&self.env.store.nats[i as usize]) > NAT_MAX_BYTES {
                    return err("Nat literal too large");
                }
                let n = self
                    .env
                    .prims
                    .nat
                    .ok_or_else(|| KernelError::operational("Nat missing".into()))?;
                let ty = self.st().cnst(n, &[]);
                self.stats.bump("infer_nat_literal");
                Ok(ty)
            }
            ExprNode::StrLit(_) => {
                let n = self
                    .env
                    .prims
                    .string
                    .ok_or_else(|| KernelError::operational("String missing".into()))?;
                let ty = self.st().cnst(n, &[]);
                self.stats.bump("infer_string_literal");
                Ok(ty)
            }
            _ => unreachable!(),
        }
    }

    pub fn infer_type_core(&mut self, e: E, infer_only: bool) -> R<E> {
        if self.recording.is_some() {
            return self.record_scoped(&[e], &[], |r, tc| {
                // The port's result is authoritative; the recorder reconstructs a derivation
                // of it.
                let expected = tc.infer_type_core(e, infer_only)?;
                tc.oracle(|tc| {
                    let (actual, _) = r.infer(tc, e, infer_only)?;
                    if !r.result_agrees(tc, expected, actual)? {
                        return err("recorded type disagrees with the official kernel port");
                    }
                    Ok(())
                })?;
                Ok(expected)
            });
        }
        if self.env.store.has_loose_bvars(e) {
            return err("type checker does not support loose bound variables");
        }
        if let Some(&r) = self.infer_cache[infer_only as usize].get(&e) {
            #[cfg(feature = "recorder-metrics")]
            crate::emission::metrics::update(|m| m.cache_hits.infer += 1);
            return Ok(r);
        }
        let r = match self.node(e) {
            ExprNode::NatLit(_) | ExprNode::StrLit(_) => self.infer_lit(e)?,
            ExprNode::Proj(..) => self.infer_proj(e, infer_only)?,
            ExprNode::FVar(_) => self.infer_fvar(e)?,
            ExprNode::BVar(_) => unreachable!(),
            ExprNode::Sort(l) => {
                if !infer_only {
                    self.check_level(l)?;
                }
                let s = self.env.store.levels.succ(l);
                self.st().sort(s)
            }
            ExprNode::Const(..) => self.infer_constant(e, infer_only)?,
            ExprNode::Lam(..) => self.infer_lambda(e, infer_only)?,
            ExprNode::Pi(..) => self.infer_pi(e, infer_only)?,
            ExprNode::App(..) => self.infer_app(e, infer_only)?,
            ExprNode::Let(..) => self.infer_let(e, infer_only)?,
        };
        self.infer_cache[infer_only as usize].insert(e, r);
        Ok(r)
    }

    /// `infer_type`
    pub fn infer(&mut self, e: E) -> R<E> {
        self.infer_type_core(e, true)
    }

    pub fn check(&mut self, e: E, lps: &[N]) -> R<E> {
        let saved = self.lparams.replace(lps.to_vec());
        let r = self.infer_type_core(e, false);
        self.lparams = saved;
        r
    }

    pub fn is_prop(&mut self, e: E) -> R<bool> {
        self.recording_transaction(|tc| tc.is_prop_recorded(e), |yes| *yes)
    }

    fn is_prop_recorded(&mut self, e: E) -> R<bool> {
        let t = self.infer(e)?;
        let s = self.ensure_sort(t)?;
        let ExprNode::Sort(l) = self.node(s) else {
            unreachable!()
        };
        Ok(self.normalizes_to_zero(l))
    }

    pub fn normalizes_to_zero(&self, l: L) -> bool {
        match self.env.store.levels.node(l) {
            LevelNode::Zero => true,
            LevelNode::Param(_) | LevelNode::Succ(_) => false,
            LevelNode::Max(a, b) => self.normalizes_to_zero(a) && self.normalizes_to_zero(b),
            LevelNode::IMax(_, b) => self.normalizes_to_zero(b),
        }
    }

    fn is_non_rec_structure(&self, n: N) -> bool {
        match self.env.get(n).map(|c| &c.kind) {
            Some(ConstKind::Induct {
                ctors,
                num_indices,
                is_rec,
                ..
            }) => ctors.len() == 1 && *num_indices == 0 && !is_rec,
            _ => false,
        }
    }

    fn is_constructor_app(&self, e: E) -> bool {
        let f = self.env.store.app_fn(e);
        matches!(self.node(f), ExprNode::Const(c, _)
            if matches!(self.env.get(c).map(|i| &i.kind), Some(ConstKind::Ctor { .. })))
    }

    fn first_ctor(&self, n: N) -> Option<N> {
        match self.env.get(n).map(|c| &c.kind) {
            Some(ConstKind::Induct { ctors, .. }) => ctors.first().copied(),
            _ => None,
        }
    }

    pub(crate) fn mk_nullary_cnstr(&mut self, ty: E, num_params: u32) -> Option<E> {
        let mut args = self.env.store.app_args(ty);
        let d = self.env.store.app_fn(ty);
        let ExprNode::Const(dn, ls) = self.node(d) else {
            return None;
        };
        let c = self.first_ctor(dn)?;
        args.truncate(num_params as usize);
        let ls: Vec<L> = self.env.store.llist(ls).to_vec();
        let k = self.st().cnst(c, &ls);
        Some(self.st().apps(k, &args))
    }

    pub(crate) fn expand_eta_struct(&mut self, e_type: E, e: E) -> R<E> {
        let mut args = self.env.store.app_args(e_type);
        let i = self.env.store.app_fn(e_type);
        let ExprNode::Const(i_name, ls) = self.node(i) else {
            return Ok(e);
        };
        let Some(c) = self.first_ctor(i_name) else {
            return Ok(e);
        };
        let ConstKind::Ctor {
            num_params,
            num_fields,
            ..
        } = self.const_info(c)?.kind
        else {
            return Ok(e);
        };
        args.truncate(num_params as usize);
        let ls: Vec<L> = self.env.store.llist(ls).to_vec();
        let k = self.st().cnst(c, &ls);
        let mut r = self.st().apps(k, &args);
        for f in 0..num_fields {
            let p = self.st().mk(ExprNode::Proj(i_name, f, e));
            r = self.st().app(r, p);
        }
        Ok(r)
    }

    pub(crate) fn nat_lit_to_constructor(&mut self, e: E) -> R<E> {
        let ExprNode::NatLit(i) = self.node(e) else {
            unreachable!()
        };
        self.check_nat_size(&self.env.store.nats[i as usize])?;
        let v = self.env.store.nats[i as usize].clone();
        let zero = self
            .env
            .prims
            .nat_zero
            .ok_or_else(|| KernelError::operational("Nat.zero missing".into()))?;
        let succ = self
            .env
            .prims
            .nat_succ
            .ok_or_else(|| KernelError::operational("Nat.succ missing".into()))?;
        self.stats.bump("expand_nat_literal");
        if v.is_zero() {
            Ok(self.st().cnst(zero, &[]))
        } else {
            let p = self.st().nat_lit(v - 1u32);
            let s = self.st().cnst(succ, &[]);
            Ok(self.st().app(s, p))
        }
    }

    pub(crate) fn string_lit_to_constructor(&mut self, e: E) -> R<E> {
        let ExprNode::StrLit(i) = self.node(e) else {
            unreachable!()
        };
        let s = self.env.store.strs[i as usize].clone();
        let p = &self.env.prims;
        let (Some(mk), Some(cons), Some(nil), Some(ch), Some(of_nat)) = (
            p.string_of_list,
            p.list_cons,
            p.list_nil,
            p.char,
            p.char_of_nat,
        ) else {
            return err("String primitives missing");
        };
        let char_ty = self.st().cnst(ch, &[]);
        let cons0 = self.st().cnst(cons, &[ZERO]);
        let cons_c = self.st().app(cons0, char_ty);
        let nil0 = self.st().cnst(nil, &[ZERO]);
        let mut r = self.st().app(nil0, char_ty);
        let of_nat_c = self.st().cnst(of_nat, &[]);
        for c in s.chars().rev() {
            let lit = self.st().nat_lit(BigUint::from(c as u32));
            let chv = self.st().app(of_nat_c, lit);
            let x = self.st().app(cons_c, chv);
            r = self.st().app(x, r);
        }
        let mk_c = self.st().cnst(mk, &[]);
        self.stats.bump("expand_string_literal");
        Ok(self.st().app(mk_c, r))
    }

    /// `recursor_val::get_major_induct`
    fn major_induct(&self, rec: &ConstInfo) -> Option<N> {
        let n = rec.major_idx()?;
        let mut t = rec.ty;
        for _ in 0..n {
            let ExprNode::Pi(_, b) = self.node(t) else {
                return None;
            };
            t = b;
        }
        let ExprNode::Pi(d, _) = self.node(t) else {
            return None;
        };
        match self.node(self.env.store.app_fn(d)) {
            ExprNode::Const(c, _) => Some(c),
            _ => None,
        }
    }

    // Named after the Lean kernel's `to_cnstr_when_K`; it converts its argument, not `self`.
    #[allow(clippy::wrong_self_convention)]
    pub(crate) fn to_cnstr_when_k(&mut self, rec: &ConstInfo, num_params: u32, e: E) -> R<E> {
        let t = self.infer(e)?;
        let app_type = self.whnf(t)?;
        let i = self.env.store.app_fn(app_type);
        if !matches!(self.node(i), ExprNode::Const(c, _) if Some(c) == self.major_induct(rec)) {
            return Ok(e);
        }
        let Some(new) = self.mk_nullary_cnstr(app_type, num_params) else {
            return Ok(e);
        };
        let new_type = self.infer(new)?;
        if !self.is_def_eq(app_type, new_type)? {
            return Ok(e);
        }
        Ok(new)
    }

    // Named after the Lean kernel's `to_cnstr_when_structure`; it converts its argument.
    #[allow(clippy::wrong_self_convention)]
    fn to_cnstr_when_structure(&mut self, induct: Option<N>, e: E) -> R<E> {
        let Some(induct) = induct else { return Ok(e) };
        if !self.is_non_rec_structure(induct) || self.is_constructor_app(e) {
            return Ok(e);
        }
        let t = self.infer(e)?;
        let e_type = self.whnf(t)?;
        if !self.is_const_named(self.env.store.app_fn(e_type), Some(induct)) {
            return Ok(e);
        }
        if self.is_prop(e_type)? {
            return Ok(e);
        }
        self.expand_eta_struct(e_type, e)
    }

    pub(crate) fn recursor_eta_major(&mut self, rec: &ConstInfo, major: E) -> R<E> {
        self.to_cnstr_when_structure(self.major_induct(rec), major)
    }

    /// `inductive_reduce_rec`. `cheap` selects `whnf_core(cheap_rec, cheap_proj)` for the major.
    fn inductive_reduce_rec(&mut self, e: E, cheap: Option<(bool, bool)>) -> R<Option<E>> {
        let rec_fn = self.env.store.app_fn(e);
        let ExprNode::Const(rn, rls) = self.node(rec_fn) else {
            return Ok(None);
        };
        let Some(rec) = self.env.get(rn).cloned() else {
            return Ok(None);
        };
        let ConstKind::Rec {
            num_params,
            num_motives,
            num_minors,
            ref rules,
            k,
            ..
        } = rec.kind
        else {
            return Ok(None);
        };
        let rec_args = self.env.store.app_args(e);
        let major_idx = rec.major_idx().unwrap() as usize;
        if major_idx >= rec_args.len() {
            return Ok(None);
        }
        let mut major = rec_args[major_idx];
        if k {
            major = self.to_cnstr_when_k(&rec, num_params, major)?;
        }
        major = match cheap {
            Some((cr, cp)) => self.whnf_core(major, cr, cp)?,
            None => self.whnf(major)?,
        };
        match self.node(major) {
            ExprNode::NatLit(_) => major = self.nat_lit_to_constructor(major)?,
            ExprNode::StrLit(_) => {
                let c = self.string_lit_to_constructor(major)?;
                crate::fragment::observe_gap("string-iota-major");
                major = match cheap {
                    Some((cr, cp)) => self.whnf_core(c, cr, cp)?,
                    None => self.whnf(c)?,
                };
            }
            _ => {
                let ind = self.major_induct(&rec);
                major = self.to_cnstr_when_structure(ind, major)?;
            }
        }
        // get_rec_rule_for
        let f = self.env.store.app_fn(major);
        let ExprNode::Const(fc, _) = self.node(f) else {
            return Ok(None);
        };
        let Some(rule): Option<RecRule> = rules.iter().find(|r| r.ctor == fc).cloned() else {
            return Ok(None);
        };
        let major_args = self.env.store.app_args(major);
        if rule.nfields as usize > major_args.len() {
            return Ok(None);
        }
        let rls: Vec<L> = self.env.store.llist(rls).to_vec();
        if rls.len() != rec.lparams.len() {
            return Ok(None);
        }
        let mut rhs = self.st().instantiate_lparams(rule.rhs, &rec.lparams, &rls);
        let n = (num_params + num_motives + num_minors) as usize;
        rhs = self.st().apps(rhs, &rec_args[..n]);
        let nparams = major_args.len() - rule.nfields as usize;
        rhs = self.st().apps(rhs, &major_args[nparams..]);
        if rec_args.len() > major_idx + 1 {
            rhs = self.st().apps(rhs, &rec_args[major_idx + 1..]);
        }
        self.stats.bump("iota");
        Ok(Some(rhs))
    }

    fn quot_reduce_rec(&mut self, e: E) -> R<Option<E>> {
        let f = self.env.store.app_fn(e);
        let ExprNode::Const(c, _) = self.node(f) else {
            return Ok(None);
        };
        let (mk_pos, arg_pos) = if Some(c) == self.env.prims.quot_lift {
            (5, 3)
        } else if Some(c) == self.env.prims.quot_ind {
            (4, 3)
        } else {
            return Ok(None);
        };
        let args = self.env.store.app_args(e);
        if args.len() <= mk_pos {
            return Ok(None);
        }
        let mk = self.whnf(args[mk_pos])?;
        let mk_fn = self.env.store.app_fn(mk);
        if !self.is_const_named(mk_fn, self.env.prims.quot_mk)
            || self.env.store.app_num_args(mk) != 3
        {
            return Ok(None);
        }
        let ExprNode::App(_, mk_arg) = self.node(mk) else {
            unreachable!()
        };
        let mut r = self.st().app(args[arg_pos], mk_arg);
        if args.len() > mk_pos + 1 {
            r = self.st().apps(r, &args[mk_pos + 1..]);
        }
        crate::fragment::observe_gap("quotient-reduction");
        self.stats.bump("quot");
        Ok(Some(r))
    }

    fn reduce_recursor(&mut self, e: E, cheap_rec: bool, cheap_proj: bool) -> R<Option<E>> {
        if self.env.quot_initialized {
            if let Some(r) = self.quot_reduce_rec(e)? {
                return Ok(Some(r));
            }
        }
        let cheap = if cheap_rec {
            Some((cheap_rec, cheap_proj))
        } else {
            None
        };
        self.inductive_reduce_rec(e, cheap)
    }

    pub(crate) fn is_let_fvar(&self, e: E) -> bool {
        self.env
            .store
            .local_decl(e)
            .is_some_and(|d| d.value.is_some())
    }

    fn whnf_fvar(&mut self, e: E, cheap_rec: bool, cheap_proj: bool) -> R<E> {
        if let Some(d) = self.env.store.local_decl(e) {
            if let Some(v) = d.value {
                self.stats.bump("zeta_fvar");
                return self.whnf_core(v, cheap_rec, cheap_proj);
            }
        }
        Ok(e)
    }

    fn reduce_proj_core(&mut self, mut c: E, sname: N, idx: u32) -> R<Option<E>> {
        if matches!(self.node(c), ExprNode::StrLit(_)) {
            let k = self.string_lit_to_constructor(c)?;
            crate::fragment::observe_gap("string-projection-major");
            c = self.whnf(k)?;
        }
        let args = self.env.store.app_args(c);
        let mk = self.env.store.app_fn(c);
        let ExprNode::Const(mkn, _) = self.node(mk) else {
            return Ok(None);
        };
        let Some(ConstKind::Ctor {
            induct, num_params, ..
        }) = self.env.get(mkn).map(|i| i.kind.clone())
        else {
            return Ok(None);
        };
        if induct != sname {
            return Ok(None);
        }
        let i = (num_params + idx) as usize;
        if i < args.len() {
            self.stats.bump("proj");
            Ok(Some(args[i]))
        } else {
            Ok(None)
        }
    }

    fn reduce_proj(&mut self, e: E, cheap_rec: bool, cheap_proj: bool) -> R<Option<E>> {
        let ExprNode::Proj(sname, idx, s) = self.node(e) else {
            unreachable!()
        };
        let c = if cheap_proj {
            self.whnf_core(s, cheap_rec, cheap_proj)?
        } else {
            self.whnf(s)?
        };
        self.reduce_proj_core(c, sname, idx)
    }

    pub fn whnf_core(&mut self, e: E, cheap_rec: bool, cheap_proj: bool) -> R<E> {
        if self.recording.is_some() {
            return self.record_scoped(&[e], &[], |r, tc| {
                let expected = tc.whnf_core(e, cheap_rec, cheap_proj)?;
                tc.oracle(|tc| {
                    let mode = crate::emission::Reduction::Core {
                        cheap_rec,
                        cheap_proj,
                    };
                    let (actual, _) = r.reduce_mode(tc, e, mode, &mut Refusal::Other)?;
                    if !r.result_agrees(tc, expected, actual)? {
                        return err(
                            "recorded core reduction disagrees with the official kernel port",
                        );
                    }
                    Ok(())
                })?;
                Ok(expected)
            });
        }
        match self.node(e) {
            ExprNode::BVar(_)
            | ExprNode::Sort(_)
            | ExprNode::Pi(..)
            | ExprNode::Const(..)
            | ExprNode::Lam(..)
            | ExprNode::NatLit(_)
            | ExprNode::StrLit(_) => return Ok(e),
            ExprNode::FVar(_) if !self.is_let_fvar(e) => return Ok(e),
            _ => {}
        }
        if let Some(&r) = self.whnf_core_cache.get(&e) {
            #[cfg(feature = "recorder-metrics")]
            crate::emission::metrics::update(|m| m.cache_hits.whnf_core += 1);
            return Ok(r);
        }
        let r = match self.node(e) {
            ExprNode::FVar(_) => return self.whnf_fvar(e, cheap_rec, cheap_proj),
            ExprNode::Proj(..) => match self.reduce_proj(e, cheap_rec, cheap_proj)? {
                Some(m) => self.whnf_core(m, cheap_rec, cheap_proj)?,
                None => e,
            },
            ExprNode::App(..) => {
                let f0 = self.env.store.app_fn(e);
                let args = self.env.store.app_args(e);
                let f = self.whnf_core(f0, cheap_rec, cheap_proj)?;
                if let ExprNode::Lam(..) = self.node(f) {
                    // beta for as many arguments as there are lambdas
                    let mut m = 1;
                    let mut fb = f;
                    while let ExprNode::Lam(_, b) = self.node(fb) {
                        if let ExprNode::Lam(..) = self.node(b) {
                            if m < args.len() {
                                fb = b;
                                m += 1;
                                continue;
                            }
                        }
                        break;
                    }
                    let ExprNode::Lam(_, body) = self.node(fb) else {
                        unreachable!()
                    };
                    let mut rev: Vec<E> = args[..m].to_vec();
                    rev.reverse();
                    let inst = self.st().instantiate(body, &rev);
                    let r = self.st().apps(inst, &args[m..]);
                    self.stats.bump("beta");
                    self.whnf_core(r, cheap_rec, cheap_proj)?
                } else if f == f0 {
                    return match self.reduce_recursor(e, cheap_rec, cheap_proj)? {
                        Some(r) => self.whnf_core(r, cheap_rec, cheap_proj),
                        None => Ok(e),
                    };
                } else {
                    let r = self.st().apps(f, &args);
                    self.whnf_core(r, cheap_rec, cheap_proj)?
                }
            }
            ExprNode::Let(_, v, b) => {
                let r = self.st().instantiate1(b, v);
                self.stats.bump("zeta");
                self.whnf_core(r, cheap_rec, cheap_proj)?
            }
            _ => unreachable!(),
        };
        if !cheap_rec && !cheap_proj {
            self.whnf_core_cache.insert(e, r);
        }
        Ok(r)
    }

    pub(crate) fn is_delta(&mut self, e: E) -> Option<ConstInfo> {
        let f = self.env.store.app_fn(e);
        let ExprNode::Const(c, ls) = self.node(f) else {
            return None;
        };
        let info = self.env.get(c)?;
        let has_value = match info.kind {
            ConstKind::Def { .. } => true,
            ConstKind::Thm { .. } => self.opts.unfold_theorems,
            _ => false,
        };
        if has_value && self.env.store.llist(ls).len() == info.lparams.len() {
            Some(info.clone())
        } else {
            None
        }
    }

    fn unfold_definition_core(&mut self, e: E) -> Option<E> {
        let ExprNode::Const(_, ls) = self.node(e) else {
            return None;
        };
        let d = self.is_delta(e)?;
        if matches!(d.kind, ConstKind::Thm { .. }) {
            self.stats.theorem_unfolds += 1;
        }
        self.stats.bump("delta");
        self.stats.unfolded_constants.insert(d.name);
        let us: Vec<L> = self.env.store.llist(ls).to_vec();
        let v = d.value().unwrap();
        if !us.is_empty() {
            if let Some(&r) = self.unfold_cache.get(&e) {
                return Some(r);
            }
            let r = if self.env.store.has_lparam(v) {
                self.st().instantiate_lparams(v, &d.lparams, &us)
            } else {
                v
            };
            self.unfold_cache.insert(e, r);
            Some(r)
        } else {
            Some(v)
        }
    }

    fn unfold_definition(&mut self, e: E) -> Option<E> {
        if let ExprNode::App(..) = self.node(e) {
            let f0 = self.env.store.app_fn(e);
            let f = self.unfold_definition_core(f0)?;
            let args = self.env.store.app_args(e);
            Some(self.st().apps(f, &args))
        } else {
            self.unfold_definition_core(e)
        }
    }

    fn is_nat_lit_ext(&self, e: E) -> bool {
        self.is_const_named(e, self.env.prims.nat_zero)
            || matches!(self.node(e), ExprNode::NatLit(_))
    }
    fn nat_val(&self, e: E) -> BigUint {
        match self.node(e) {
            ExprNode::NatLit(i) => self.env.store.nats[i as usize].clone(),
            _ => BigUint::zero(),
        }
    }

    fn bin_nat_args(&mut self, e: E) -> R<Option<(BigUint, BigUint)>> {
        let ExprNode::App(f, a2) = self.node(e) else {
            return Ok(None);
        };
        let ExprNode::App(_, a1) = self.node(f) else {
            return Ok(None);
        };
        let x = self.whnf(a1)?;
        if !self.is_nat_lit_ext(x) {
            return Ok(None);
        }
        let y = self.whnf(a2)?;
        if !self.is_nat_lit_ext(y) {
            return Ok(None);
        }
        Ok(Some((self.nat_val(x), self.nat_val(y))))
    }

    fn mk_bool(&mut self, b: bool) -> R<E> {
        let n = if b {
            self.env.prims.bool_true
        } else {
            self.env.prims.bool_false
        };
        let n = n.ok_or_else(|| KernelError::operational("Bool missing".into()))?;
        Ok(self.st().cnst(n, &[]))
    }

    pub(crate) fn check_nat_size(&self, n: &BigUint) -> R<()> {
        if nat_size_in_bytes(n) > NAT_MAX_BYTES {
            err("Nat literal too large")
        } else {
            Ok(())
        }
    }

    fn reduce_nat(&mut self, e: E) -> R<Option<E>> {
        self.reduce_nat_with_result_limit(e, NAT_MAX_BYTES)
    }

    fn reduce_nat_with_result_limit(&mut self, e: E, result_limit: u64) -> R<Option<E>> {
        let nargs = self.env.store.app_num_args(e);
        if nargs == 1 {
            let ExprNode::App(f, a) = self.node(e) else {
                unreachable!()
            };
            if self.is_const_named(f, self.env.prims.nat_succ) {
                let x = self.whnf(a)?;
                if !self.is_nat_lit_ext(x) {
                    return Ok(None);
                }
                let v = self.nat_val(x) + 1u32;
                self.check_nat_size(&v)?;
                crate::fragment::observe_gap("Nat.succ");
                self.stats.bump("nat_op");
                return Ok(Some(self.st().nat_lit(v)));
            }
        } else if nargs == 2 {
            let f = self.env.store.app_fn(e);
            let ExprNode::Const(c, _) = self.node(f) else {
                return Ok(None);
            };
            let Some(&op) = self.env.prims.nat_ops.get(&c) else {
                return Ok(None);
            };
            let Some((x, y)) = self.bin_nat_args(e)? else {
                return Ok(None);
            };
            self.stats.bump("nat_op");
            if !matches!(op, "add" | "ble") {
                crate::fragment::observe_gap(op);
            }
            let r = match op {
                "add" => x + y,
                "sub" => {
                    if x >= y {
                        x - y
                    } else {
                        BigUint::zero()
                    }
                }
                "mul" => x * y,
                "pow" => {
                    let Some(k) = y.to_u32() else {
                        return err("Nat.pow exponent does not fit in 32 bits");
                    };
                    if x > BigUint::from(1u32)
                        && k != 0
                        && nat_size_in_bytes(&x) > NAT_MAX_BYTES / k as u64
                    {
                        return err("Nat.pow result too large");
                    }
                    x.pow(k)
                }
                "gcd" => x.gcd(&y),
                "mod" => {
                    if y.is_zero() {
                        x
                    } else {
                        x % y
                    }
                }
                "div" => {
                    if y.is_zero() {
                        BigUint::zero()
                    } else {
                        x / y
                    }
                }
                "beq" => return Ok(Some(self.mk_bool(x == y)?)),
                "ble" => return Ok(Some(self.mk_bool(x <= y)?)),
                "land" => x & y,
                "lor" => x | y,
                "xor" => x ^ y,
                "shiftLeft" => {
                    if !x.is_zero() {
                        let Some(k) = y.to_u32() else {
                            return err("Nat.shiftLeft amount does not fit in 32 bits");
                        };
                        if nat_size_in_bytes(&x) + k as u64 / 8 + 1 > NAT_MAX_BYTES {
                            return err("Nat.shiftLeft result too large");
                        }
                        x << k as usize
                    } else {
                        x
                    }
                }
                "shiftRight" => match y.to_u64() {
                    Some(k) => x >> k as usize,
                    None => BigUint::zero(),
                },
                _ => unreachable!(),
            };
            if nat_size_in_bytes(&r) > result_limit {
                return err("Nat literal too large");
            }
            return Ok(Some(self.st().nat_lit(r)));
        }
        Ok(None)
    }

    pub fn whnf(&mut self, e: E) -> R<E> {
        if self.recording.is_some() {
            return self.record_scoped(&[e], &[], |r, tc| {
                let expected = tc.whnf(e)?;
                tc.oracle(|tc| {
                    let (actual, _) = r.reduce(tc, e, true)?;
                    if !r.result_agrees(tc, expected, actual)? {
                        return err("recorded reduction disagrees with the official kernel port");
                    }
                    Ok(())
                })?;
                Ok(expected)
            });
        }
        match self.node(e) {
            ExprNode::BVar(_)
            | ExprNode::Sort(_)
            | ExprNode::Pi(..)
            | ExprNode::NatLit(_)
            | ExprNode::StrLit(_) => return Ok(e),
            ExprNode::FVar(_) if !self.is_let_fvar(e) => return Ok(e),
            _ => {}
        }
        if let Some(&r) = self.whnf_cache.get(&e) {
            #[cfg(feature = "recorder-metrics")]
            crate::emission::metrics::update(|m| m.cache_hits.whnf += 1);
            return Ok(r);
        }
        let mut t = e;
        loop {
            let t1 = self.whnf_core(t, false, false)?;
            if let Some(v) = self.reduce_nat(t1)? {
                self.whnf_cache.insert(e, v);
                return Ok(v);
            } else if let Some(next) = self.unfold_definition(t1) {
                t = next;
            } else {
                self.whnf_cache.insert(e, t1);
                return Ok(t1);
            }
        }
    }

    /// The sorted identifiers of the free variables `e` depends on, directly or through the
    /// types and values of other free variables.
    fn fvar_support(&mut self, e: E) -> Arc<[u32]> {
        if !self.env.store.has_fvar(e) {
            return Arc::default();
        }
        if let Some(support) = self.fvar_supports.get(&e) {
            return support.clone();
        }
        let support = match self.node(e) {
            ExprNode::FVar(id) => {
                let mut support = Arc::from([id]);
                if let Some(d) = self.env.store.local_decl(e) {
                    support = merge_supports(support, self.fvar_support(d.ty));
                    if let Some(v) = d.value {
                        support = merge_supports(support, self.fvar_support(v));
                    }
                }
                support
            }
            ExprNode::App(a, b) | ExprNode::Lam(a, b) | ExprNode::Pi(a, b) => {
                merge_supports(self.fvar_support(a), self.fvar_support(b))
            }
            ExprNode::Let(t, v, b) => {
                let support = merge_supports(self.fvar_support(t), self.fvar_support(v));
                merge_supports(support, self.fvar_support(b))
            }
            ExprNode::Proj(_, _, a) => self.fvar_support(a),
            ExprNode::BVar(_)
            | ExprNode::Sort(_)
            | ExprNode::Const(..)
            | ExprNode::NatLit(_)
            | ExprNode::StrLit(_) => unreachable!("no free variables"),
        };
        self.fvar_supports.insert(e, support.clone());
        support
    }

    /// A variable of type `ty` for the next binder of the comparison of `t` and `s`, whose
    /// earlier binders were opened with `opened`. The C++ kernel always makes a new one, so
    /// repeating a comparison under binders misses every cache. An earlier variable that neither
    /// side depends on is as good as a new one: the checks and their order are the same up to
    /// renaming, and only the existing caches answer more of them.
    fn binder_fvar(&mut self, t: E, s: E, opened: &[E], ty: E) -> E {
        if let Some(candidates) = self.binder_fvars.get(&ty).cloned() {
            let supports = [self.fvar_support(t), self.fvar_support(s)];
            for fv in candidates {
                let ExprNode::FVar(id) = self.node(fv) else {
                    unreachable!()
                };
                if !opened.contains(&fv) && supports.iter().all(|x| x.binary_search(&id).is_err()) {
                    return fv;
                }
            }
        }
        let fv = self.st().mk_fvar(ty, None);
        self.binder_fvars.entry(ty).or_default().push(fv);
        fv
    }

    fn is_def_eq_binding(&mut self, t0: E, s0: E) -> R<bool> {
        let (mut t, mut s) = (t0, s0);
        let is_lam = matches!(self.node(t), ExprNode::Lam(..));
        let mut subst: Vec<E> = vec![];
        loop {
            let (td, tb, sd, sb) = match (self.node(t), self.node(s)) {
                (ExprNode::Lam(a, b), ExprNode::Lam(c, d))
                | (ExprNode::Pi(a, b), ExprNode::Pi(c, d)) => (a, b, c, d),
                _ => unreachable!(),
            };
            let mut var_s_type = None;
            if td != sd {
                let vs = self.st().instantiate_rev(sd, &subst);
                let vt = self.st().instantiate_rev(td, &subst);
                if !self.is_def_eq(vt, vs)? {
                    return Ok(false);
                }
                var_s_type = Some(vs);
            }
            if self.env.store.has_loose_bvars(tb) || self.env.store.has_loose_bvars(sb) {
                let vs = match var_s_type {
                    Some(v) => v,
                    None => self.st().instantiate_rev(sd, &subst),
                };
                let fv = self.binder_fvar(t0, s0, &subst, vs);
                subst.push(fv);
            } else {
                // `g_dont_care`: never substituted, since neither body uses the variable.
                let dc = self.st().sort(ZERO);
                subst.push(dc);
            }
            t = tb;
            s = sb;
            let same = matches!(
                (self.node(t), self.node(s), is_lam),
                (ExprNode::Lam(..), ExprNode::Lam(..), true)
                    | (ExprNode::Pi(..), ExprNode::Pi(..), false)
            );
            if !same {
                break;
            }
        }
        let a = self.st().instantiate_rev(t, &subst);
        let b = self.st().instantiate_rev(s, &subst);
        self.is_def_eq(a, b)
    }

    /// `is_def_eq(levels, levels)`
    fn is_def_eq_levels(&mut self, a: &[L], b: &[L]) -> bool {
        let order = self.lparams.clone().unwrap_or_default();
        a.len() == b.len()
            && a.iter()
                .zip(b)
                .all(|(&x, &y)| self.env.store.levels.is_equivalent(x, y, &order))
    }

    fn key(t: E, s: E) -> (E, E) {
        if t <= s {
            (t, s)
        } else {
            (s, t)
        }
    }

    fn quick_is_def_eq(&mut self, t: E, s: E) -> R<LBool> {
        if t == s || self.success.contains(&Self::key(t, s)) {
            #[cfg(feature = "recorder-metrics")]
            crate::emission::metrics::update(|m| m.cache_hits.equality += u64::from(t != s));
            return Ok(LBool::True);
        }
        match (self.node(t), self.node(s)) {
            (ExprNode::Lam(..), ExprNode::Lam(..)) | (ExprNode::Pi(..), ExprNode::Pi(..)) => {
                Ok(lb(self.is_def_eq_binding(t, s)?))
            }
            (ExprNode::Sort(a), ExprNode::Sort(b)) => {
                let order = self.lparams.clone().unwrap_or_default();
                Ok(lb(self.env.store.levels.is_equivalent(a, b, &order)
                    || crate::lenient::skip(
                        crate::lenient::Check::LevelEquivalence,
                    )))
            }
            (ExprNode::NatLit(_), ExprNode::NatLit(_))
            | (ExprNode::StrLit(_), ExprNode::StrLit(_)) => Ok(LBool::False),
            _ => Ok(LBool::Undef),
        }
    }

    fn is_def_eq_args(&mut self, mut t: E, mut s: E) -> R<bool> {
        while let (ExprNode::App(tf, ta), ExprNode::App(sf, sa)) = (self.node(t), self.node(s)) {
            if !self.is_def_eq(ta, sa)? {
                return Ok(false);
            }
            t = tf;
            s = sf;
        }
        Ok(
            !matches!(self.node(t), ExprNode::App(..))
                && !matches!(self.node(s), ExprNode::App(..)),
        )
    }

    fn try_eta_expansion_core(&mut self, t: E, s: E) -> R<bool> {
        if matches!(self.node(t), ExprNode::Lam(..)) && !matches!(self.node(s), ExprNode::Lam(..)) {
            let st = self.infer(s)?;
            let s_type = self.whnf(st)?;
            let ExprNode::Pi(d, _) = self.node(s_type) else {
                return Ok(false);
            };
            let b0 = self.st().bvar(0);
            let s1 = self.st().lift_loose_bvars(s, 1);
            let body = self.st().app(s1, b0);
            let new_s = self.st().lam(d, body);
            self.stats.bump("eta");
            self.is_def_eq(t, new_s)
        } else {
            Ok(false)
        }
    }

    fn try_eta_expansion(&mut self, t: E, s: E) -> R<bool> {
        Ok(self.try_eta_expansion_core(t, s)? || self.try_eta_expansion_core(s, t)?)
    }

    fn try_eta_struct_core(&mut self, t: E, s: E) -> R<bool> {
        let f = self.env.store.app_fn(s);
        let ExprNode::Const(c, _) = self.node(f) else {
            return Ok(false);
        };
        let Some(ConstKind::Ctor {
            induct,
            num_params,
            num_fields,
            ..
        }) = self.env.get(c).map(|i| i.kind.clone())
        else {
            return Ok(false);
        };
        if self.env.store.app_num_args(s) != (num_params + num_fields) as usize {
            return Ok(false);
        }
        if !self.is_non_rec_structure(induct) {
            return Ok(false);
        }
        let tt = self.infer(t)?;
        let ts = self.infer(s)?;
        if !self.is_def_eq(tt, ts)? {
            return Ok(false);
        }
        let s_args = self.env.store.app_args(s);
        for (i, &arg) in s_args.iter().enumerate().skip(num_params as usize) {
            let p = self
                .st()
                .mk(ExprNode::Proj(induct, (i - num_params as usize) as u32, t));
            if !self.is_def_eq(p, arg)? {
                return Ok(false);
            }
        }
        self.stats.bump("eta_struct");
        Ok(true)
    }

    fn try_eta_struct(&mut self, t: E, s: E) -> R<bool> {
        Ok(self.try_eta_struct_core(t, s)? || self.try_eta_struct_core(s, t)?)
    }

    fn is_def_eq_app(&mut self, t: E, s: E) -> R<bool> {
        if matches!(self.node(t), ExprNode::App(..)) && matches!(self.node(s), ExprNode::App(..)) {
            let ta = self.env.store.app_args(t);
            let sa = self.env.store.app_args(s);
            let tf = self.env.store.app_fn(t);
            let sf = self.env.store.app_fn(s);
            if self.is_def_eq(tf, sf)? && ta.len() == sa.len() {
                for i in 0..ta.len() {
                    if !self.is_def_eq(ta[i], sa[i])? {
                        return Ok(false);
                    }
                }
                return Ok(true);
            }
        }
        Ok(false)
    }

    fn is_def_eq_proof_irrel(&mut self, t: E, s: E) -> R<LBool> {
        let tt = self.infer(t)?;
        if !self.is_prop(tt)? {
            return Ok(LBool::Undef);
        }
        let ts = self.infer(s)?;
        let r = self.is_def_eq(tt, ts)?;
        if r {
            self.stats.bump("proof_irrel");
        }
        Ok(lb(r))
    }

    fn try_unfold_proj_app(&mut self, e: E) -> R<Option<E>> {
        let f = self.env.store.app_fn(e);
        if matches!(self.node(f), ExprNode::Proj(..)) {
            let n = self.whnf_core(e, false, false)?;
            return Ok(if n != e { Some(n) } else { None });
        }
        Ok(None)
    }

    /// Lazy delta's same-regular-head decision. The recorder consults the
    /// same test before building a witness for the argument premises.
    pub(crate) fn regular_args_equal(&mut self, t: E, s: E) -> R<bool> {
        let key = Self::key(t, s);
        if self.failure.contains(&key) {
            #[cfg(feature = "recorder-metrics")]
            crate::emission::metrics::update(|m| m.cache_hits.equal_head_failure += 1);
            return Ok(false);
        }
        let tf = self.env.store.app_fn(t);
        let sf = self.env.store.app_fn(s);
        let (ExprNode::Const(_, tl), ExprNode::Const(_, sl)) = (self.node(tf), self.node(sf))
        else {
            unreachable!()
        };
        let tl = self.env.store.llist(tl).to_vec();
        let sl = self.env.store.llist(sl).to_vec();
        if self.is_def_eq_levels(&tl, &sl) && self.is_def_eq_args(t, s)? {
            return Ok(true);
        }
        self.failure.insert(key);
        Ok(false)
    }

    fn lazy_delta_reduction_step(&mut self, t_n: &mut E, s_n: &mut E) -> R<ReductionStatus> {
        let d_t = self.is_delta(*t_n);
        let d_s = self.is_delta(*s_n);
        match (&d_t, &d_s) {
            (None, None) => return Ok(ReductionStatus::DefUnknown),
            (Some(_), None) => {
                if let Some(n) = self.try_unfold_proj_app(*s_n)? {
                    *s_n = n;
                } else {
                    let u = self.unfold_definition(*t_n).unwrap();
                    *t_n = self.whnf_core(u, false, true)?;
                }
            }
            (None, Some(_)) => {
                if let Some(n) = self.try_unfold_proj_app(*t_n)? {
                    *t_n = n;
                } else {
                    let u = self.unfold_definition(*s_n).unwrap();
                    *s_n = self.whnf_core(u, false, true)?;
                }
            }
            (Some(dt), Some(ds)) => {
                let c = compare_hints(dt.hints(), ds.hints());
                if c < 0 {
                    let u = self.unfold_definition(*t_n).unwrap();
                    *t_n = self.whnf_core(u, false, true)?;
                } else if c > 0 {
                    let u = self.unfold_definition(*s_n).unwrap();
                    *s_n = self.whnf_core(u, false, true)?;
                } else {
                    let both_app = matches!(self.node(*t_n), ExprNode::App(..))
                        && matches!(self.node(*s_n), ExprNode::App(..));
                    let same = dt.name == ds.name;
                    let regular = matches!(dt.hints(), crate::env::Hints::Regular(_));
                    if both_app && same && regular && self.regular_args_equal(*t_n, *s_n)? {
                        return Ok(ReductionStatus::DefEqual);
                    }
                    let u = self.unfold_definition(*t_n).unwrap();
                    *t_n = self.whnf_core(u, false, true)?;
                    let u = self.unfold_definition(*s_n).unwrap();
                    *s_n = self.whnf_core(u, false, true)?;
                }
            }
        }
        Ok(match self.quick_is_def_eq(*t_n, *s_n)? {
            LBool::True => ReductionStatus::DefEqual,
            LBool::False => ReductionStatus::DefDiff,
            LBool::Undef => ReductionStatus::Continue,
        })
    }

    pub(crate) fn is_nat_zero(&self, t: E) -> bool {
        self.is_const_named(t, self.env.prims.nat_zero)
            || matches!(self.node(t), ExprNode::NatLit(i) if self.env.store.nats[i as usize].is_zero())
    }

    fn is_nat_succ(&mut self, t: E) -> Option<E> {
        if let ExprNode::NatLit(i) = self.node(t) {
            let v = self.env.store.nats[i as usize].clone();
            if !v.is_zero() {
                return Some(self.st().nat_lit(v - 1u32));
            }
        }
        if let ExprNode::App(f, a) = self.node(t) {
            if self.is_const_named(f, self.env.prims.nat_succ) {
                return Some(a);
            }
        }
        None
    }

    fn is_def_eq_offset(&mut self, t: E, s: E) -> R<LBool> {
        let has_literal = matches!(self.node(t), ExprNode::NatLit(_))
            || matches!(self.node(s), ExprNode::NatLit(_));
        if self.is_nat_zero(t) && self.is_nat_zero(s) {
            if has_literal {
                self.stats.bump("compare_nat_literal");
            }
            return Ok(LBool::True);
        }
        let pt = self.is_nat_succ(t);
        let ps = self.is_nat_succ(s);
        if let (Some(a), Some(b)) = (pt, ps) {
            let yes = self.is_def_eq_core(a, b)?;
            if yes && has_literal {
                self.stats.bump("compare_nat_literal");
            }
            return Ok(lb(yes));
        }
        Ok(LBool::Undef)
    }

    pub(crate) fn may_evaluate_closed(&self, e: E) -> bool {
        self.eager_reduce || !self.env.store.has_fvar(e)
    }

    fn lazy_delta_reduction(&mut self, t_n: &mut E, s_n: &mut E) -> R<LBool> {
        loop {
            let r = self.is_def_eq_offset(*t_n, *s_n)?;
            if r != LBool::Undef {
                return Ok(r);
            }
            if (!self.env.store.has_fvar(*t_n) && !self.env.store.has_fvar(*s_n))
                || self.eager_reduce
            {
                if let Some(tv) = self.reduce_nat(*t_n)? {
                    return Ok(lb(self.is_def_eq_core(tv, *s_n)?));
                } else if let Some(sv) = self.reduce_nat(*s_n)? {
                    return Ok(lb(self.is_def_eq_core(*t_n, sv)?));
                }
            }
            match self.lazy_delta_reduction_step(t_n, s_n)? {
                ReductionStatus::Continue => {}
                ReductionStatus::DefUnknown => return Ok(LBool::Undef),
                ReductionStatus::DefEqual => return Ok(LBool::True),
                ReductionStatus::DefDiff => return Ok(LBool::False),
            }
        }
    }

    /// Ask only whether lazy delta already settles the projection subjects.
    /// The recorder can select fields with its checked projection rules after
    /// an inconclusive step. Comparing the entire subjects again here can
    /// enter unrelated fields of a partially exposed constructor.
    pub(crate) fn lazy_projection_subjects_equal(&mut self, mut a: E, mut b: E) -> R<bool> {
        loop {
            match self.lazy_delta_reduction_step(&mut a, &mut b)? {
                ReductionStatus::Continue => {}
                ReductionStatus::DefEqual => return Ok(true),
                ReductionStatus::DefDiff | ReductionStatus::DefUnknown => return Ok(false),
            }
        }
    }

    fn lazy_delta_proj_reduction(
        &mut self,
        t_n: &mut E,
        s_n: &mut E,
        sname: N,
        idx: u32,
    ) -> R<bool> {
        loop {
            match self.lazy_delta_reduction_step(t_n, s_n)? {
                ReductionStatus::Continue => {}
                ReductionStatus::DefEqual => return Ok(true),
                ReductionStatus::DefUnknown | ReductionStatus::DefDiff => {
                    if let Some(t) = self.reduce_proj_core(*t_n, sname, idx)? {
                        if let Some(s) = self.reduce_proj_core(*s_n, sname, idx)? {
                            return self.is_def_eq_core(t, s);
                        }
                    }
                    return self.is_def_eq_core(*t_n, *s_n);
                }
            }
        }
    }

    fn try_string_lit_expansion_core(&mut self, t: E, s: E) -> R<LBool> {
        if let (ExprNode::StrLit(_), ExprNode::App(f, _)) = (self.node(t), self.node(s)) {
            if matches!(self.node(f), ExprNode::Const(name, ls) if Some(name) == self.env.prims.string_of_list && self.env.store.llist(ls).is_empty())
            {
                let c = self.string_lit_to_constructor(t)?;
                crate::fragment::observe_gap("string-literal-expansion");
                let w = self.whnf(c)?;
                return Ok(lb(self.is_def_eq_core(w, s)?));
            }
        }
        Ok(LBool::Undef)
    }

    fn try_string_lit_expansion(&mut self, t: E, s: E) -> R<LBool> {
        let r = self.try_string_lit_expansion_core(t, s)?;
        if r != LBool::Undef {
            return Ok(r);
        }
        self.try_string_lit_expansion_core(s, t)
    }

    fn is_def_eq_unit_like(&mut self, t: E, s: E) -> R<bool> {
        let tt = self.infer(t)?;
        let t_type = self.whnf(tt)?;
        let i = self.env.store.app_fn(t_type);
        let ExprNode::Const(in_, _) = self.node(i) else {
            return Ok(false);
        };
        if !self.is_non_rec_structure(in_) {
            return Ok(false);
        }
        let c = self.first_ctor(in_).unwrap();
        let ConstKind::Ctor { num_fields, .. } = self.const_info(c)?.kind else {
            return Ok(false);
        };
        if num_fields != 0 {
            return Ok(false);
        }
        let ts = self.infer(s)?;
        let r = self.is_def_eq_core(t_type, ts)?;
        if r {
            self.stats.bump("unit_like");
        }
        Ok(r)
    }

    pub fn is_def_eq_core(&mut self, t: E, s: E) -> R<bool> {
        if self.recording.is_some() {
            // Preserve the official port's decision; then record only its successful case.
            return self.record_scoped_bool(&[t, s], &[], |r, tc| {
                if !tc.is_def_eq_core(t, s)? {
                    return Ok(false);
                }
                tc.oracle(|tc| r.defeq(tc, t, s))?;
                Ok(true)
            });
        }
        let Some(failed) = &self.failed_subcomparisons else {
            return self.compare_core(t, s);
        };
        let key = (t, s, self.eager_reduce);
        if failed.contains(&key) && !self.success.contains(&Self::key(t, s)) {
            return Ok(false);
        }
        let result = self.compare_core(t, s)?;
        if !result {
            self.failed_subcomparisons.as_mut().unwrap().insert(key);
        }
        Ok(result)
    }

    /// The recorder can ask whether to search for a congruence witness before
    /// unfolding a regular definition. A failed argument comparison can revisit
    /// the same mismatches exponentially often through projections and binders.
    /// Keep only completed negative answers within this one oracle call. The
    /// fallback still needs a derivation and the deciding checker is unchanged.
    pub(crate) fn witness_args_equal(&mut self, t: E, s: E) -> R<bool> {
        debug_assert!(self.failed_subcomparisons.is_none() && self.recording.is_none());
        self.failed_subcomparisons = Some(FxHashSet::default());
        let result = self.regular_args_equal(t, s);
        self.failed_subcomparisons = None;
        result
    }

    fn compare_core(&mut self, t: E, s: E) -> R<bool> {
        let r = self.quick_is_def_eq(t, s)?;
        if r != LBool::Undef {
            return Ok(r == LBool::True);
        }
        if (!self.env.store.has_fvar(t) || self.eager_reduce)
            && self.is_const_named(s, self.env.prims.bool_true)
        {
            let w = self.whnf(t)?;
            if self.is_const_named(w, self.env.prims.bool_true) {
                return Ok(true);
            }
        }
        let mut t_n = self.whnf_core(t, false, true)?;
        let mut s_n = self.whnf_core(s, false, true)?;
        if t_n != t || s_n != s {
            let r = self.quick_is_def_eq(t_n, s_n)?;
            if r != LBool::Undef {
                return Ok(r == LBool::True);
            }
        }
        let r = self.is_def_eq_proof_irrel(t_n, s_n)?;
        if r != LBool::Undef {
            return Ok(r == LBool::True);
        }
        let r = self.lazy_delta_reduction(&mut t_n, &mut s_n)?;
        if r != LBool::Undef {
            return Ok(r == LBool::True);
        }
        if let (ExprNode::Const(a, al), ExprNode::Const(b, bl)) = (self.node(t_n), self.node(s_n)) {
            if a == b {
                let al: Vec<L> = self.env.store.llist(al).to_vec();
                let bl: Vec<L> = self.env.store.llist(bl).to_vec();
                if self.is_def_eq_levels(&al, &bl) {
                    return Ok(true);
                }
            }
        }
        if let (ExprNode::FVar(a), ExprNode::FVar(b)) = (self.node(t_n), self.node(s_n)) {
            if a == b {
                return Ok(true);
            }
        }
        if let (ExprNode::Proj(sa, ia, ea), ExprNode::Proj(sb, ib, eb)) =
            (self.node(t_n), self.node(s_n))
        {
            if sa == sb && ia == ib {
                let (mut tc, mut sc) = (ea, eb);
                if self.lazy_delta_proj_reduction(&mut tc, &mut sc, sa, ia)? {
                    return Ok(true);
                }
            }
        }
        let t_nn = self.whnf_core(t_n, false, false)?;
        let s_nn = self.whnf_core(s_n, false, false)?;
        if t_nn != t_n || s_nn != s_n {
            return self.is_def_eq_core(t_nn, s_nn);
        }
        if self.is_def_eq_app(t_n, s_n)? {
            return Ok(true);
        }
        if self.try_eta_expansion(t_n, s_n)? {
            return Ok(true);
        }
        if self.try_eta_struct(t_n, s_n)? {
            return Ok(true);
        }
        let r = self.try_string_lit_expansion(t_n, s_n)?;
        if r != LBool::Undef {
            return Ok(r == LBool::True);
        }
        if self.is_def_eq_unit_like(t_n, s_n)? {
            return Ok(true);
        }
        Ok(false)
    }

    pub fn is_def_eq(&mut self, t: E, s: E) -> R<bool> {
        let r = self.is_def_eq_core(t, s)?;
        if r {
            self.success.insert(Self::key(t, s));
        }
        Ok(r)
    }

    pub(crate) fn check_constant_val(&mut self, c: &ConstInfo) -> R<()> {
        let mut seen = std::collections::HashSet::new();
        for p in &c.lparams {
            if !seen.insert(p) {
                return err("duplicate universe level parameter");
            }
        }
        if self.env.store.has_loose_bvars(c.ty) || self.env.store.has_fvar(c.ty) {
            return err("declaration type has free or loose variables");
        }
        let s = self.check(c.ty, &c.lparams)?;
        self.ensure_sort(s)?;
        Ok(())
    }

    fn check_value(&mut self, c: &ConstInfo, value: E, ty: E) -> R<()> {
        if self.env.store.has_loose_bvars(value) || self.env.store.has_fvar(value) {
            return err("declaration value has free or loose variables");
        }
        let vt = self.check(value, &c.lparams)?;
        if !self.is_def_eq(vt, ty)? {
            return err("declaration type mismatch");
        }
        Ok(())
    }

    /// `add_axiom`, `add_definition` (safe), `add_theorem`, `add_opaque`, and the quotient
    /// constants. The kernel builds the quotient types itself (`environment::add_quot`); here each
    /// exported quotient constant must have exactly that name, universe parameters and type.
    pub fn check_simple(&mut self, c: &ConstInfo) -> R<()> {
        let saved = self.lparams.replace(c.lparams.clone());
        let result = self.recording_transaction(|tc| tc.check_simple_core(c), |_| true);
        self.lparams = saved;
        result
    }

    pub(crate) fn admit_recorded(&mut self, c: &ConstInfo, axioms: u64) -> R<u64> {
        let saved = self.lparams.replace(c.lparams.clone());
        let result = self.recording_transaction(
            |tc| {
                // Admission reconstructs its own complete derivation. Running
                // hook reconstructions here adds speculative rows and can fail
                // on subjects that the admission never needs to carry.
                let recorder = tc.recording.take();
                let checked = tc.check_simple_core(c);
                tc.recording = recorder;
                checked?;
                let mut subjects = vec![c.ty];
                match c.kind {
                    ConstKind::Def { value, .. }
                    | ConstKind::Thm { value }
                    | ConstKind::Opaque { value } => subjects.push(value),
                    _ => (),
                }
                tc.record_scoped(&subjects, &[], |r, tc| {
                    // A separate oracle owns all reconstruction caches and
                    // counters. It cannot affect the kernel's decision/report.
                    let mut oracle = TypeChecker::new(tc.env, tc.opts);
                    oracle.lparams = tc.lparams.clone();
                    oracle.stuck_reductions = Some(FxHashMap::default());
                    oracle.refused_arguments = Some(FxHashSet::default());
                    r.emit_admission(&mut oracle, c, axioms)
                })
            },
            |_| true,
        );
        self.lparams = saved;
        result
    }

    fn check_simple_core(&mut self, c: &ConstInfo) -> R<()> {
        if self.env.get(c.name).is_some() {
            return err(format!(
                "already declared: '{}'",
                self.env.name_string(c.name)
            ));
        }
        match c.kind {
            ConstKind::Axiom => self.check_constant_val(c),
            ConstKind::Quot(k) => {
                self.check_quot(c, k)?;
                self.check_constant_val(c)
            }
            ConstKind::Def { value, .. } | ConstKind::Opaque { value } => {
                self.check_constant_val(c)?;
                self.check_value(c, value, c.ty)
            }
            ConstKind::Thm { value } => {
                self.check_constant_val(c)?;
                if !self.is_prop(c.ty)? {
                    return err("theorem type is not Prop");
                }
                self.check_value(c, value, c.ty)
            }
            ConstKind::ReplacedThm => err("a theorem without a proof cannot be admitted"),
            _ => unreachable!(),
        }
    }
}

impl TypeChecker<'_> {
    /// `check_eq_type`: `Eq` is an inductive type with one universe parameter and one
    /// constructor, of the types `{α : Sort u} → α → α → Prop` and
    /// `{α : Sort u} → (a : α) → @Eq.{u} α a a`.
    fn check_eq_type(&mut self) -> R<()> {
        let Some((eq, info)) = self
            .env
            .prims
            .eq
            .and_then(|eq| Some((eq, self.env.get(eq)?.clone())))
        else {
            return err("failed to initialize quot module, environment does not have 'Eq' type");
        };
        let ConstKind::Induct { ctors, .. } = &info.kind else {
            return err("failed to initialize quot module, environment does not have 'Eq' type");
        };
        if info.lparams.len() != 1 {
            return err(
                "failed to initialize quot module, unexpected number of universe params at 'Eq' type",
            );
        }
        if ctors.len() != 1 {
            return err(
                "failed to initialize quot module, unexpected number of constructors for 'Eq' type",
            );
        }
        let st = &mut self.env.store;
        let u = st.levels.param(info.lparams[0]);
        let sort_u = st.sort(u);
        let prop = st.sort(ZERO);
        let (b0, b1) = (st.bvar(0), st.bvar(1));
        let a_prop = st.pi(b1, prop);
        let a_a_prop = st.pi(b0, a_prop);
        let expected = st.pi(sort_u, a_a_prop);
        if expected != info.ty {
            return err("failed to initialize quot module, 'Eq' has an expected type");
        }
        let Some(refl) = self.env.get(ctors[0]).cloned() else {
            return err("failed to initialize quot module, missing 'Eq' constructor");
        };
        let Some(&v) = refl.lparams.first() else {
            return err(
                "failed to initialize quot module, unexpected type for 'Eq' type constructor",
            );
        };
        let st = &mut self.env.store;
        let v = st.levels.param(v);
        let sort_v = st.sort(v);
        let eq_v = st.cnst(eq, &[v]);
        let (b0, b1) = (st.bvar(0), st.bvar(1));
        let body = st.apps(eq_v, &[b1, b0, b0]);
        let a_body = st.pi(b0, body);
        let expected = st.pi(sort_v, a_body);
        if expected != refl.ty {
            return err(
                "failed to initialize quot module, unexpected type for 'Eq' type constructor",
            );
        }
        Ok(())
    }

    /// `environment::add_quot` for one exported quotient constant: `check_eq_type`, the fixed
    /// name of its kind, and the type the kernel builds for it with universe parameters `u` (and
    /// `v` for `Quot.lift`).
    fn check_quot(&mut self, c: &ConstInfo, k: QuotKind) -> R<()> {
        self.check_eq_type()?;
        let p = &self.env.prims;
        let (name, params): (Option<N>, &[&str]) = match k {
            QuotKind::Type => (p.quot, &["u"]),
            QuotKind::Ctor => (p.quot_mk, &["u"]),
            QuotKind::Lift => (p.quot_lift, &["u", "v"]),
            QuotKind::Ind => (p.quot_ind, &["u"]),
        };
        if name != Some(c.name) {
            return err("quotient constant has an unexpected name");
        }
        // `check_name` of all four members happens before `add_quot` installs any of them.
        if k == QuotKind::Type
            && [p.quot_mk, p.quot_lift, p.quot_ind]
                .into_iter()
                .flatten()
                .any(|n| self.env.get(n).is_some())
        {
            return err("quotient constant name already declared");
        }
        if c.lparams.len() != params.len()
            || !c
                .lparams
                .iter()
                .zip(params)
                .all(|(&n, s)| self.env.is_atomic_name(n, s))
        {
            return err("quotient constant has unexpected universe parameters");
        }
        let (Some(quot), Some(quot_mk), Some(eq)) = (p.quot, p.quot_mk, p.eq) else {
            return err("quotient constant names are missing");
        };
        let st = &mut self.env.store;
        let b = |st: &mut crate::expr::Store, i: u32| st.bvar(i);
        let u = st.levels.param(c.lparams[0]);
        let sort_u = st.sort(u);
        let prop = st.sort(ZERO);
        let quot_u = st.cnst(quot, &[u]);
        // `α → α → Prop` with `α` at index `i`.
        let rel = |st: &mut crate::expr::Store, i: u32| {
            let a = st.bvar(i);
            let a1 = st.bvar(i + 1);
            let tail = st.pi(a1, prop);
            st.pi(a, tail)
        };
        let r0 = rel(st, 0);
        let expected = match k {
            // {α : Sort u} → (r : α → α → Prop) → Sort u
            QuotKind::Type => {
                let tail = st.pi(r0, sort_u);
                st.pi(sort_u, tail)
            }
            // {α : Sort u} → (r : α → α → Prop) → (a : α) → @Quot.{u} α r
            QuotKind::Ctor => {
                let (b1, b2) = (b(st, 1), b(st, 2));
                let quot_r = st.apps(quot_u, &[b2, b1]);
                let a = st.pi(b1, quot_r);
                let r = st.pi(r0, a);
                st.pi(sort_u, r)
            }
            // {α : Sort u} → {r : α → α → Prop} → {β : Sort v} → (f : α → β) →
            //   (∀ a b : α, r a b → f a = f b) → @Quot.{u} α r → β
            QuotKind::Lift => {
                let v = st.levels.param(c.lparams[1]);
                let sort_v = st.sort(v);
                let eq_v = st.cnst(eq, &[v]);
                let (b0, b1, b2, b3, b4) = (b(st, 0), b(st, 1), b(st, 2), b(st, 3), b(st, 4));
                let fa = st.app(b3, b2);
                let fb = st.app(b3, b1);
                let f_eq = st.apps(eq_v, &[b4, fa, fb]);
                let r_a_b = st.apps(b4, &[b1, b0]);
                let imp = st.pi(r_a_b, f_eq);
                let all_b = st.pi(b4, imp);
                let sanity = st.pi(b3, all_b);
                let quot_r = st.apps(quot_u, &[b4, b3]);
                let to_beta = st.pi(quot_r, b3);
                let s = st.pi(sanity, to_beta);
                let f_ty = st.pi(b2, b1);
                let f = st.pi(f_ty, s);
                let beta = st.pi(sort_v, f);
                let r = st.pi(r0, beta);
                st.pi(sort_u, r)
            }
            // {α : Sort u} → {r : α → α → Prop} → {β : @Quot.{u} α r → Prop} →
            //   (∀ a : α, β (@Quot.mk.{u} α r a)) → ∀ q : @Quot.{u} α r, β q
            QuotKind::Ind => {
                let quot_mk_u = st.cnst(quot_mk, &[u]);
                let (b0, b1, b2, b3) = (b(st, 0), b(st, 1), b(st, 2), b(st, 3));
                let quot_r1 = st.apps(quot_u, &[b1, b0]);
                let beta_ty = st.pi(quot_r1, prop);
                let mk_a = st.apps(quot_mk_u, &[b3, b2, b0]);
                let beta_mk = st.app(b1, mk_a);
                let all_mk = st.pi(b2, beta_mk);
                let quot_r3 = st.apps(quot_u, &[b3, b2]);
                let beta_q = st.app(b2, b0);
                let all_q = st.pi(quot_r3, beta_q);
                let mk = st.pi(all_mk, all_q);
                let beta = st.pi(beta_ty, mk);
                let r = st.pi(r0, beta);
                st.pi(sort_u, r)
            }
        };
        if expected != c.ty {
            return err("quotient constant has an unexpected type");
        }
        Ok(())
    }
}

#[cfg(test)]
mod string_tests {
    use super::*;

    #[test]
    fn native_string_expansion_obeys_the_universe_and_cheap_reduction_guards() {
        let source = include_bytes!("../../../tests/lean/Step6String.ndjson");
        let (mut env, decls) = crate::env::load(&source[..]).unwrap();
        let report = crate::check_all(&mut env, decls, Options::default());
        assert!(report.failed.is_empty(), "{:?}", report.failed);
        let theorem = env
            .consts
            .values()
            .find(|c| env.name_string(c.name) == "stringIota")
            .unwrap();
        let rec = env.store.app_args(theorem.ty)[1];
        let mut tc = TypeChecker::new(&mut env, Options::default());
        let empty = tc.st().str_lit(String::new());
        let expanded = tc.string_lit_to_constructor(empty).unwrap();
        let ExprNode::App(_, list) = tc.node(expanded) else {
            unreachable!()
        };
        let of_list = tc.env.prims.string_of_list.unwrap();
        let malformed = tc.st().cnst(of_list, &[ZERO]);
        let malformed = tc.st().app(malformed, list);
        assert!(tc.try_string_lit_expansion_core(empty, malformed).unwrap() == LBool::Undef);
        assert!(tc.try_string_lit_expansion_core(empty, expanded).unwrap() == LBool::True);

        // String.ofList is a definition. Only full whnf unfolds it to the
        // constructor that String.rec requires for iota.
        let mut tc = TypeChecker::new(tc.env, Options::default());
        assert_eq!(
            tc.inductive_reduce_rec(rec, Some((true, false))).unwrap(),
            None
        );
        assert!(tc.inductive_reduce_rec(rec, None).unwrap().is_some());
    }
}

#[cfg(test)]
mod numeral_tests {
    use super::*;

    #[test]
    fn every_binary_nat_result_obeys_the_result_limit() {
        let source = include_bytes!("../../../tests/lean/NatArithmetic.ndjson");
        let (mut env, _) = crate::env::load(&source[..]).unwrap();
        let mut tc = TypeChecker::new(&mut env, Options::default());
        for (op, x, y) in [
            ("add", 1, 2),
            ("sub", 2, 1),
            ("sub", 1, 2),
            ("mul", 2, 3),
            ("div", 7, 2),
            ("div", 7, 0),
            ("mod", 7, 2),
            ("mod", 7, 0),
            ("gcd", 4, 6),
            ("gcd", 0, 6),
            ("land", 3, 2),
            ("lor", 1, 2),
            ("xor", 3, 2),
            ("pow", 2, 3),
            ("pow", 0, 0),
            ("shiftLeft", 2, 1),
            ("shiftLeft", 0, 9),
            ("shiftRight", 4, 1),
            ("shiftRight", 4, 20),
        ] {
            let name = *tc
                .env
                .prims
                .nat_ops
                .iter()
                .find(|(_, n)| **n == op)
                .unwrap()
                .0;
            let head = tc.st().cnst(name, &[]);
            let x = tc.st().nat_lit(BigUint::from(x as u32));
            let y = tc.st().nat_lit(BigUint::from(y as u32));
            let partial = tc.st().app(head, x);
            let call = tc.st().app(partial, y);
            assert!(
                tc.reduce_nat_with_result_limit(call, 8).unwrap().is_some(),
                "{op}"
            );
            assert_eq!(
                tc.reduce_nat_with_result_limit(call, 7)
                    .unwrap_err()
                    .to_string(),
                "Nat literal too large",
                "{op}"
            );
        }
    }

    #[test]
    fn addition_refuses_a_carry_beyond_the_production_limit() {
        let source = include_bytes!("../../../tests/lean/NatArithmetic.ndjson");
        let (mut env, _) = crate::env::load(&source[..]).unwrap();
        let mut tc = TypeChecker::new(&mut env, Options::default());
        let name = *tc
            .env
            .prims
            .nat_ops
            .iter()
            .find(|(_, op)| **op == "add")
            .unwrap()
            .0;
        let head = tc.st().cnst(name, &[]);
        let x = tc
            .st()
            .nat_lit(BigUint::from(1u32) << (8 * NAT_MAX_BYTES - 1));
        let partial = tc.st().app(head, x);
        let call = tc.st().app(partial, x);
        assert_eq!(
            tc.reduce_nat(call).unwrap_err().to_string(),
            "Nat literal too large"
        );
    }

    #[test]
    fn literal_expansion_refuses_a_successor_one_word_over_budget() {
        let source = include_bytes!("../../../tests/lean/LiteralAdmission.ndjson");
        let (mut env, _) = crate::env::load(&source[..]).unwrap();
        let mut tc = TypeChecker::new(&mut env, Options::default());
        let lit = tc.st().nat_lit(BigUint::from(1u32) << (8 * NAT_MAX_BYTES));
        let error = tc.nat_lit_to_constructor(lit).unwrap_err();
        assert_eq!(error.to_string(), "Nat literal too large");
    }
}

#[cfg(test)]
mod binder_tests {
    use super::*;

    fn empty_env() -> Env {
        Env {
            store: crate::expr::Store::new(),
            consts: Default::default(),
            names: vec![],
            prims: Default::default(),
            quot_initialized: false,
        }
    }

    /// `fun x : Prop => (fun y : Prop => y) x` and `fun x : Prop => x`.
    fn beta_pair(tc: &mut TypeChecker<'_>) -> (E, E) {
        let prop = tc.st().sort(ZERO);
        let b0 = tc.st().bvar(0);
        let id = tc.st().lam(prop, b0);
        let redex = tc.st().app(id, b0);
        (tc.st().lam(prop, redex), id)
    }

    #[test]
    fn failed_argument_comparisons_are_local_to_the_witness_search() {
        let mut env = Env::default();
        env.names
            .push(vlean_import::NameNode::Str(0, "missing".into()));
        let mut tc = TypeChecker::new(&mut env, Options::default());
        let levels = tc.st().mk_llist(&[]);
        let head = tc.st().mk(ExprNode::Const(1, levels));
        let one = tc.st().nat_lit(1u32.into());
        let two = tc.st().nat_lit(2u32.into());
        let x = tc.st().app(head, one);
        let y = tc.st().app(head, two);
        assert!(!tc.witness_args_equal(x, y).unwrap());
        assert!(tc.failed_subcomparisons.is_none());
        assert!(tc.witness_args_equal(x, x).unwrap());
        assert!(tc.failed_subcomparisons.is_none());
        let invalid = tc.st().app(head, head);
        assert!(tc.witness_args_equal(invalid, x).is_err());
        assert!(tc.failed_subcomparisons.is_none());
        assert!(!tc.is_def_eq_core(one, two).unwrap());
        assert!(tc.failed_subcomparisons.is_none());

        // Ordered operands and eager mode distinguish different questions.
        tc.failed_subcomparisons = Some(FxHashSet::default());
        for (u, v, eager) in [(one, two, false), (two, one, false), (one, two, true)] {
            tc.eager_reduce = eager;
            assert!(!tc.is_def_eq_core(u, v).unwrap());
            assert!(tc
                .failed_subcomparisons
                .as_ref()
                .unwrap()
                .contains(&(u, v, eager)));
        }
        assert_eq!(tc.failed_subcomparisons.as_ref().unwrap().len(), 3);
        // A later success in the opposite direction supersedes the miss.
        tc.success.insert(TypeChecker::key(two, one));
        assert!(tc.is_def_eq_core(one, two).unwrap());
    }

    #[test]
    fn repeated_binder_comparisons_reuse_their_cached_results() {
        let mut env = empty_env();
        let mut tc = TypeChecker::new(&mut env, Options::default());
        let (redex, id) = beta_pair(&mut tc);
        // `is_def_eq_core` does not cache the pair itself, only the comparison of the bodies.
        assert!(tc.is_def_eq_core(redex, id).unwrap());
        let (nodes, fvars) = (tc.env.store.len(), tc.env.store.lctx.len());
        let betas = tc.stats.counts["beta"];
        assert!(tc.is_def_eq_core(redex, id).unwrap());
        assert_eq!(
            (tc.env.store.len(), tc.env.store.lctx.len()),
            (nodes, fvars)
        );
        assert_eq!(tc.stats.counts["beta"], betas);
    }

    #[test]
    fn binders_of_one_telescope_stay_distinct() {
        let mut env = empty_env();
        let mut tc = TypeChecker::new(&mut env, Options::default());
        let (redex, id) = beta_pair(&mut tc);
        assert!(tc.is_def_eq(redex, id).unwrap());
        let prop = tc.st().sort(ZERO);
        let (b0, b1) = (tc.st().bvar(0), tc.st().bvar(1));
        let [first, second] = [b1, b0].map(|body| {
            let inner = tc.st().lam(prop, body);
            tc.st().lam(prop, inner)
        });
        assert!(!tc.is_def_eq(first, second).unwrap());
    }

    #[test]
    fn a_binder_does_not_reuse_a_variable_either_side_depends_on() {
        let mut env = empty_env();
        let mut tc = TypeChecker::new(&mut env, Options::default());
        let (redex, id) = beta_pair(&mut tc);
        assert!(tc.is_def_eq(redex, id).unwrap());
        let prop = tc.st().sort(ZERO);
        let p = tc.binder_fvars[&prop][0];

        // `fun x : Prop => x` against `fun x : Prop => p`.
        let constant = tc.st().lam(prop, p);
        assert!(!tc.is_def_eq(id, constant).unwrap());
        assert!(!tc.is_def_eq(constant, id).unwrap());

        // `fun (x : Prop) (h : x) => h` against `fun (x : Prop) (h : x) => g` with `g : p`.
        // Only the type of `g` mentions `p`. Opening `x` as `p` would equate the proofs.
        let g = tc.st().mk_fvar(p, None);
        let b0 = tc.st().bvar(0);
        let [bound, free] = [b0, g].map(|body| {
            let inner = tc.st().lam(b0, body);
            tc.st().lam(prop, inner)
        });
        assert!(!tc.is_def_eq(bound, free).unwrap());
        assert!(!tc.is_def_eq(free, bound).unwrap());

        // The same dependency through the value of a `let` variable.
        let sort1 = tc.infer(prop).unwrap();
        let v = tc.st().mk_fvar(sort1, Some(p));
        assert_eq!(tc.fvar_support(v).len(), 2);
    }
}
