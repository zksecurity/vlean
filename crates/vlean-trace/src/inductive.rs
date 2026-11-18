//! Port of `kernel/inductive.cpp`. Check uniform occurrences, eliminate nested occurrences,
//! and derive the member values. Require those values to agree with the export.

pub(crate) mod nested;

use std::collections::{HashMap, HashSet};

use vlean_import::NameNode;

use crate::{
    env::{ConstInfo, ConstKind, Env, RecRule},
    expr::{ExprNode, E, N},
    lenient::{self, Check},
    level::{LevelNode, L, ZERO},
    tc::{KernelError, Options, TypeChecker, R},
};

fn err<T>(m: impl Into<String>) -> R<T> {
    Err(KernelError::operational(m.into()))
}

/// The result of an acceptance check, unless a test-only lenient switch skips it.
fn checked(check: Check, result: R<()>) -> R<()> {
    match result {
        Err(_) if lenient::skip(check) => Ok(()),
        result => result,
    }
}

pub enum Outcome {
    Checked,
    NestedChecked,
}

struct RecInfo {
    motive: E,
    minors: Vec<E>,
    indices: Vec<E>,
    major: E,
}

struct Admit<'a> {
    env: &'a mut Env,
    opts: Options,
    lparams: Vec<N>,
    levels: Vec<L>,
    nparams: usize,
    names: Vec<N>,
    /// Constructor names per type, in order.
    ctor_names: Vec<Vec<N>>,
    /// Constructor types by name.
    ctor_types: HashMap<N, E>,
    params: Vec<E>,
    ind_consts: Vec<E>,
    nindices: Vec<usize>,
    result_level: L,
    is_not_zero: bool,
    elim_level: L,
    elim_param: Option<N>,
    k_target: bool,
    rec_infos: Vec<RecInfo>,
}

impl<'a> Admit<'a> {
    fn tc(&mut self) -> TypeChecker<'_> {
        TypeChecker::new(self.env, self.opts)
    }
    fn node(&self, e: E) -> ExprNode {
        self.env.store.node(e)
    }

    /// `consume_type_annotations`
    fn consume_type_annotations(&self, mut e: E) -> E {
        while let Some(inner) = self.env.type_annotation(e) {
            e = inner;
        }
        e
    }

    /// `mk_local_decl_for`
    fn local_for(&mut self, pi: E) -> E {
        let ExprNode::Pi(d, _) = self.node(pi) else {
            unreachable!()
        };
        let d = self.consume_type_annotations(d);
        self.env.store.mk_fvar(d, None)
    }
    fn local(&mut self, t: E) -> E {
        let t = self.consume_type_annotations(t);
        self.env.store.mk_fvar(t, None)
    }
    fn inst_body(&mut self, pi: E, v: E) -> E {
        let ExprNode::Pi(_, b) = self.node(pi) else {
            unreachable!()
        };
        self.env.store.instantiate1(b, v)
    }
    fn whnf(&mut self, e: E) -> R<E> {
        self.tc().whnf(e)
    }
    fn is_def_eq(&mut self, a: E, b: E) -> R<bool> {
        self.tc().is_def_eq(a, b)
    }
    fn mk_pi(&mut self, fvars: &[E], e: E) -> E {
        self.tc().mk_pi(fvars, e, false)
    }
    fn mk_lambda(&mut self, fvars: &[E], e: E) -> E {
        self.tc().mk_lambda(fvars, e)
    }
    fn apps(&mut self, f: E, args: &[E]) -> E {
        self.env.store.apps(f, args)
    }

    fn has_ind_occ(&self, e: E) -> bool {
        self.env.store.any_subterm(
            e,
            |node| matches!(node, ExprNode::Const(c, _) if self.names.contains(&c)),
        )
    }

    /// `is_valid_ind_app(t, i)`
    fn is_valid_ind_app_i(&self, t: E, i: usize) -> bool {
        let st = &self.env.store;
        let args = st.app_args(t);
        if st.app_fn(t) != self.ind_consts[i] || args.len() != self.nparams + self.nindices[i] {
            return false;
        }
        if (0..self.nparams).any(|j| self.params[j] != args[j]) {
            return false;
        }
        !args[self.nparams..].iter().any(|&a| self.has_ind_occ(a))
    }
    fn is_valid_ind_app(&self, t: E) -> Option<usize> {
        (0..self.names.len()).find(|&i| self.is_valid_ind_app_i(t, i))
    }
    /// A lenient run's reading of an invalid application of a block member: the member at the
    /// head, when the application has at least the parameters.
    fn lenient_ind_app(&self, t: E) -> Option<usize> {
        let lenient = [
            Check::ConstructorResult,
            Check::ForgeApplication,
            Check::ForgeIndexOccurrence,
        ];
        if !lenient.into_iter().any(lenient::skip) || self.env.store.app_num_args(t) < self.nparams
        {
            return None;
        }
        let head = self.env.store.app_fn(t);
        let ExprNode::Const(name, _) = self.node(head) else {
            return None;
        };
        self.names.iter().position(|&n| n == name)
    }

    /// `is_rec_argument`
    fn is_rec_argument(&mut self, t: E) -> R<Option<usize>> {
        let mut t = self.whnf(t)?;
        while let ExprNode::Pi(..) = self.node(t) {
            let l = self.local_for(t);
            let b = self.inst_body(t, l);
            t = self.whnf(b)?;
        }
        Ok(self.is_valid_ind_app(t).or_else(|| {
            [Check::ForgeApplication, Check::ForgeIndexOccurrence]
                .into_iter()
                .any(lenient::skip)
                .then(|| self.lenient_ind_app(t))
                .flatten()
        }))
    }

    /// `check_positivity`
    fn check_positivity(&mut self, t: E) -> R<()> {
        let t = self.whnf(t)?;
        if !self.has_ind_occ(t) {
            return Ok(());
        }
        if let ExprNode::Pi(d, _) = self.node(t) {
            if self.has_ind_occ(d) {
                return err("non positive occurrence of the datatypes being declared");
            }
            let l = self.local_for(t);
            let b = self.inst_body(t, l);
            return self.check_positivity(b);
        }
        if self.is_valid_ind_app(t).is_some() {
            return Ok(());
        }
        err("non valid occurrence of the datatypes being declared")
    }

    /// `check_uniform_ind_occs`
    fn check_uniform_ind_occs(&self) -> R<()> {
        let lvls: Vec<L> = self.levels.clone();
        for ts in &self.ctor_names {
            for c in ts {
                let t = self.ctor_types[c];
                self.uniform(t, 0, &lvls)?;
            }
        }
        Ok(())
    }
    fn uniform(&self, t: E, offset: u32, lvls: &[L]) -> R<()> {
        let st = &self.env.store;
        let f = st.app_fn(t);
        if let ExprNode::Const(c, ls) = st.node(f) {
            if self.names.contains(&c) {
                let args = st.app_args(t);
                if args.len() <= self.nparams {
                    let n = self.nparams as u32;
                    let ok = args.len() == self.nparams
                        && offset >= n
                        && st.llist(ls) == lvls
                        && args.iter().enumerate().all(|(i, &arg)| {
                            matches!(st.node(arg), ExprNode::BVar(j) if j == offset - 1 - i as u32)
                        });
                    if !ok {
                        return err("invalid occurrence of datatype being declared");
                    }
                    return Ok(());
                }
            }
        }
        match st.node(t) {
            ExprNode::App(a, b) => {
                self.uniform(a, offset, lvls)?;
                self.uniform(b, offset, lvls)
            }
            ExprNode::Lam(a, b) | ExprNode::Pi(a, b) => {
                self.uniform(a, offset, lvls)?;
                self.uniform(b, offset + 1, lvls)
            }
            ExprNode::Let(a, v, b) => {
                self.uniform(a, offset, lvls)?;
                self.uniform(v, offset, lvls)?;
                self.uniform(b, offset + 1, lvls)
            }
            ExprNode::Proj(_, _, a) => self.uniform(a, offset, lvls),
            _ => Ok(()),
        }
    }

    /// `check_inductive_types`
    fn check_inductive_types(&mut self, types: &[ConstInfo]) -> R<()> {
        for (k, ty) in types.iter().enumerate() {
            let first = k == 0;
            let formation = self.tc().check_constant_val(ty);
            checked(Check::TypeFormation, formation)?;
            self.nindices.push(0);
            let mut i = 0;
            let mut t = self.whnf(ty.ty)?;
            while let ExprNode::Pi(d, _) = self.node(t) {
                if i < self.nparams {
                    if first {
                        let p = self.local_for(t);
                        self.params.push(p);
                        t = self.inst_body(t, p);
                    } else {
                        let pt = self.env.store.local_decl(self.params[i]).unwrap().ty;
                        if !self.is_def_eq(d, pt)? && !lenient::skip(Check::TypeParameters) {
                            return err("parameters of all inductive datatypes must match");
                        }
                        let p = self.params[i];
                        t = self.inst_body(t, p);
                    }
                    i += 1;
                } else {
                    let l = self.local_for(t);
                    t = self.inst_body(t, l);
                    *self.nindices.last_mut().unwrap() += 1;
                }
                t = self.whnf(t)?;
            }
            if i != self.nparams && !lenient::skip(Check::TypeParameters) {
                return err("number of parameters mismatch in inductive datatype declaration");
            }
            let lvl = match self.tc().ensure_sort(t) {
                Ok(s) => {
                    let ExprNode::Sort(lvl) = self.node(s) else {
                        unreachable!()
                    };
                    lvl
                }
                Err(_) if lenient::skip(Check::TypeFormation) => ZERO,
                Err(error) => return Err(error),
            };
            if first {
                self.result_level = lvl;
                self.is_not_zero = self.env.store.levels.is_not_zero(lvl);
            } else if !self.env.store.levels.is_equivalent(lvl, self.result_level)
                && !lenient::skip(Check::MutualUniverse)
            {
                return err("mutually inductive types must live in the same universe");
            }
            let lv = self.levels.clone();
            let c = self.env.store.cnst(ty.name, &lv);
            self.ind_consts.push(c);
        }
        Ok(())
    }

    /// `is_rec`
    fn is_rec(&self) -> bool {
        for cs in &self.ctor_names {
            for c in cs {
                let mut t = self.ctor_types[c];
                while let ExprNode::Pi(d, b) = self.node(t) {
                    if self.has_ind_occ(d) {
                        return true;
                    }
                    t = b;
                }
            }
        }
        false
    }

    /// `check_constructors`
    fn check_constructors(&mut self, ctors: &HashMap<N, &ConstInfo>) -> R<()> {
        for idx in 0..self.names.len() {
            for ci in 0..self.ctor_names[idx].len() {
                let n = self.ctor_names[idx][ci];
                let mut t = self.ctor_types[&n];
                let formation = self.tc().check_constant_val(ctors[&n]);
                checked(Check::ConstructorFormation, formation)?;
                let mut i = 0;
                while let ExprNode::Pi(d, _) = self.node(t) {
                    if i < self.nparams {
                        let pt = self.env.store.local_decl(self.params[i]).unwrap().ty;
                        if !self.is_def_eq(d, pt)? && !lenient::skip(Check::ConstructorParameters) {
                            return err("constructor argument does not match inductive datatypes parameters");
                        }
                        let p = self.params[i];
                        t = self.inst_body(t, p);
                    } else {
                        let sl = match self.tc().ensure_type(d) {
                            Ok(s) => {
                                let ExprNode::Sort(sl) = self.node(s) else {
                                    unreachable!()
                                };
                                sl
                            }
                            Err(_) if lenient::skip(Check::ConstructorFormation) => ZERO,
                            Err(error) => return Err(error),
                        };
                        let rl = self.result_level;
                        let ok = self.env.store.levels.is_geq(rl, sl)
                            || self.tc().normalizes_to_zero(rl);
                        if !ok && !lenient::skip(Check::FieldUniverse) {
                            return err("constructor argument universe level too big");
                        }
                        let positivity = self.check_positivity(d);
                        checked(Check::Positivity, positivity)?;
                        let l = self.local_for(t);
                        t = self.inst_body(t, l);
                    }
                    i += 1;
                }
                if !self.is_valid_ind_app_i(t, idx) && !lenient::skip(Check::ConstructorResult) {
                    return err("invalid constructor return type");
                }
            }
        }
        Ok(())
    }

    /// `elim_only_at_universe_zero`
    fn elim_only_at_universe_zero(&mut self) -> R<bool> {
        if self.is_not_zero || lenient::skip(Check::ElimOnlyAtZero) {
            return Ok(false);
        }
        if self.names.len() > 1 {
            return Ok(true);
        }
        let n_intros = self.ctor_names[0].len();
        if n_intros > 1 {
            return Ok(true);
        }
        if n_intros == 0 {
            return Ok(false);
        }
        let mut t = self.ctor_types[&self.ctor_names[0][0]];
        let mut i = 0;
        let mut to_check = vec![];
        while let ExprNode::Pi(d, _) = self.node(t) {
            let fv = self.local_for(t);
            if i >= self.nparams {
                let s = self.tc().ensure_type(d)?;
                let ExprNode::Sort(sl) = self.node(s) else {
                    unreachable!()
                };
                if !self.tc().normalizes_to_zero(sl) {
                    to_check.push(fv);
                }
            }
            t = self.inst_body(t, fv);
            i += 1;
        }
        let result_args = self.env.store.app_args(t);
        Ok(to_check.iter().any(|a| !result_args.contains(a)))
    }

    /// `init_K_target`
    fn init_k_target(&mut self) {
        let rl = self.result_level;
        self.k_target = self.names.len() == 1
            && TypeChecker::new(self.env, self.opts).normalizes_to_zero(rl)
            && self.ctor_names[0].len() == 1;
        if lenient::skip(Check::KTarget) {
            self.k_target = true;
            return;
        }
        if !self.k_target {
            return;
        }
        let mut it = self.ctor_types[&self.ctor_names[0][0]];
        let mut i = 0;
        while let ExprNode::Pi(_, b) = self.node(it) {
            if i < self.nparams {
                it = b;
            } else {
                self.k_target = false;
                break;
            }
            i += 1;
        }
    }

    /// `get_I_indices`
    fn get_i_indices(&self, t: E) -> R<(usize, Vec<E>)> {
        let args = self.env.store.app_args(t);
        // A lenient run carries on with the member at the head, if there is one.
        let Some(i) = self.is_valid_ind_app(t).or_else(|| self.lenient_ind_app(t)) else {
            return err("invalid inductive application");
        };
        Ok((i, args[self.nparams..].to_vec()))
    }

    /// Opens a constructor type: parameters are replaced by `params`, fields by fresh locals.
    /// Returns (fields, recursive fields, result type).
    fn open_ctor(&mut self, n: N) -> R<(Vec<E>, Vec<E>, E)> {
        let mut t = self.ctor_types[&n];
        let mut b_u = vec![];
        let mut u = vec![];
        let mut i = 0;
        while let ExprNode::Pi(d, _) = self.node(t) {
            if i < self.nparams {
                let p = self.params[i];
                t = self.inst_body(t, p);
            } else {
                let l = self.local_for(t);
                b_u.push(l);
                if self.is_rec_argument(d)?.is_some() {
                    u.push(l);
                }
                t = self.inst_body(t, l);
            }
            i += 1;
        }
        Ok((b_u, u, t))
    }

    /// Opens the type of a recursive field: returns (xs, result type).
    fn open_rec_field(&mut self, u_i: E) -> R<(Vec<E>, E)> {
        let ty = self.tc().infer(u_i)?;
        let mut t = self.whnf(ty)?;
        let mut xs = vec![];
        while let ExprNode::Pi(..) = self.node(t) {
            let x = self.local_for(t);
            xs.push(x);
            let b = self.inst_body(t, x);
            t = self.whnf(b)?;
        }
        Ok((xs, t))
    }

    /// `mk_rec_infos`
    fn mk_rec_infos(&mut self, types: &[ConstInfo]) -> R<()> {
        for (d_idx, ty) in types.iter().enumerate() {
            let mut t = self.whnf(ty.ty)?;
            let mut i = 0;
            let mut indices = vec![];
            while let ExprNode::Pi(..) = self.node(t) {
                if i < self.nparams {
                    let p = self.params[i];
                    t = self.inst_body(t, p);
                } else {
                    let l = self.local_for(t);
                    indices.push(l);
                    t = self.inst_body(t, l);
                }
                i += 1;
                t = self.whnf(t)?;
            }
            let params = self.params.clone();
            let ic = self.ind_consts[d_idx];
            let a = self.apps(ic, &params);
            let major_ty = self.apps(a, &indices);
            let major = self.local(major_ty);
            let s = self.env.store.sort(self.elim_level);
            let c_ty = self.mk_pi(&[major], s);
            let c_ty = self.mk_pi(&indices, c_ty);
            let motive = self.local(c_ty);
            self.rec_infos.push(RecInfo {
                motive,
                minors: vec![],
                indices,
                major,
            });
        }
        for d_idx in 0..self.names.len() {
            for ci in 0..self.ctor_names[d_idx].len() {
                let cn = self.ctor_names[d_idx][ci];
                let (b_u, u, t) = self.open_ctor(cn)?;
                let (it_idx, it_indices) = self.get_i_indices(t)?;
                let m = self.rec_infos[it_idx].motive;
                let c_app = self.apps(m, &it_indices);
                let lv = self.levels.clone();
                let k = self.env.store.cnst(cn, &lv);
                let params = self.params.clone();
                let k = self.apps(k, &params);
                let intro = self.apps(k, &b_u);
                let c_app = self.env.store.app(c_app, intro);
                let mut v = vec![];
                for &u_i in &u {
                    let (xs, u_i_ty) = self.open_rec_field(u_i)?;
                    let (it_idx, it_indices) = self.get_i_indices(u_i_ty)?;
                    let m = self.rec_infos[it_idx].motive;
                    let ca = self.apps(m, &it_indices);
                    let ua = self.apps(u_i, &xs);
                    let ca = self.env.store.app(ca, ua);
                    let v_ty = self.mk_pi(&xs, ca);
                    let v_i = self.local(v_ty);
                    v.push(v_i);
                }
                let inner = self.mk_pi(&v, c_app);
                let minor_ty = self.mk_pi(&b_u, inner);
                let minor = self.local(minor_ty);
                self.rec_infos[d_idx].minors.push(minor);
            }
        }
        Ok(())
    }

    fn rec_levels(&mut self) -> Vec<L> {
        let mut v = vec![];
        if let LevelNode::Param(_) = self.env.store.levels.node(self.elim_level) {
            v.push(self.elim_level);
        }
        v.extend(&self.levels);
        v
    }
    fn rec_lparams(&self) -> Vec<N> {
        let mut v = vec![];
        if let Some(p) = self.elim_param {
            v.push(p);
        }
        v.extend(&self.lparams);
        v
    }

    /// `declare_recursors` and `mk_rec_rules`; returns the generated recursors.
    fn mk_recursors(&mut self, rec_names: &[N]) -> R<Vec<ConstInfo>> {
        let cs: Vec<E> = self.rec_infos.iter().map(|r| r.motive).collect();
        let minors: Vec<E> = self
            .rec_infos
            .iter()
            .flat_map(|r| r.minors.clone())
            .collect();
        let lvls = self.rec_levels();
        let params = self.params.clone();
        let mut out = vec![];
        let mut minor_idx = 0;
        for d_idx in 0..self.names.len() {
            let (m, indices, major) = {
                let r = &self.rec_infos[d_idx];
                (r.motive, r.indices.clone(), r.major)
            };
            let c_app = self.apps(m, &indices);
            let c_app = self.env.store.app(c_app, major);
            let mut rec_ty = self.mk_pi(&[major], c_app);
            rec_ty = self.mk_pi(&indices, rec_ty);
            rec_ty = self.mk_pi(&minors, rec_ty);
            rec_ty = self.mk_pi(&cs, rec_ty);
            rec_ty = self.mk_pi(&params, rec_ty);
            let mut rules = vec![];
            for ci in 0..self.ctor_names[d_idx].len() {
                let cn = self.ctor_names[d_idx][ci];
                let (b_u, u, _) = self.open_ctor(cn)?;
                let mut v = vec![];
                for &u_i in &u {
                    let (xs, u_i_ty) = self.open_rec_field(u_i)?;
                    let (it_idx, it_indices) = self.get_i_indices(u_i_ty)?;
                    let rc = self.env.store.cnst(rec_names[it_idx], &lvls);
                    let a = self.apps(rc, &params);
                    let a = self.apps(a, &cs);
                    let a = self.apps(a, &minors);
                    let a = self.apps(a, &it_indices);
                    let ua = self.apps(u_i, &xs);
                    let a = self.env.store.app(a, ua);
                    let lam = self.mk_lambda(&xs, a);
                    v.push(lam);
                }
                let e = self.apps(minors[minor_idx], &b_u);
                let e = self.apps(e, &v);
                let e = self.mk_lambda(&b_u, e);
                let e = self.mk_lambda(&minors, e);
                let e = self.mk_lambda(&cs, e);
                let rhs = self.mk_lambda(&params, e);
                rules.push(RecRule {
                    ctor: cn,
                    nfields: b_u.len() as u32,
                    rhs,
                });
                minor_idx += 1;
            }
            out.push(ConstInfo {
                name: rec_names[d_idx],
                lparams: self.rec_lparams(),
                ty: rec_ty,
                kind: ConstKind::Rec {
                    all: self.names.clone(),
                    num_params: self.nparams as u32,
                    num_indices: self.nindices[d_idx] as u32,
                    num_motives: cs.len() as u32,
                    num_minors: minors.len() as u32,
                    rules,
                    k: self.k_target,
                },
            });
        }
        Ok(out)
    }

    /// `check_recursors`
    fn check_recursors(&mut self, rec_names: &[N]) -> R<()> {
        let cs: Vec<E> = self.rec_infos.iter().map(|r| r.motive).collect();
        let minors: Vec<E> = self
            .rec_infos
            .iter()
            .flat_map(|r| r.minors.clone())
            .collect();
        let lvls = self.rec_levels();
        let params = self.params.clone();
        for d_idx in 0..self.names.len() {
            let rec = self.env.get(rec_names[d_idx]).unwrap().clone();
            self.tc().check_constant_val(&rec)?;
            let rc = self.env.store.cnst(rec_names[d_idx], &lvls);
            let pre = self.apps(rc, &params);
            let pre = self.apps(pre, &cs);
            let pre = self.apps(pre, &minors);
            for ci in 0..self.ctor_names[d_idx].len() {
                let cn = self.ctor_names[d_idx][ci];
                let (b_u, _, t) = self.open_ctor(cn)?;
                let (_, it_indices) = self.get_i_indices(t)?;
                let lv = self.levels.clone();
                let k = self.env.store.cnst(cn, &lv);
                let k = self.apps(k, &params);
                let intro = self.apps(k, &b_u);
                let lhs = self.apps(pre, &it_indices);
                let lhs = self.env.store.app(lhs, intro);
                let mut tc = self.tc();
                let expected = tc.infer(lhs)?;
                let reduct = tc.whnf(lhs)?;
                if reduct == lhs {
                    return err("generated recursor computation rule did not reduce");
                }
                let actual = tc.infer(reduct)?;
                if !tc.is_def_eq(actual, expected)? {
                    return err("generated recursor computation rule is not type-preserving");
                }
            }
        }
        Ok(())
    }
}

/// Check an exported block against the kernel's construction. A rejected block
/// leaves the environment and expression store at their original state.
pub fn add_inductive(
    env: &mut Env,
    opts: Options,
    types: Vec<ConstInfo>,
    ctors: Vec<ConstInfo>,
    recs: Vec<ConstInfo>,
) -> R<Outcome> {
    if types.is_empty() {
        return err("empty inductive block");
    }
    let mut names = HashSet::new();
    for c in types.iter().chain(&ctors).chain(&recs) {
        if (!names.insert(c.name) || env.get(c.name).is_some()) && !lenient::skip(Check::FreshNames)
        {
            return err(format!("already declared: '{}'", env.name_string(c.name)));
        }
    }
    let checkpoint = env.store.checkpoint();
    let quot_initialized = env.quot_initialized;
    match nested::check(env, opts, &types, &ctors, &recs) {
        Ok(outcome) => Ok(outcome),
        Err(error) => {
            for n in names {
                env.consts.remove(&n);
            }
            env.quot_initialized = quot_initialized;
            env.store.rollback(checkpoint);
            Err(error)
        }
    }
}

fn check_block_layout(types: &[ConstInfo], ctors: &[ConstInfo]) -> R<u32> {
    let lparams = types[0].lparams.clone();
    let ConstKind::Induct { num_params, .. } = types[0].kind else {
        return err("expected an inductive type");
    };
    let names: Vec<_> = types.iter().map(|t| t.name).collect();
    let ctor_infos: HashMap<_, _> = ctors.iter().map(|c| (c.name, c)).collect();
    let mut ctor_count = 0;
    for ty in types {
        let ConstKind::Induct {
            num_params: n,
            all,
            ctors,
            ..
        } = &ty.kind
        else {
            return err("expected an inductive type");
        };
        if *n != num_params || ty.lparams != lparams || *all != names {
            return err("inconsistent inductive block parameters or membership");
        }
        for (index, name) in ctors.iter().enumerate() {
            let Some(info) = ctor_infos.get(name) else {
                return err("missing constructor in export");
            };
            if !matches!(info.kind, ConstKind::Ctor { induct, cidx, num_params: n, .. }
                if induct == ty.name && cidx as usize == index && n == num_params)
                || info.lparams != lparams
            {
                return err("inconsistent constructor parent, index or parameters");
            }
        }
        ctor_count += ctors.len();
    }
    if ctor_count != ctors.len() {
        return err("unexpected constructor in export");
    }
    Ok(num_params)
}

fn check_block(
    env: &mut Env,
    opts: Options,
    types: &[ConstInfo],
    ctors: &[ConstInfo],
    recs: &[ConstInfo],
) -> R<()> {
    if recs.len() != types.len() {
        return err("incorrect number of recursors in export");
    }
    let rec_names: Vec<_> = types
        .iter()
        .map(|ty| {
            recs.iter().find_map(|r| {
                matches!(&env.names[r.name as usize],
                    NameNode::Str(prefix, suffix) if *prefix == ty.name && suffix == "rec")
                .then_some(r.name)
            })
        })
        .collect::<Option<_>>()
        .ok_or_else(|| KernelError::operational("missing recursor in export".into()))?;
    let ordered_recs = order_recursors(recs, &rec_names)?;
    let elim_param = ordered_recs[0].lparams.first().copied();
    let generated = derive_members(env, opts, types, ctors, &rec_names, elim_param, 0)?;
    for (expected, actual) in types.iter().chain(ctors).chain(ordered_recs).zip(generated) {
        compare_member(&env.names, expected, &actual)?;
        if lenient::skip(Check::ExportedMembers) {
            // A lenient run installs the exported member, as the kernel installs the checked one.
            env.add(expected.clone());
        }
    }
    Ok(())
}

fn order_recursors<'a>(recs: &'a [ConstInfo], names: &[N]) -> R<Vec<&'a ConstInfo>> {
    if recs.len() != names.len() {
        return err("incorrect number of recursors in export");
    }
    names
        .iter()
        .map(|&name| recs.iter().find(|r| r.name == name))
        .collect::<Option<_>>()
        .ok_or_else(|| KernelError::operational("missing recursor in export".into()))
}

fn compare_member(names: &[NameNode], expected: &ConstInfo, actual: &ConstInfo) -> R<()> {
    lenient::observe(actual);
    if expected != actual && !lenient::skip(Check::ExportedMembers) {
        return err(format!(
            "exported member '{}' differs from the generated one",
            crate::env::name_string(names, actual.name)
        ));
    }
    Ok(())
}

/// Run add_inductive_fn on a validated partition of types and constructors.
/// The shape supplies names and types. Counts, flags, and recursors are derived.
fn derive_members(
    env: &mut Env,
    opts: Options,
    types: &[ConstInfo],
    ctors: &[ConstInfo],
    rec_names: &[N],
    elim_param: Option<N>,
    num_nested: u32,
) -> R<Vec<ConstInfo>> {
    let ctor_infos = ctors.iter().map(|c| (c.name, c)).collect();
    let mut a = new_admission(env, opts, types, ctors)?;
    let num_params = a.nparams as u32;
    checked(Check::UniformOccurrences, a.check_uniform_ind_occs())?;
    a.check_inductive_types(types)?;
    let is_rec = a.is_rec();
    let mut members = Vec::with_capacity(types.len() + ctors.len() + rec_names.len());
    for (k, t) in types.iter().enumerate() {
        let member = ConstInfo {
            kind: ConstKind::Induct {
                num_params,
                num_indices: a.nindices[k] as u32,
                all: a.names.clone(),
                ctors: a.ctor_names[k].clone(),
                is_rec,
                num_nested,
            },
            ..t.clone()
        };
        a.env.add(member.clone());
        members.push(member);
    }
    a.check_constructors(&ctor_infos)?;
    for c in ctors {
        let ConstKind::Ctor { induct, cidx, .. } = c.kind else {
            unreachable!("validated constructor")
        };
        let mut arity = 0u32;
        let mut it = c.ty;
        while let ExprNode::Pi(_, b) = a.node(it) {
            it = b;
            arity += 1;
        }
        let num_fields = arity
            .checked_sub(num_params)
            .ok_or_else(|| KernelError::operational("constructor is missing parameters".into()))?;
        let member = ConstInfo {
            kind: ConstKind::Ctor {
                induct,
                cidx,
                num_params,
                num_fields,
            },
            ..c.clone()
        };
        a.env.add(member.clone());
        members.push(member);
    }
    if !a.elim_only_at_universe_zero()? {
        let p = elim_param
            .filter(|p| !a.lparams.contains(p))
            .ok_or_else(|| {
                KernelError::operational("exported recursor lacks the elimination universe".into())
            })?;
        a.elim_param = Some(p);
        a.elim_level = a.env.store.levels.param(p);
    }
    a.init_k_target();
    a.mk_rec_infos(types)?;
    for rec in a.mk_recursors(rec_names)? {
        a.env.add(rec.clone());
        members.push(rec);
    }
    let rules = a.check_recursors(rec_names);
    checked(Check::RecursorRules, rules)?;
    Ok(members)
}

fn new_admission<'a>(
    env: &'a mut Env,
    opts: Options,
    types: &[ConstInfo],
    ctors: &[ConstInfo],
) -> R<Admit<'a>> {
    let lparams = &types[0].lparams;
    let ConstKind::Induct { num_params, .. } = types[0].kind else {
        return err("expected an inductive type");
    };
    let names: Vec<_> = types.iter().map(|t| t.name).collect();
    let ctor_names = types
        .iter()
        .map(|t| match &t.kind {
            ConstKind::Induct { ctors, .. } => ctors.clone(),
            _ => unreachable!("validated inductive type"),
        })
        .collect();
    let levels = lparams.iter().map(|&p| env.store.levels.param(p)).collect();
    let ctor_types = ctors.iter().map(|c| (c.name, c.ty)).collect();
    Ok(Admit {
        env,
        opts,
        lparams: lparams.clone(),
        levels,
        nparams: num_params as usize,
        names,
        ctor_names,
        ctor_types,
        params: vec![],
        ind_consts: vec![],
        nindices: vec![],
        result_level: ZERO,
        is_not_zero: false,
        elim_level: ZERO,
        elim_param: None,
        k_target: false,
        rec_infos: vec![],
    })
}
