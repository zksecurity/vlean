//! Hashing the terms of an export, and finding the constants they mention.
use super::error::{Error, Result};
use super::{Export, NameId};
use crate::{ExprRecord, LevelRecord};
use rustc_hash::{FxHashMap, FxHashSet};
use std::collections::HashMap;
use vlean_hash::{self as h, Digest};

/// Digests of terms and levels under one universe parameter list.
struct Memo {
    expressions: FxHashMap<u32, Digest>,
    levels: FxHashMap<u32, Digest>,
}
impl Default for Memo {
    fn default() -> Self {
        Self {
            expressions: FxHashMap::default(),
            levels: FxHashMap::from_iter([(0, h::level_zero())]),
        }
    }
}

/// Digests shared by all declarations, by universe parameter list. A block is hashed before its
/// members have addresses, so no term in here mentions it.
#[derive(Default)]
pub(super) struct Memos(HashMap<Vec<u32>, Memo>);

/// What the members of the inductive block being hashed hash as. Every other constant hashes as
/// its address.
#[derive(Clone, Copy)]
pub(super) enum Own<'a> {
    /// No block is being hashed.
    None,
    /// The structure of a block refers to its types by position.
    Types(&'a FxHashMap<NameId, u64>),
    /// The interfaces of a block refer to its members symbolically.
    Members(&'a FxHashMap<NameId, Digest>),
}
impl Own<'_> {
    fn contains(self, name: NameId) -> bool {
        match self {
            Self::None => false,
            Self::Types(types) => types.contains_key(&name),
            Self::Members(references) => references.contains_key(&name),
        }
    }
}

pub(super) struct Terms<'a> {
    export: &'a Export,
    addresses: &'a FxHashMap<NameId, Digest>,
    own: Own<'a>,
    params: &'a [u32],
    memo: &'a mut Memo,
    /// Digests of the terms that mention `own`.
    own_terms: FxHashMap<u32, Digest>,
}

impl<'a> Terms<'a> {
    pub(super) fn new(
        export: &'a Export,
        addresses: &'a FxHashMap<NameId, Digest>,
        own: Own<'a>,
        params: &'a [u32],
        memos: &'a mut Memos,
    ) -> Self {
        Self {
            export,
            addresses,
            own,
            params,
            memo: memos.0.entry(params.to_vec()).or_default(),
            own_terms: FxHashMap::default(),
        }
    }

    pub(super) fn reference(&self, name: NameId) -> Result<Digest> {
        let own = match self.own {
            Own::Members(references) => references.get(&name),
            Own::None | Own::Types(_) => None,
        };
        own.or_else(|| self.addresses.get(&name))
            .copied()
            .ok_or_else(|| Error::invalid("unresolved declaration dependency"))
    }

    fn level(&mut self, id: u32) -> Result<Digest> {
        let mut stack = vec![(id, false)];
        while let Some((id, children_done)) = stack.pop() {
            if self.memo.levels.contains_key(&id) {
                continue;
            }
            let level = self.export.level(id)?;
            if !children_done {
                stack.push((id, true));
                stack.extend(sublevels(level).map(|child| (child, false)));
                continue;
            }
            let known = &self.memo.levels;
            let value = match level {
                LevelRecord::Param(p) => {
                    let position = self.params.iter().position(|x| *x == p);
                    let position = position.ok_or_else(|| Error::invalid("unbound universe"))?;
                    h::level_param(position as u64)?
                }
                LevelRecord::Succ(a) => h::level_succ(&known[&a]),
                LevelRecord::Max(a, b) => h::level_max(&known[&a], &known[&b]),
                LevelRecord::IMax(a, b) => h::level_imax(&known[&a], &known[&b]),
            };
            self.memo.levels.insert(id, value);
        }
        Ok(self.memo.levels[&id])
    }

    pub(super) fn expr(&mut self, id: u32) -> Result<Digest> {
        let export = self.export;
        let mut stack = vec![(id, false)];
        while let Some((id, children_done)) = stack.pop() {
            if self.known(id).is_some() {
                continue;
            }
            let expr = export.expression(id)?;
            if !children_done {
                stack.push((id, true));
                stack.extend(subterms(expr).map(|child| (child, false)));
                continue;
            }
            let child = |id: &u32| {
                self.known(*id)
                    .ok_or_else(|| Error::invalid("subterm not hashed"))
            };
            let value = match expr {
                ExprRecord::BVar(i) => h::expr_bvar(*i)?,
                ExprRecord::Sort(level) => h::expr_sort(&self.level(*level)?),
                ExprRecord::Const(name, us) => self.constant(*name, us)?,
                ExprRecord::App(f, x) => h::expr_app(&child(f)?, &child(x)?),
                ExprRecord::Lam(ty, body) => h::expr_lam(&child(ty)?, &child(body)?),
                ExprRecord::Pi(ty, body) => h::expr_pi(&child(ty)?, &child(body)?),
                ExprRecord::Let {
                    ty, value, body, ..
                } => h::expr_let(&child(ty)?, &child(value)?, &child(body)?),
                ExprRecord::Proj(owner, index, x) => {
                    if matches!(self.own, Own::Types(types) if types.contains_key(owner)) {
                        return Err(Error::invalid("block-relative projection owner"));
                    }
                    h::expr_proj(&self.reference(*owner)?, *index, &child(x)?)?
                }
                ExprRecord::Nat(n) => h::expr_nat(n)?,
                ExprRecord::Str(s) => h::expr_str(s)?,
                ExprRecord::MData(x) => child(x)?,
            };
            let mentions_own = constant_of(expr).is_some_and(|name| self.own.contains(name))
                || subterms(expr).any(|x| self.own_terms.contains_key(&x));
            if mentions_own {
                self.own_terms.insert(id, value);
            } else {
                self.memo.expressions.insert(id, value);
            }
        }
        self.known(id)
            .ok_or_else(|| Error::invalid("term not hashed"))
    }

    fn known(&self, id: u32) -> Option<Digest> {
        let shared = self.memo.expressions.get(&id);
        shared.or_else(|| self.own_terms.get(&id)).copied()
    }

    fn constant(&mut self, name: NameId, us: &[u32]) -> Result<Digest> {
        let us = us
            .iter()
            .map(|&level| self.level(level))
            .collect::<Result<Vec<_>>>()?;
        let us = h::level_list(&us)?;
        if let Own::Types(types) = self.own {
            if let Some(&position) = types.get(&name) {
                return Ok(h::expr_self(position, &us)?);
            }
        }
        Ok(h::expr_const(&self.reference(name)?, &us))
    }
}

impl Export {
    fn level(&self, id: u32) -> Result<LevelRecord> {
        self.levels
            .get(&id)
            .copied()
            .ok_or_else(|| Error::invalid(format!("unknown level {id}")))
    }
    fn expression(&self, id: u32) -> Result<&ExprRecord> {
        self.expressions
            .get(&id)
            .ok_or_else(|| Error::invalid(format!("unknown expression {id}")))
    }

    /// The constants and projection owners in the terms at `roots`, each once. The terms must
    /// bind their universes in `params`.
    pub fn constants(
        &self,
        roots: impl IntoIterator<Item = u32>,
        params: &[u32],
    ) -> Result<Vec<NameId>> {
        let mut found = Vec::new();
        let mut levels = Vec::new();
        let mut stack: Vec<_> = roots.into_iter().collect();
        let mut seen = FxHashSet::default();
        while let Some(id) = stack.pop() {
            if !seen.insert(id) {
                continue;
            }
            let expr = self.expression(id)?;
            match expr {
                ExprRecord::Const(_, us) => levels.extend_from_slice(us),
                ExprRecord::Sort(level) => levels.push(*level),
                _ => {}
            }
            found.extend(constant_of(expr));
            stack.extend(subterms(expr));
        }
        // Level zero has no row.
        let mut seen = FxHashSet::from_iter([0]);
        while let Some(id) = levels.pop() {
            if !seen.insert(id) {
                continue;
            }
            let level = self.level(id)?;
            if let LevelRecord::Param(p) = level {
                if !params.contains(&p) {
                    return Err(Error::invalid("unbound universe"));
                }
            }
            levels.extend(sublevels(level));
        }
        let mut seen = FxHashSet::default();
        found.retain(|name| seen.insert(*name));
        for &name in &found {
            let _ = self.name(name)?;
        }
        Ok(found)
    }
}

fn sublevels(level: LevelRecord) -> impl Iterator<Item = u32> {
    let children = match level {
        LevelRecord::Param(_) => [None; 2],
        LevelRecord::Succ(a) => [Some(a), None],
        LevelRecord::Max(a, b) | LevelRecord::IMax(a, b) => [Some(a), Some(b)],
    };
    children.into_iter().flatten()
}

/// The constant or projection owner that a term names itself, outside its subterms.
fn constant_of(expr: &ExprRecord) -> Option<NameId> {
    match *expr {
        ExprRecord::Const(name, _) | ExprRecord::Proj(name, ..) => Some(name),
        _ => None,
    }
}

fn subterms(expr: &ExprRecord) -> impl Iterator<Item = u32> {
    let children = match *expr {
        ExprRecord::BVar(_)
        | ExprRecord::Sort(_)
        | ExprRecord::Const(..)
        | ExprRecord::Nat(_)
        | ExprRecord::Str(_) => [None; 3],
        ExprRecord::App(a, b) | ExprRecord::Lam(a, b) | ExprRecord::Pi(a, b) => {
            [Some(a), Some(b), None]
        }
        ExprRecord::Let {
            ty, value, body, ..
        } => [Some(ty), Some(value), Some(body)],
        ExprRecord::Proj(_, _, x) | ExprRecord::MData(x) => [Some(x), None, None],
    };
    children.into_iter().flatten()
}
