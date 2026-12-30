//! Hashing the terms of an export, and finding the constants they mention.
use super::*;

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
    Types(&'a HashMap<Digest, u64>),
    /// The interfaces of a block refer to its members symbolically.
    Members(&'a HashMap<Digest, Digest>),
}
impl Own<'_> {
    fn contains(self, name: &Digest) -> bool {
        match self {
            Self::None => false,
            Self::Types(types) => types.contains_key(name),
            Self::Members(references) => references.contains_key(name),
        }
    }
}

pub(super) struct Terms<'a> {
    export: &'a Export,
    addresses: &'a HashMap<Digest, Digest>,
    own: Own<'a>,
    params: &'a [u32],
    memo: &'a mut Memo,
    /// Digests of the terms that mention `own`.
    own_terms: FxHashMap<u32, Digest>,
}

impl<'a> Terms<'a> {
    pub(super) fn new(
        export: &'a Export,
        addresses: &'a HashMap<Digest, Digest>,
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

    pub(super) fn reference(&self, name: Digest) -> Result<Digest> {
        let own = match self.own {
            Own::Members(references) => references.get(&name),
            Own::None | Own::Types(_) => None,
        };
        own.or_else(|| self.addresses.get(&name))
            .copied()
            .ok_or_eyre("unresolved declaration dependency")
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
                    h::level_param(position.ok_or_eyre("unbound universe")? as u64)?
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
            let child = |id: &u32| self.known(*id).ok_or_eyre("subterm not hashed");
            let value = match expr {
                ExprRecord::BVar(i) => h::expr_bvar(*i)?,
                ExprRecord::Sort(level) => h::expr_sort(&self.level(*level)?),
                ExprRecord::Const(name, us) => self.constant(export.name(*name)?, us)?,
                ExprRecord::App(f, x) => h::expr_app(&child(f)?, &child(x)?),
                ExprRecord::Lam(ty, body) => h::expr_lam(&child(ty)?, &child(body)?),
                ExprRecord::Pi(ty, body) => h::expr_pi(&child(ty)?, &child(body)?),
                ExprRecord::Let {
                    ty, value, body, ..
                } => h::expr_let(&child(ty)?, &child(value)?, &child(body)?),
                ExprRecord::Proj(owner, index, x) => {
                    let owner = export.name(*owner)?;
                    ensure!(
                        !matches!(self.own, Own::Types(types) if types.contains_key(&owner)),
                        "block-relative projection owner"
                    );
                    h::expr_proj(&self.reference(owner)?, *index, &child(x)?)?
                }
                ExprRecord::Nat(n) => h::expr_nat(n)?,
                ExprRecord::Str(s) => h::expr_str(s)?,
                ExprRecord::MData(x) => child(x)?,
            };
            let mentions_own = match constant_of(expr) {
                Some(name) => self.own.contains(&export.name(name)?),
                None => false,
            } || subterms(expr).any(|x| self.own_terms.contains_key(&x));
            if mentions_own {
                self.own_terms.insert(id, value);
            } else {
                self.memo.expressions.insert(id, value);
            }
        }
        self.known(id).ok_or_eyre("term not hashed")
    }

    fn known(&self, id: u32) -> Option<Digest> {
        let shared = self.memo.expressions.get(&id);
        shared.or_else(|| self.own_terms.get(&id)).copied()
    }

    fn constant(&mut self, name: Digest, us: &[u32]) -> Result<Digest> {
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
            .ok_or_else(|| eyre!("unknown level {id}"))
    }
    fn expression(&self, id: u32) -> Result<&ExprRecord> {
        self.expressions
            .get(&id)
            .ok_or_else(|| eyre!("unknown expression {id}"))
    }

    /// The constants and projection owners in the terms at `roots`, each once. The terms must
    /// bind their universes in `params`.
    pub(super) fn constants(
        &self,
        roots: impl IntoIterator<Item = u32>,
        params: &[u32],
    ) -> Result<Vec<Digest>> {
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
        let mut seen = HashSet::from([0]);
        while let Some(id) = levels.pop() {
            if !seen.insert(id) {
                continue;
            }
            let level = self.level(id)?;
            if let LevelRecord::Param(p) = level {
                ensure!(params.contains(&p), "unbound universe");
            }
            levels.extend(sublevels(level));
        }
        let mut seen = HashSet::new();
        found.retain(|name| seen.insert(*name));
        found.into_iter().map(|name| self.name(name)).collect()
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
fn constant_of(expr: &ExprRecord) -> Option<u32> {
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
