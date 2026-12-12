//! The recorder's terms as the Lean rule's terms (`fv/Spec/Rules/Term.lean`): a constant is its
//! slot (the export name index), a universe parameter its position in the declaration's
//! parameters, and binder names, binder information and metadata are dropped, as the kernel and
//! the certificate store drop them.

use std::collections::{BTreeSet, HashMap};
use std::rc::Rc;

use num_traits::ToPrimitive;
use vlean_conleche::expr::NatLit;
use vlean_conleche::vlean::{DeclName, Expr as VExpr, Level as VLevel};
use vlean_export::NameNode;

use crate::env::Env;
use crate::expr::{ExprNode, E, N};
use crate::level::{LevelNode, L};

/// A term the rule's encoding cannot represent.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Unencodable(pub String);

pub type T<X> = Result<X, Unencodable>;

fn fail<X>(m: impl Into<String>) -> T<X> {
    Err(Unencodable(m.into()))
}

/// A constant's slot.
pub fn slot(n: N) -> u64 {
    u64::from(n)
}

/// Converts the terms of one universe scope, sharing converted subterms.
pub struct Scope<'a> {
    env: &'a Env,
    params: Vec<N>,
    memo: HashMap<E, Rc<VExpr>>,
    /// Every constant (and projection structure) the converted terms mention.
    pub mentions: BTreeSet<N>,
}

impl<'a> Scope<'a> {
    pub fn new(env: &'a Env, params: &[N]) -> Scope<'a> {
        Scope {
            env,
            params: params.to_vec(),
            memo: HashMap::new(),
            mentions: BTreeSet::new(),
        }
    }

    pub fn level(&self, l: L) -> T<VLevel> {
        let ls = &self.env.store.levels;
        Ok(match ls.node(l) {
            LevelNode::Zero => VLevel::Zero,
            LevelNode::Param(n) => match self.params.iter().position(|p| *p == n) {
                Some(i) => VLevel::Param(i as u64),
                None => return fail("unbound universe parameter"),
            },
            LevelNode::Succ(a) => VLevel::Succ(Box::new(self.level(a)?)),
            LevelNode::Max(a, b) => VLevel::Max(Box::new(self.level(a)?), Box::new(self.level(b)?)),
            LevelNode::IMax(a, b) => {
                VLevel::IMax(Box::new(self.level(a)?), Box::new(self.level(b)?))
            }
        })
    }

    pub fn expr(&mut self, e: E) -> T<Rc<VExpr>> {
        if let Some(x) = self.memo.get(&e) {
            return Ok(x.clone());
        }
        let x = match self.env.store.node(e) {
            ExprNode::BVar(i) => VExpr::BVar(u64::from(i)),
            ExprNode::FVar(_) => return fail("free variable in an exported term"),
            ExprNode::Sort(l) => VExpr::Sort(self.level(l)?),
            ExprNode::Const(n, ll) => {
                self.mentions.insert(n);
                let us = self
                    .env
                    .store
                    .llist(ll)
                    .to_vec()
                    .into_iter()
                    .map(|l| self.level(l))
                    .collect::<T<Vec<_>>>()?;
                VExpr::Const(slot(n), us)
            }
            ExprNode::App(f, a) => VExpr::App(self.expr(f)?, self.expr(a)?),
            ExprNode::Lam(a, b) => VExpr::Lam(self.expr(a)?, self.expr(b)?),
            ExprNode::Pi(a, b) => VExpr::Pi(self.expr(a)?, self.expr(b)?),
            ExprNode::Let(t, v, b) => VExpr::LetE(self.expr(t)?, self.expr(v)?, self.expr(b)?),
            ExprNode::Proj(n, i, t) => {
                self.mentions.insert(n);
                VExpr::Proj(slot(n), u64::from(i), self.expr(t)?)
            }
            ExprNode::NatLit(i) => match self.env.store.nats[i as usize].to_u128() {
                Some(v) => VExpr::NatLit(NatLit::from_u128(v)),
                None => return fail("a natural literal above 2^128"),
            },
            ExprNode::StrLit(i) => VExpr::StrLit(self.env.store.strs[i as usize].clone()),
        };
        let x = Rc::new(x);
        self.memo.insert(e, x.clone());
        Ok(x)
    }

    /// The term itself rather than its shared handle.
    pub fn owned(&mut self, e: E) -> T<VExpr> {
        Ok((*self.expr(e)?).clone())
    }
}

/// A declared name, as con-leche compares names.
pub fn decl_name(env: &Env, n: N) -> T<DeclName> {
    let mut parts = vec![];
    let mut cur = n;
    loop {
        match &env.names[cur as usize] {
            NameNode::Anon => break,
            NameNode::Str(p, s) => {
                parts.push(Err(s.clone()));
                cur = *p;
            }
            NameNode::Num(p, s) => {
                let Ok(k) = s.parse::<u64>() else {
                    return fail("a numeric name component above 2^64");
                };
                parts.push(Ok(k));
                cur = *p;
            }
        }
    }
    Ok(parts
        .into_iter()
        .rev()
        .fold(DeclName::Anonymous, |acc, p| match p {
            Ok(k) => acc.num(k),
            Err(s) => acc.str(&s),
        }))
}
