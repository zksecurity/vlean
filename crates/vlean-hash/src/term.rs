//! Recursive levels and expressions with normal and block-relative hashing (section 4).
//!
//! References to the members of the block being defined are written symbolically
//! ([`Expr::Member`]), because their addresses depend on the block's address, which depends on the
//! block's content. In block-relative mode a reference to an inductive type of the block hashes as
//! `EXPR_SELF`; in normal mode every member reference hashes as a constant with the member's
//! address.

use crate::inductive::{bind_block, interface_root, Member};
use crate::{
    block_address, constructor_info, expr_app, expr_bvar, expr_const, expr_lam, expr_let, expr_nat,
    expr_pi, expr_proj, expr_self, expr_sort, expr_str, inductive_info, level_imax, level_list,
    level_max, level_param, level_succ, level_zero, member_address, recursor_info, role, Digest,
    IndSpec, RecRule, RecursorInfo, Result,
};

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Level {
    Zero,
    Succ(Box<Level>),
    Max(Box<Level>, Box<Level>),
    IMax(Box<Level>, Box<Level>),
    Param(u64),
}

impl Level {
    pub fn digest(&self) -> Result<Digest> {
        Ok(match self {
            Level::Zero => level_zero(),
            Level::Succ(l) => level_succ(&l.digest()?),
            Level::Max(a, b) => level_max(&a.digest()?, &b.digest()?),
            Level::IMax(a, b) => level_imax(&a.digest()?, &b.digest()?),
            Level::Param(i) => level_param(*i)?,
        })
    }
}

pub fn levels_digest(us: &[Level]) -> Result<Digest> {
    level_list(&us.iter().map(Level::digest).collect::<Result<Vec<_>>>()?)
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Expr {
    BVar(u64),
    FVar(u64, Box<Expr>),
    Sort(Level),
    Const(Digest, Vec<Level>),
    /// A member of the block being defined: role, i, j (section 5.2).
    Member(u64, u64, u64, Vec<Level>),
    App(Box<Expr>, Box<Expr>),
    Lam(Box<Expr>, Box<Expr>),
    Pi(Box<Expr>, Box<Expr>),
    Let(Box<Expr>, Box<Expr>, Box<Expr>),
    Proj(Digest, u64, Box<Expr>),
    /// Decimal numeral.
    Nat(String),
    Str(String),
    /// Metadata wrapper; hashed as the wrapped expression.
    MData(Box<Expr>),
}

/// How references to the members of the current block are hashed.
#[derive(Clone, Copy, Debug)]
pub enum Mode<'a> {
    /// No block in scope: a `Member` reference panics.
    Plain,
    /// `DESIGN.md` section 8.14 operands use addressed constants and structural free variables.
    Judgment,
    /// Hashing the content of the block: inductive types become `EXPR_SELF`, other members are an
    /// error (constructor and recursor types cannot mention them).
    BlockRelative,
    /// Types and rules in the block's interface commitment.
    Interface,
    /// Normal mode inside the block's infos: members are constants of their addresses.
    Normal(&'a Digest),
}

impl Mode<'_> {
    fn reference(self, member: Member) -> Result<Digest> {
        match self {
            Self::Normal(block) => member_address(block, member.role, member.i, member.j),
            Self::Interface => member.reference(),
            _ => unreachable!("expected block interface hashing mode"),
        }
    }
}

impl Expr {
    pub fn digest(&self) -> Result<Digest> {
        self.digest_in(Mode::Plain)
    }

    pub fn digest_in(&self, mode: Mode) -> Result<Digest> {
        let d = |e: &Expr| e.digest_in(mode);
        Ok(match self {
            Expr::BVar(i) => expr_bvar(*i)?,
            Expr::FVar(level, ty) => match mode {
                Mode::Judgment => crate::expr_fvar(*level, &d(ty)?)?,
                _ => return Err(crate::HashError::FreeVariableInClosedHash),
            },
            Expr::Sort(l) => expr_sort(&l.digest()?),
            Expr::Const(a, us) => expr_const(a, &levels_digest(us)?),
            Expr::Member(r, i, j, us) => match mode {
                Mode::Judgment => return Err(crate::HashError::MemberInJudgment),
                Mode::Plain => panic!("block member reference outside a block"),
                Mode::BlockRelative => {
                    assert_eq!(
                        *r,
                        role::INDUCTIVE,
                        "block content mentions a non-type member"
                    );
                    assert_eq!(*j, 0);
                    expr_self(*i, &levels_digest(us)?)?
                }
                Mode::Normal(_) | Mode::Interface => expr_const(
                    &mode.reference(Member {
                        role: *r,
                        i: *i,
                        j: *j,
                    })?,
                    &levels_digest(us)?,
                ),
            },
            Expr::App(f, a) => expr_app(&d(f)?, &d(a)?),
            Expr::Lam(t, b) => expr_lam(&d(t)?, &d(b)?),
            Expr::Pi(t, b) => expr_pi(&d(t)?, &d(b)?),
            Expr::Let(t, v, b) => expr_let(&d(t)?, &d(v)?, &d(b)?),
            Expr::Proj(s, i, e) => expr_proj(s, *i, &d(e)?)?,
            Expr::Nat(n) => expr_nat(n)?,
            Expr::Str(s) => expr_str(s)?,
            Expr::MData(e) => d(e)?,
        })
    }
}

#[derive(Clone, Debug)]
pub struct Inductive {
    pub name: Digest,
    pub ty: Expr,
    pub num_indices: u64,
    pub is_rec: bool,
    pub ctors: Vec<Constructor>,
    pub rec: Recursor,
}

#[derive(Clone, Debug)]
pub struct Constructor {
    pub name: Digest,
    pub ty: Expr,
    pub num_fields: u64,
}

#[derive(Clone, Debug)]
pub struct Recursor {
    pub name: Digest,
    pub u: u64,
    pub ty: Expr,
    pub num_indices: u64,
    pub num_motives: u64,
    pub num_minors: u64,
    pub k: bool,
    pub rules: Vec<(RuleConstructor, u64, Expr)>,
}

#[derive(Clone, Copy, Debug)]
pub enum RuleConstructor {
    Member { i: u64, j: u64 },
    External(Digest),
}

#[derive(Clone, Debug)]
pub struct Block {
    pub u: u64,
    pub num_params: u64,
    pub types: Vec<Inductive>,
    pub auxiliary: Vec<Recursor>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MemberDigests {
    pub role: u64,
    pub i: u64,
    pub j: u64,
    pub address: Digest,
    pub info: Digest,
}

impl Block {
    pub fn address(&self) -> Result<Digest> {
        let relative = self.members_in(Mode::Interface)?;
        let items = relative
            .iter()
            .map(|item| {
                Member {
                    role: item.role,
                    i: item.i,
                    j: item.j,
                }
                .interface(item.info)
            })
            .collect::<Result<Vec<_>>>()?;
        Ok(bind_block(self.structure()?, interface_root(&items)?))
    }

    fn structure(&self) -> Result<Digest> {
        let specs = self
            .types
            .iter()
            .map(|t| {
                Ok(IndSpec {
                    name: t.name,
                    ty: t.ty.digest_in(Mode::BlockRelative)?,
                    ctors: t
                        .ctors
                        .iter()
                        .map(|c| Ok((c.name, c.ty.digest_in(Mode::BlockRelative)?)))
                        .collect::<Result<_>>()?,
                })
            })
            .collect::<Result<Vec<_>>>()?;
        block_address(self.u, self.num_params, &specs)
    }

    /// All members in the order: inductive types, constructors, recursors.
    pub fn members(&self) -> Result<Vec<MemberDigests>> {
        self.members_in(Mode::Normal(&self.address()?))
    }

    fn members_in(&self, mode: Mode<'_>) -> Result<Vec<MemberDigests>> {
        let mut out = vec![];
        for (i, t) in self.types.iter().enumerate() {
            let i = i as u64;
            out.push(MemberDigests {
                role: role::INDUCTIVE,
                i,
                j: 0,
                address: mode.reference(Member {
                    role: role::INDUCTIVE,
                    i,
                    j: 0,
                })?,
                info: inductive_info(
                    &t.name,
                    self.u,
                    self.num_params,
                    t.num_indices,
                    t.ctors.len() as u64,
                    t.is_rec,
                    &t.ty.digest_in(mode)?,
                )?,
            });
        }
        for (i, t) in self.types.iter().enumerate() {
            for (j, c) in t.ctors.iter().enumerate() {
                let (i, j) = (i as u64, j as u64);
                out.push(MemberDigests {
                    role: role::CONSTRUCTOR,
                    i,
                    j,
                    address: mode.reference(Member {
                        role: role::CONSTRUCTOR,
                        i,
                        j,
                    })?,
                    info: constructor_info(
                        &c.name,
                        self.u,
                        self.num_params,
                        c.num_fields,
                        &c.ty.digest_in(mode)?,
                    )?,
                });
            }
        }
        for (i, r) in self
            .types
            .iter()
            .map(|t| &t.rec)
            .chain(&self.auxiliary)
            .enumerate()
        {
            let i = i as u64;
            let rules = r
                .rules
                .iter()
                .map(|(ctor, nfields, rhs)| {
                    Ok(RecRule {
                        ctor: match *ctor {
                            RuleConstructor::Member { i, j } => mode.reference(Member {
                                role: role::CONSTRUCTOR,
                                i,
                                j,
                            })?,
                            RuleConstructor::External(address) => address,
                        },
                        nfields: *nfields,
                        rhs: rhs.digest_in(mode)?,
                    })
                })
                .collect::<Result<Vec<_>>>()?;
            out.push(MemberDigests {
                role: role::RECURSOR,
                i,
                j: 0,
                address: mode.reference(Member {
                    role: role::RECURSOR,
                    i,
                    j: 0,
                })?,
                info: recursor_info(&RecursorInfo {
                    name: r.name,
                    u: r.u,
                    num_params: self.num_params,
                    num_indices: r.num_indices,
                    num_motives: r.num_motives,
                    num_minors: r.num_minors,
                    k: r.k,
                    ty: r.ty.digest_in(mode)?,
                    rules,
                })?,
            });
        }
        Ok(out)
    }
}
