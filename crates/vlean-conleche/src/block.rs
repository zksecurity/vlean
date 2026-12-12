//! The block records the nested rule reads (`fv/Spec/Rules/Families/Block.lean`,
//! `fv/Spec/Rules/Families/NestedPublicData.lean`).

use crate::vlean::{DeclName, Expr};
use crate::{add, len, Nat};

/// fv/Spec/Rules/Families/Block.lean Constant
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct Constant {
    pub index: Nat,
    pub name: DeclName,
    pub ty: Expr,
}

/// fv/Spec/Rules/Families/Block.lean Constructor
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct Constructor {
    pub constant: Constant,
    pub num_fields: Nat,
    pub rhs: Expr,
}

/// fv/Spec/Rules/Families/Block.lean Member
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct Member {
    pub former: Constant,
    pub num_indices: Nat,
    pub ctors: Vec<Constructor>,
    pub recursor: Constant,
    pub is_k: bool,
}

/// fv/Spec/Rules/Families/Block.lean Block
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct Block {
    pub num_universes: Nat,
    pub num_params: Nat,
    pub members: Vec<Member>,
    pub recursive: bool,
    pub large: bool,
}

/// fv/Spec/Rules/Families/Block.lean Position
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Position {
    Former(Nat),
    Ctor(Nat, Nat),
    Recursor(Nat),
}

/// fv/Spec/Rules/Families/Block.lean ReservedRole
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct ReservedRole {
    pub nat_address: bool,
    pub nat_ctor_address: Option<bool>,
    pub bool_ctor_address: Option<bool>,
    pub string_address: Option<crate::context::StringPin>,
    pub nat_op_class: Nat,
}

/// fv/Spec/Rules/Families/Block.lean Roles
pub type Roles<'a> = &'a dyn Fn(&Block, Position) -> Option<ReservedRole>;

/// fv/Spec/Rules/Families/Block.lean Entry
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct Entry {
    pub constant: Constant,
    pub position: Position,
    pub universes: Nat,
}

fn nat(i: usize) -> Nat {
    len(i)
}

impl Block {
    // fv/Spec/Rules/Families/Block.lean Block.formers
    pub fn formers(&self) -> Vec<Entry> {
        self.members
            .iter()
            .enumerate()
            .map(|(i, m)| Entry {
                constant: m.former.clone(),
                position: Position::Former(nat(i)),
                universes: self.num_universes,
            })
            .collect()
    }

    // fv/Spec/Rules/Families/Block.lean Block.constructors
    pub fn constructors(&self) -> Vec<Entry> {
        self.members
            .iter()
            .enumerate()
            .flat_map(|(i, m)| {
                m.ctors.iter().enumerate().map(move |(k, c)| Entry {
                    constant: c.constant.clone(),
                    position: Position::Ctor(nat(i), nat(k)),
                    universes: self.num_universes,
                })
            })
            .collect()
    }

    // fv/Spec/Rules/Families/Block.lean Block.recursors
    pub fn recursors(&self) -> Vec<Entry> {
        self.members
            .iter()
            .enumerate()
            .map(|(i, m)| Entry {
                constant: m.recursor.clone(),
                position: Position::Recursor(nat(i)),
                universes: add(self.num_universes, Nat::from(self.large)),
            })
            .collect()
    }

    // fv/Spec/Rules/Families/Block.lean Block.entries
    pub fn entries(&self) -> Vec<Entry> {
        let mut out = self.formers();
        out.extend(self.constructors());
        out.extend(self.recursors());
        out
    }

    // fv/Spec/Rules/Families/Block.lean Block.recPrefix
    pub fn rec_prefix(&self) -> Nat {
        add(
            add(self.num_params, len(self.members.len())),
            len(self.constructors().len()),
        )
    }
}

impl Member {
    // fv/Spec/Rules/Families/Block.lean Member.eta
    pub fn eta(&self, b: &Block) -> bool {
        self.num_indices == 0 && self.ctors.len() == 1 && !b.recursive
    }
}

impl Entry {
    // fv/Spec/Rules/Families/Block.lean Entry.kind
    pub fn kind(&self) -> crate::context::SlotKind {
        use crate::context::SlotKind;
        match self.position {
            Position::Former(_) => SlotKind::Other,
            Position::Ctor(..) => SlotKind::CtorSlot,
            Position::Recursor(_) => SlotKind::RecursorSlot,
        }
    }
}

/// fv/Spec/Rules/Families/NestedPublicData.lean SourceMember
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct SourceMember {
    pub former: Constant,
    pub num_indices: Nat,
    pub ctors: Vec<Constant>,
}

/// fv/Spec/Rules/Families/NestedPublicData.lean SourceGroup
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct SourceGroup {
    pub num_params: Nat,
    pub num_universes: Nat,
    pub members: Vec<SourceMember>,
    pub recursive: bool,
}

impl SourceGroup {
    // fv/Spec/Rules/Families/NestedPublicData.lean SourceGroup.ofBlock
    pub fn of_block(b: &Block) -> SourceGroup {
        SourceGroup {
            num_params: b.num_params,
            num_universes: b.num_universes,
            members: b
                .members
                .iter()
                .map(|m| SourceMember {
                    former: m.former.clone(),
                    num_indices: m.num_indices,
                    ctors: m.ctors.iter().map(|c| c.constant.clone()).collect(),
                })
                .collect(),
            recursive: b.recursive,
        }
    }
}

/// fv/Spec/Rules/Families/NestedPublicData.lean RuleRecord
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct RuleRecord {
    pub ctor: Nat,
    pub num_fields: Nat,
    pub rhs: Expr,
}

/// fv/Spec/Rules/Families/NestedPublicData.lean RecursorRecord
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct RecursorRecord {
    pub constant: Constant,
    pub num_indices: Nat,
    pub rules: Vec<RuleRecord>,
}

/// fv/Spec/Rules/Families/NestedPublicData.lean PublicBlock
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct PublicBlock {
    pub original: Block,
    pub auxiliary: Vec<RecursorRecord>,
}

impl PublicBlock {
    // fv/Spec/Rules/Families/NestedPublicData.lean PublicBlock.recursors
    pub fn recursors(&self) -> Vec<RecursorRecord> {
        let mut out: Vec<RecursorRecord> = self
            .original
            .members
            .iter()
            .map(|m| RecursorRecord {
                constant: m.recursor.clone(),
                num_indices: m.num_indices,
                rules: m
                    .ctors
                    .iter()
                    .map(|k| RuleRecord {
                        ctor: k.constant.index,
                        num_fields: k.num_fields,
                        rhs: k.rhs.clone(),
                    })
                    .collect(),
            })
            .collect();
        out.extend(self.auxiliary.iter().cloned());
        out
    }

    // fv/Spec/Rules/Families/NestedPublicData.lean PublicBlock.recPrefix
    pub fn rec_prefix(&self) -> Nat {
        let rs = self.recursors();
        let rules = rs.iter().fold(0, |n, r| add(n, len(r.rules.len())));
        add(add(self.original.num_params, len(rs.len())), rules)
    }

    // fv/Spec/Rules/Families/NestedPublicData.lean PublicBlock.constants
    pub fn constants(&self) -> Vec<Constant> {
        let mut out: Vec<Constant> = self
            .original
            .entries()
            .into_iter()
            .map(|e| e.constant)
            .collect();
        out.extend(self.auxiliary.iter().map(|r| r.constant.clone()));
        out
    }
}

// fv/Spec/Rules/Families/NestedPublicData.lean fieldPiSpine
pub fn field_pi_spine(e: &Expr) -> (Vec<Expr>, Expr) {
    let mut ds = Vec::new();
    let mut cur = e;
    while let Expr::Pi(a, body) = cur {
        ds.push((**a).clone());
        cur = body;
    }
    (ds, cur.clone())
}
