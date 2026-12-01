//! Replay the canonical recursor construction for singleton direct inductives.
use rustc_hash::FxHashSet;
use vlean_cert::{ArrayNode, ExprNode, Id, LevelNode, RuleInstance, SlotKind, SlotRole};
use vlean_hash as hash;

use crate::ranked::{Fact as RankedFact, Facts};
use crate::structural::{Fact, Structural};
use crate::{canonical, number, require, Error, Result, Stores};

pub(crate) struct Block {
    pub inductive: Id,
    pub recursor: Id,
    pub levels: Id,
    ctor_array: Id,
    rec_const: Id,
    proposition: bool,
    pub constructors: Vec<Constructor>,
}

pub(crate) struct Constructor {
    pub slot: Id,
    pub rhs: Id,
    pub recursive: bool,
    pub field: Option<Id>,
    entry: Id,
}

fn entries(stores: &Stores<'_>, mut id: Id) -> Result<Vec<Id>> {
    let mut entries = Vec::new();
    while let ArrayNode::Snoc { prefix, entry } = stores.expression_arrays.get(id)?.node {
        entries.push(entry);
        id = prefix;
    }
    entries.reverse();
    Ok(entries)
}

impl Block {
    pub fn read(stores: &Stores<'_>, row: &RuleInstance) -> Result<Self> {
        let n = |key| number(&row.fields, key);
        let (inductive, recursor) = (n("c"), n("r"));
        let ind = stores.slots.get(inductive)?;
        require(
            matches!(expr(stores, ind.ty)?, ExprNode::Sort { .. }),
            "direct inductive type must be a sort",
        )?;
        let ctor_array = n("ctors");
        let constructors = entries(stores, ctor_array)?;
        let rules = entries(stores, n("rules"))?;
        require(
            !constructors.is_empty() && constructors.len() == rules.len(),
            "direct inductive member counts",
        )?;
        let levels = n("levels");
        let self_node = ExprNode::Const {
            slot: inductive,
            levels,
        };
        let constructors = constructors
            .into_iter()
            .zip(rules)
            .map(|(entry, rhs)| {
                let ExprNode::Const { slot, .. } = *expr(stores, entry)? else {
                    return Err(Error("direct constructor list requires constants".into()));
                };
                let ty = expr(stores, stores.slots.get(slot)?.ty)?;
                let (recursive, field) = if let ExprNode::Pi { domain, body } = *ty {
                    require(
                        *expr(stores, body)? == self_node,
                        "incorrect direct constructor result",
                    )?;
                    (domain == body, (domain != body).then_some(domain))
                } else {
                    require(*ty == self_node, "incorrect nullary constructor type")?;
                    (false, None)
                };
                require(
                    row.rule != "adm-direct-prop" || field.is_none(),
                    "external fields in proposition-valued blocks",
                )?;
                Ok(Constructor {
                    slot,
                    rhs,
                    recursive,
                    field,
                    entry,
                })
            })
            .collect::<Result<_>>()?;
        Ok(Self {
            inductive,
            recursor,
            levels,
            ctor_array,
            rec_const: n("rec"),
            proposition: row.rule == "adm-direct-prop",
            constructors,
        })
    }

    pub fn address_roles(&self) -> impl Iterator<Item = (Id, u64, u64)> + '_ {
        [(self.inductive, 0, 0), (self.recursor, 2, 0)]
            .into_iter()
            .chain(
                self.constructors
                    .iter()
                    .enumerate()
                    .map(|(i, ctor)| (ctor.slot, 1, i as u64)),
            )
    }

    fn eliminates_large(&self) -> bool {
        !self.proposition || self.constructors.len() == 1
    }

    pub fn k(&self) -> bool {
        self.proposition
            && matches!(
                self.constructors.as_slice(),
                [Constructor {
                    recursive: false,
                    field: None,
                    ..
                }]
            )
    }

    pub fn validate(
        &self,
        stores: &Stores<'_>,
        structural: &Structural,
        facts: &Facts,
        first: u64,
        rank: u64,
    ) -> Result<()> {
        let ind = stores.slots.get(self.inductive)?;
        let rec = stores.slots.get(self.recursor)?;
        let empty = hash::axiom_set(&[])?;
        let large = self.eliminates_large();
        for (id, role, _) in self.address_roles() {
            let slot = stores.slots.get(id)?;
            let kind = match role {
                0 => SlotKind::Inductive,
                1 => SlotKind::Constructor,
                2 => SlotKind::Recursor,
                _ => unreachable!(),
            };
            require(
                slot.kind == kind
                    && slot.u == ind.u + u64::from(role == 2 && large)
                    && slot.value.is_none()
                    && slot.role == SlotRole::Admitted { rank }
                    && canonical(stores.axioms.get(slot.ax)?.digest)? == empty,
                "incorrect direct inductive member interface",
            )?;
        }
        let ExprNode::Sort { level } = *expr(stores, ind.ty)? else {
            unreachable!("checked direct inductive type");
        };
        structural.premise(if self.proposition {
            Fact::Zero(level)
        } else {
            Fact::Pos(level)
        })?;
        universe_array(stores, structural, self.levels, ind.u, 0)?;
        require(
            canonical(rec.name)? == hash::name_str(&canonical(ind.name)?, "rec")?,
            "incorrect direct recursor name",
        )?;
        let call_levels = constant(stores, self.rec_const, self.recursor)?;
        universe_array(stores, structural, call_levels, rec.u, 0)?;

        let (motive, mut rest) = pi(stores, rec.ty)?;
        let (major, elim) = pi(stores, motive)?;
        let shifted = constant(stores, major, self.inductive)?;
        universe_array(stores, structural, shifted, ind.u, u64::from(large))?;
        let ExprNode::Sort { level } = *expr(stores, elim)? else {
            return Err(Error("direct motive must return a sort".into()));
        };
        require(
            stores.levels.get(level)?.node
                == if large {
                    LevelNode::Param { index: 0 }
                } else {
                    LevelNode::Zero
                },
            "direct motive universe",
        )?;

        let mut seen = FxHashSet::from_iter([ind.name, rec.name]);
        let n = self.constructors.len() as u64;
        for (j, ctor) in self.constructors.iter().enumerate() {
            let j = j as u64;
            require(
                seen.insert(stores.slots.get(ctor.slot)?.name),
                "duplicate direct constructor name",
            )?;
            structural.premise(Fact::Get(self.ctor_array, j, ctor.entry))?;
            require(
                constant(stores, ctor.entry, ctor.slot)? == shifted,
                "direct constructor universe shift",
            )?;

            let (minor, next) = pi(stores, rest)?;
            rest = next;
            let binder = ctor.recursive || ctor.field.is_some();
            facts.recursor_check(
                RankedFact::DirectRuleCheck([
                    self.rec_const,
                    ctor.entry,
                    ctor.rhs,
                    n,
                    u64::from(binder),
                ]),
                rank,
            )?;
            let (result, domain) = if binder {
                let (field, body) = pi(stores, minor)?;
                if ctor.recursive {
                    let (ih, result) = pi(stores, body)?;
                    require(field == major, "direct recursive minor field")?;
                    let (motive, field_var) = app(stores, ih)?;
                    bvar(stores, motive, j + 1)?;
                    bvar(stores, field_var, 0)?;
                    (result, field)
                } else {
                    let original = ctor.field.expect("nonrecursive constructor field");
                    facts.ctor_field(self.inductive, ctor.slot, original, first)?;
                    structural.premise(Fact::LInst(original, shifted, field))?;
                    (body, field)
                }
            } else {
                (minor, major)
            };
            let (motive, result) = app(stores, result)?;
            bvar(
                stores,
                motive,
                j + u64::from(binder) + u64::from(ctor.recursive),
            )?;
            if binder {
                let (ctor_const, field) = app(stores, result)?;
                require(ctor_const == ctor.entry, "direct minor constructor")?;
                bvar(stores, field, u64::from(ctor.recursive))?;
            } else {
                require(result == ctor.entry, "direct minor constructor")?;
            }

            let mut tail = ctor.rhs;
            for _ in 0..=n {
                tail = lambda(stores, tail)?.1;
            }
            structural.premise(Fact::LamPrefix(rec.ty, ctor.rhs, n + 1, tail))?;
            if binder {
                let (binder_domain, body) = lambda(stores, tail)?;
                require(binder_domain == domain, "direct rule field domain")?;
                let left = if ctor.recursive {
                    let (left, call) = app(stores, body)?;
                    structural.premise(Fact::BvarApp(call, self.rec_const, 0, n + 2))?;
                    left
                } else {
                    body
                };
                let (minor, arg) = app(stores, left)?;
                bvar(stores, minor, n - j)?;
                bvar(stores, arg, 0)?;
            } else {
                bvar(stores, tail, n - 1 - j)?;
            }
        }

        let (domain, body) = pi(stores, rest)?;
        require(domain == major, "direct recursor major domain")?;
        let (motive, major) = app(stores, body)?;
        bvar(stores, motive, n + 1)?;
        bvar(stores, major, 0)
    }
}

fn universe_array(
    stores: &Stores<'_>,
    structural: &Structural,
    levels: Id,
    len: u64,
    start: u64,
) -> Result<()> {
    require(
        stores.level_arrays.get(levels)?.len == len,
        "incorrect direct universe arity",
    )?;
    structural.premise(Fact::LevelParams(levels, start))
}

fn expr<'a>(stores: &Stores<'a>, id: Id) -> Result<&'a ExprNode> {
    Ok(&stores.expressions.get(id)?.node)
}

fn constant(stores: &Stores<'_>, expr_id: Id, expected: Id) -> Result<Id> {
    match *expr(stores, expr_id)? {
        ExprNode::Const { slot, levels } if slot == expected => Ok(levels),
        _ => Err(Error("incorrect constant in direct recursor".into())),
    }
}

fn pi(stores: &Stores<'_>, id: Id) -> Result<(Id, Id)> {
    match *expr(stores, id)? {
        ExprNode::Pi { domain, body } => Ok((domain, body)),
        _ => Err(Error("expected Pi in direct recursor".into())),
    }
}

fn lambda(stores: &Stores<'_>, id: Id) -> Result<(Id, Id)> {
    match *expr(stores, id)? {
        ExprNode::Lam { domain, body } => Ok((domain, body)),
        _ => Err(Error("expected lambda in direct recursor rule".into())),
    }
}

fn app(stores: &Stores<'_>, id: Id) -> Result<(Id, Id)> {
    match *expr(stores, id)? {
        ExprNode::App { function, argument } => Ok((function, argument)),
        _ => Err(Error("expected application in direct recursor".into())),
    }
}

fn bvar(stores: &Stores<'_>, id: Id, index: u64) -> Result<()> {
    require(
        *expr(stores, id)? == ExprNode::Bvar { index },
        "incorrect bound variable in direct recursor",
    )
}
