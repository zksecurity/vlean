//! Selector groups: several row-local rule AIRs compiled into one AIR (DESIGN.md section 8.13).
//!
//! Every row of a group belongs to at most one member, named by a boolean selector column. The
//! member's `valid` column *is* its selector. The member's other columns share one column pool,
//! except provider multiplicity columns, which stay dedicated to their member. The group is built
//! from the members' `Spec`s, so the members' constraints and interactions are not restated.
//!
//! Every member constraint `gate * (left * right - target)` becomes `sel_i * gate' * (left' *
//! right' - target')`, where `'` replaces `valid` by one and moves columns to the group layout.
//! When that has degree 4 (a non-constant gate over a genuine product), the product is moved into
//! an auxiliary column `q`: `sel_i * (left' * right' - q) = 0` and `sel_i * gate' * (q - target')
//! = 0`, both of degree 3. Product slots are shared between members, because every constraint
//! that reads a slot is scoped by the selector of the member using it.
//!
//! Invariant (the soundness argument of the construction): on a row with `sel_i = 1` the member's
//! complete constraint set holds over that row with `valid = 1`, exactly as in the standalone AIR,
//! and the member's interactions carry the same messages and counts as on a standalone row; on
//! every other row every constraint of the member is multiplied by `sel_i = 0` and every one of
//! its interaction counts is zero. Rows of a member are therefore exactly valid rows of the
//! standalone AIR, which suffices for row-local AIRs because their constraints read one row only.

use std::collections::BTreeMap;

use super::*;

/// One rewritten member constraint: `sel_member * gate * (left * right - target) = 0`.
#[derive(Clone, Debug)]
struct Scoped {
    member: usize,
    gate: E,
    left: E,
    right: E,
    target: E,
}

/// One member interaction with its count `[sel *] count`.
#[derive(Clone, Debug)]
struct GroupInteraction {
    member: usize,
    bus: Bus,
    message: Vec<E>,
    scope: Option<usize>,
    count: E,
    kind: InteractionKind,
}

/// Where each member column lives in the group, and the member's auxiliary products in slot order.
#[derive(Clone, Debug)]
struct Layout {
    columns: Vec<usize>,
    products: Vec<(E, E)>,
}

#[derive(Debug)]
pub(crate) struct Group {
    pub name: String,
    members: Vec<Spec>,
    layouts: Vec<Layout>,
    aux: usize,
    width: usize,
    constraints: Vec<Scoped>,
    /// Multiplicity columns with the selector that must be one when they are non-zero.
    multiplicities: Vec<(usize, usize)>,
    interactions: Vec<GroupInteraction>,
}

/// The member's validity flag is the first column of every `Spec` (`Spec::new`).
const VALID: usize = 0;

/// A member-local expression rewritten for a member row: `valid` is replaced by the constant one
/// and every other column is moved to its group column. Like terms are merged and zero
/// coefficients dropped, so that a constant result has no terms.
fn on_member(e: &E, columns: &[usize]) -> E {
    let mut offset = e.offset;
    let mut terms: BTreeMap<usize, F> = BTreeMap::new();
    for &(cell, coefficient) in &e.terms {
        let Cell::Local(k) = cell else {
            unreachable!("group members are row-local")
        };
        if k == VALID {
            offset += coefficient;
        } else {
            *terms.entry(columns[k]).or_insert(F::ZERO) += coefficient;
        }
    }
    E {
        offset,
        terms: terms
            .into_iter()
            .filter(|(_, coefficient)| *coefficient != F::ZERO)
            .map(|(k, coefficient)| (Cell::Local(k), coefficient))
            .collect(),
    }
}

fn is_constant(e: &E) -> bool {
    e.terms.is_empty()
}

/// A canonical key of a rewritten expression, used to share one auxiliary product column between
/// equal products of one member.
fn key(e: &E) -> (u32, Vec<(usize, u32)>) {
    (
        e.offset.as_canonical_u32(),
        e.terms
            .iter()
            .map(|&(cell, coefficient)| {
                let Cell::Local(k) = cell else { unreachable!() };
                (k, coefficient.as_canonical_u32())
            })
            .collect(),
    )
}

fn selector(member: usize) -> E {
    E::cell(Cell::Local(member))
}

/// Panic unless `spec` reads only its own row: no next-row or public cell, no boundary or
/// transition constraint, no public values, and `valid` in column zero.
fn check_row_local(spec: &Spec) {
    let local = |e: &E| {
        e.terms
            .iter()
            .all(|(cell, _)| matches!(cell, Cell::Local(_)))
    };
    assert!(
        spec.public == 0,
        "group member {} has public values; only row-local rule AIRs can be grouped",
        spec.name
    );
    assert!(
        matches!(&spec.columns[VALID], Column::Input(name) if name == "valid")
            && key(&spec.valid) == (0, vec![(VALID, 1)]),
        "group member {} does not have `valid` in column zero",
        spec.name
    );
    for constraint in &spec.constraints {
        assert!(
            matches!(constraint.row, Row::Every)
                && [
                    &constraint.gate,
                    &constraint.left,
                    &constraint.right,
                    &constraint.target
                ]
                .into_iter()
                .all(local),
            "group member {} has a constraint that is not row-local",
            spec.name
        );
    }
    for interaction in &spec.interactions {
        assert!(
            interaction.message.iter().all(local) && local(&interaction.count),
            "group member {} has an interaction that is not row-local",
            spec.name
        );
    }
    for column in &spec.columns {
        let exprs: Vec<&E> = match column {
            Column::Input(_) | Column::Mult => vec![],
            Column::Record(_, e, _)
            | Column::Zero(e)
            | Column::Inverse(e)
            | Column::Low(e)
            | Column::High(e) => vec![e],
            Column::Product(x, y) | Column::Smaller(x, y) => vec![x, y],
            Column::Compress(inputs, _) => inputs.0.iter().chain(&inputs.1).collect(),
            Column::NextRow(_) => panic!(
                "group member {} reads the next row; only row-local rule AIRs can be grouped",
                spec.name
            ),
        };
        assert!(
            exprs.into_iter().all(local),
            "group member {} has a witness column that is not row-local",
            spec.name
        );
    }
}

impl Group {
    /// Group the given row-local members. Panics on a member that is not row-local.
    pub fn new(name: impl Into<String>, members: Vec<Spec>) -> Self {
        let name = name.into();
        assert!(!members.is_empty(), "group {name} has no members");
        for member in &members {
            check_row_local(member);
        }
        let n = members.len();
        let shared = |spec: &Spec| {
            spec.columns
                .iter()
                .enumerate()
                .filter(|&(k, column)| k != VALID && !matches!(column, Column::Mult))
                .count()
        };
        let pool = members.iter().map(shared).max().unwrap();
        // Layout: selectors, shared pool, dedicated multiplicities, auxiliary product slots.
        let mut next_mult = n + pool;
        let mut layouts = Vec::with_capacity(n);
        for (i, member) in members.iter().enumerate() {
            let mut next_shared = n;
            let columns = member
                .columns
                .iter()
                .enumerate()
                .map(|(k, column)| {
                    let counter = if k == VALID {
                        return i;
                    } else if matches!(column, Column::Mult) {
                        &mut next_mult
                    } else {
                        &mut next_shared
                    };
                    *counter += 1;
                    *counter - 1
                })
                .collect();
            layouts.push(Layout {
                columns,
                products: vec![],
            });
        }
        let aux_base = next_mult;

        let mut constraints = Vec::new();
        let mut multiplicities = Vec::new();
        let mut interactions = Vec::new();
        for (i, member) in members.iter().enumerate() {
            let columns = layouts[i].columns.clone();
            let multiplicity_columns: Vec<usize> = member
                .columns
                .iter()
                .enumerate()
                .filter(|(_, column)| matches!(column, Column::Mult))
                .map(|(k, _)| columns[k])
                .collect();
            let mut products: Vec<(E, E)> = Vec::new();
            let mut product_slots = BTreeMap::new();
            for constraint in &member.constraints {
                let gate = on_member(&constraint.gate, &columns);
                let left = on_member(&constraint.left, &columns);
                let right = on_member(&constraint.right, &columns);
                let target = on_member(&constraint.target, &columns);
                if is_constant(&gate) && gate.offset == F::ZERO {
                    // Vacuous on every row with valid = 1, e.g. `(1 - valid) * mult = 0`.
                    // Off-member rows are covered by the group's own constraints.
                    continue;
                }
                if [&gate, &left, &right, &target].into_iter().all(is_constant)
                    && gate.offset * (left.offset * right.offset - target.offset) == F::ZERO
                {
                    // Identically zero once valid = 1, e.g. `valid * (valid - 1) = 0`.
                    continue;
                }
                if is_constant(&gate) || is_constant(&left) || is_constant(&right) {
                    // sel * const * (quadratic) or sel * linear * (linear): degree at most 3.
                    constraints.push(Scoped {
                        member: i,
                        gate,
                        left,
                        right,
                        target,
                    });
                    continue;
                }
                // A genuine product under a non-constant gate: route the product through an
                // auxiliary column q, defined on member rows only. `place` computes q before the
                // multiplicity filler runs, so q must not read a multiplicity column.
                let mults = &multiplicity_columns;
                assert!(
                    [&left, &right].into_iter().all(|e| e
                        .terms
                        .iter()
                        .all(|(cell, _)| !matches!(cell, Cell::Local(k) if mults.contains(k)))),
                    "{}: an auxiliary product reads a multiplicity column",
                    member.name
                );
                let mut operands = [key(&left), key(&right)];
                operands.sort();
                let slot = *product_slots.entry(operands).or_insert_with(|| {
                    products.push((left.clone(), right.clone()));
                    products.len() - 1
                });
                let q = E::cell(Cell::Local(aux_base + slot));
                constraints.push(Scoped {
                    member: i,
                    gate,
                    left: q,
                    right: c(1),
                    target,
                });
            }
            for (slot, (left, right)) in products.iter().enumerate() {
                constraints.push(Scoped {
                    member: i,
                    gate: c(1),
                    left: left.clone(),
                    right: right.clone(),
                    target: E::cell(Cell::Local(aux_base + slot)),
                });
            }
            layouts[i].products = products;
            for interaction in &member.interactions {
                let message = interaction
                    .message
                    .iter()
                    .map(|e| on_member(e, &columns))
                    .collect();
                let (scope, count) = match interaction.kind {
                    InteractionKind::Provider => {
                        // The count stays a bare multiplicity column, so that the multiplicity
                        // filler recognises it; `(1 - sel) * mult = 0` scopes it.
                        let [(Cell::Local(m), coefficient)] = interaction.count.terms[..] else {
                            panic!("{}: provider count is not a column", member.name)
                        };
                        assert!(
                            coefficient == F::ONE
                                && interaction.count.offset == F::ZERO
                                && matches!(member.columns[m], Column::Mult),
                            "{}: provider count is not a multiplicity column",
                            member.name
                        );
                        multiplicities.push((i, columns[m]));
                        (None, E::cell(Cell::Local(columns[m])))
                    }
                    InteractionKind::Lookup | InteractionKind::FixedProvider => {
                        // `sel * count`: zero off-member, the member's count on member rows.
                        // The member's boolean constraint on the count is among its constraints.
                        let count = on_member(&interaction.count, &columns);
                        if is_constant(&count) {
                            (None, selector(i).scale_by(count.offset))
                        } else {
                            (Some(i), count)
                        }
                    }
                };
                interactions.push(GroupInteraction {
                    member: i,
                    bus: interaction.bus,
                    message,
                    scope,
                    count,
                    kind: interaction.kind,
                });
            }
        }
        let aux = layouts.iter().map(|l| l.products.len()).max().unwrap();
        Self {
            name,
            members,
            layouts,
            aux,
            width: aux_base + aux,
            constraints,
            multiplicities,
            interactions,
        }
    }

    pub fn members(&self) -> &[Spec] {
        &self.members
    }

    pub fn width(&self) -> usize {
        self.width
    }

    fn aux_base(&self) -> usize {
        self.width - self.aux
    }

    /// The member whose selector scopes the `k`-th interaction, in evaluation order.
    pub fn interaction_member(&self, k: usize) -> usize {
        self.interactions[k].member
    }

    /// Place a member row, produced by the member's own `Spec::witness`, into the group layout
    /// and fill the member's auxiliary product columns.
    pub fn place(&self, member: usize, values: &[F]) -> Vec<F> {
        let layout = &self.layouts[member];
        assert_eq!(values.len(), layout.columns.len());
        let mut row = vec![F::ZERO; self.width];
        for (&column, &value) in layout.columns.iter().zip(values) {
            row[column] = value;
        }
        let base = self.aux_base();
        for (j, (left, right)) in layout.products.iter().enumerate() {
            let get = |e: &E| {
                e.eval(|cell| match cell {
                    Cell::Local(k) => row[k],
                    _ => unreachable!(),
                })
            };
            row[base + j] = get(left) * get(right);
        }
        row
    }
}

/// Concrete evaluation of a group on one row, for tests: which constraints fail and what each
/// interaction counts. Mirrors `eval` term by term.
#[cfg(test)]
impl Group {
    fn get(row: &[F], e: &E) -> F {
        e.eval(|cell| match cell {
            Cell::Local(k) => row[k],
            _ => unreachable!(),
        })
    }

    /// The constraints that fail on `row`: `selector i`, `selector sum`, `multiplicity M of
    /// member`, or `member constraint` of a named member.
    pub fn failures(&self, row: &[F]) -> Vec<String> {
        let mut out = Vec::new();
        let mut sum = F::ZERO;
        for (i, member) in self.members.iter().enumerate() {
            if row[i] * (row[i] - F::ONE) != F::ZERO {
                out.push(format!("selector {}", member.name));
            }
            sum += row[i];
        }
        if sum * (sum - F::ONE) != F::ZERO {
            out.push("selector sum".into());
        }
        for &(i, m) in &self.multiplicities {
            if (F::ONE - row[i]) * row[m] != F::ZERO {
                out.push(format!("multiplicity {m} of {}", self.members[i].name));
            }
        }
        for c in &self.constraints {
            let get = |e| Self::get(row, e);
            let value =
                row[c.member] * get(&c.gate) * (get(&c.left) * get(&c.right) - get(&c.target));
            if value != F::ZERO {
                out.push(format!(
                    "member constraint of {}",
                    self.members[c.member].name
                ));
            }
        }
        out
    }

    /// The member and concrete count of every interaction on `row`, in evaluation order.
    pub fn counts(&self, row: &[F]) -> Vec<(usize, F)> {
        self.interactions
            .iter()
            .map(|interaction| {
                let count = Self::get(row, &interaction.count);
                let scope = interaction.scope.map_or(F::ONE, |i| row[i]);
                (interaction.member, scope * count)
            })
            .collect()
    }

    /// Group column of each column of member `i`.
    pub fn member_columns(&self, i: usize) -> &[usize] {
        &self.layouts[i].columns
    }

    /// The dedicated multiplicity columns of member `i`.
    pub fn multiplicity_columns(&self, i: usize) -> Vec<usize> {
        self.multiplicities
            .iter()
            .filter(|&&(member, _)| member == i)
            .map(|&(_, m)| m)
            .collect()
    }

    /// The bus of every interaction, in evaluation order.
    pub fn buses(&self) -> Vec<u16> {
        self.interactions.iter().map(|i| i.bus.index()).collect()
    }
}

impl E {
    fn scale_by(mut self, factor: F) -> Self {
        self.offset *= factor;
        for (_, coefficient) in &mut self.terms {
            *coefficient *= factor;
        }
        self
    }
}

impl BaseAir<F> for Group {
    fn width(&self) -> usize {
        self.width
    }
}

impl BaseAirWithPublicValues<F> for Group {}

impl PartitionedBaseAir<F> for Group {}

impl<AB: AirBuilder<F = F> + InteractionBuilder> Air<AB> for Group {
    fn eval(&self, builder: &mut AB) {
        let main = builder.main();
        let local = main.row_slice(0).unwrap();
        let eval = |e: &E| e.symbolic::<AB>(&local, &[], &[]);
        let sel = |i: usize| -> AB::Expr { local[i].into() };
        let n = self.members.len();

        // Each selector is boolean and at most one is set.
        let mut sum = AB::Expr::ZERO;
        for i in 0..n {
            builder.assert_zero(sel(i) * (sel(i) - AB::Expr::ONE));
            sum += sel(i);
        }
        builder.assert_zero(sum.clone() * (sum - AB::Expr::ONE));
        // A multiplicity is zero off its member's rows.
        for &(i, m) in &self.multiplicities {
            builder.assert_zero((AB::Expr::ONE - sel(i)) * local[m].into());
        }
        // Member constraints, each scoped by its member's selector.
        for c in &self.constraints {
            builder.assert_zero(
                sel(c.member) * eval(&c.gate) * (eval(&c.left) * eval(&c.right) - eval(&c.target)),
            );
        }
        for interaction in &self.interactions {
            let index = interaction.bus.index();
            let message = interaction.message.iter().map(eval);
            let mut count = eval(&interaction.count);
            if let Some(i) = interaction.scope {
                count = sel(i) * count;
            }
            match interaction.kind {
                InteractionKind::Provider => {
                    LookupBus::new(index).add_key_with_lookups(builder, message, count)
                }
                InteractionKind::Lookup => {
                    LookupBus::new(index).lookup_key(builder, message, count)
                }
                InteractionKind::FixedProvider => {
                    PermutationCheckBus::new(index).receive(builder, message, count);
                }
            }
        }
    }
}
