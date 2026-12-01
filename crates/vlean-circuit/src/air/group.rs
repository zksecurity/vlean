use std::collections::BTreeMap;

use super::*;

#[derive(Clone, Debug)]
struct Scoped {
    member: usize,
    #[cfg_attr(not(test), allow(dead_code))]
    kind: Origin,
    gate: E,
    left: E,
    right: E,
    target: E,
}

#[derive(Clone, Copy, Debug)]
#[cfg_attr(not(test), allow(dead_code))]
enum Origin {
    Member(usize),
    ProductUse(usize, usize),
    ProductDefinition(usize),
}

#[derive(Clone, Debug)]
struct GroupInteraction {
    member: usize,
    bus: Bus,
    message: Vec<E>,
    scope: Option<usize>,
    witness_gate: Option<E>,
    count: E,
    kind: InteractionKind,
}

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
    multiplicities: Vec<(usize, usize)>,
    interactions: Vec<GroupInteraction>,
}

const VALID: usize = 0;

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
            | Column::Bit(e, _)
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

fn canonical(e: &E) -> (F, BTreeMap<usize, F>) {
    let mut terms: BTreeMap<usize, F> = BTreeMap::new();
    for &(cell, coefficient) in &e.terms {
        let Cell::Local(k) = cell else {
            unreachable!("group members are row-local")
        };
        *terms.entry(k).or_insert(F::ZERO) += coefficient;
    }
    terms.retain(|_, coefficient| *coefficient != F::ZERO);
    (e.offset, terms)
}

fn check_multiplicity_guard(group: &str, spec: &Spec, index: usize) {
    let constraint = &spec.constraints[index];
    let (offset, gate) = canonical(&constraint.gate);
    let guard_gate = offset != F::ZERO
        && gate.len() == 1
        && gate
            .get(&VALID)
            .is_some_and(|&coefficient| coefficient == -offset);
    let (left_offset, left) = canonical(&constraint.left);
    let left: Vec<(usize, F)> = left.into_iter().collect();
    let guarded = match left[..] {
        [(m, coefficient)] if left_offset == F::ZERO && coefficient == F::ONE => Some(m),
        _ => None,
    };
    let is_constant_value = |e: &E, value: F| {
        let (offset, terms) = canonical(e);
        terms.is_empty() && offset == value
    };
    let provider_count = |m: usize| {
        matches!(spec.columns[m], Column::Mult)
            && spec.interactions.iter().any(|interaction| {
                matches!(interaction.kind, InteractionKind::Provider)
                    && canonical(&interaction.count) == (F::ZERO, BTreeMap::from([(m, F::ONE)]))
            })
    };
    assert!(
        guard_gate
            && guarded.is_some_and(provider_count)
            && is_constant_value(&constraint.right, F::ONE)
            && is_constant_value(&constraint.target, F::ZERO),
        "group {group}: member {} constraint {index} vanishes at valid = 1 but is not the \
         multiplicity guard of one of its providers: {constraint:?}",
        spec.name
    );
}

fn check_padding(group: &str, spec: &Spec) {
    let empty = Inputs::default();
    let row = spec.witness(&empty, &empty, &Records::default(), &[], false);
    let get = |e: &E| {
        e.eval(|cell| match cell {
            Cell::Local(k) => row[k],
            _ => unreachable!("group members are row-local"),
        })
    };
    assert!(
        row[VALID] == F::ZERO,
        "group {group}: the padding row of member {} has valid set",
        spec.name
    );
    for (index, constraint) in spec.constraints.iter().enumerate() {
        let value = get(&constraint.gate)
            * (get(&constraint.left) * get(&constraint.right) - get(&constraint.target));
        assert!(
            value == F::ZERO,
            "group {group}: the padding row of member {} violates its constraint {index}: \
             {constraint:?}",
            spec.name
        );
    }
    for (index, interaction) in spec.interactions.iter().enumerate() {
        assert!(
            get(&interaction.count) == F::ZERO,
            "group {group}: the padding row of member {} has a non-zero count on its \
             interaction {index} (bus {:?})",
            spec.name,
            interaction.bus
        );
    }
}

impl Group {
    pub fn new(name: impl Into<String>, members: Vec<Spec>) -> Self {
        let name = name.into();
        assert!(!members.is_empty(), "group {name} has no members");
        for member in &members {
            check_row_local(member);
            check_padding(&name, member);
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
            for (index, constraint) in member.constraints.iter().enumerate() {
                let gate = on_member(&constraint.gate, &columns);
                let left = on_member(&constraint.left, &columns);
                let right = on_member(&constraint.right, &columns);
                let target = on_member(&constraint.target, &columns);
                if is_constant(&gate) && gate.offset == F::ZERO {
                    check_multiplicity_guard(&name, member, index);
                    continue;
                }
                if [&gate, &left, &right, &target].into_iter().all(is_constant)
                    && gate.offset * (left.offset * right.offset - target.offset) == F::ZERO
                {
                    continue;
                }
                if is_constant(&gate) || is_constant(&left) || is_constant(&right) {
                    constraints.push(Scoped {
                        member: i,
                        kind: Origin::Member(index),
                        gate,
                        left,
                        right,
                        target,
                    });
                    continue;
                }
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
                    kind: Origin::ProductUse(index, slot),
                    gate,
                    left: q,
                    right: c(1),
                    target,
                });
            }
            for (slot, (left, right)) in products.iter().enumerate() {
                constraints.push(Scoped {
                    member: i,
                    kind: Origin::ProductDefinition(slot),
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
                    witness_gate: interaction
                        .witness_gate
                        .as_ref()
                        .map(|e| on_member(e, &columns)),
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

    pub fn interaction_member(&self, k: usize) -> usize {
        self.interactions[k].member
    }

    pub fn provider_enabled(&self, k: usize, row: &[F]) -> bool {
        row[self.interaction_member(k)] == F::ONE
            && self.interactions[k]
                .witness_gate
                .as_ref()
                .unwrap()
                .enabled_on(row)
    }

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

#[cfg(test)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Label {
    Selector(usize),
    SelectorSum,
    Multiplicity {
        member: usize,
        column: usize,
    },
    Member {
        member: usize,
        index: usize,
    },
    ProductUse {
        member: usize,
        index: usize,
        slot: usize,
    },
    ProductDefinition {
        member: usize,
        slot: usize,
    },
}

#[cfg(test)]
impl Label {
    pub fn member_constraint(&self) -> Option<usize> {
        match *self {
            Label::Member { member, .. }
            | Label::ProductUse { member, .. }
            | Label::ProductDefinition { member, .. } => Some(member),
            _ => None,
        }
    }
}

#[cfg(test)]
impl Group {
    fn get(row: &[F], e: &E) -> F {
        e.eval(|cell| match cell {
            Cell::Local(k) => row[k],
            _ => unreachable!(),
        })
    }

    pub fn labels(&self) -> Vec<Label> {
        let n = self.members.len();
        (0..n)
            .map(Label::Selector)
            .chain([Label::SelectorSum])
            .chain(
                self.multiplicities
                    .iter()
                    .map(|&(member, column)| Label::Multiplicity { member, column }),
            )
            .chain(self.constraints.iter().map(|c| match c.kind {
                Origin::Member(index) => Label::Member {
                    member: c.member,
                    index,
                },
                Origin::ProductUse(index, slot) => Label::ProductUse {
                    member: c.member,
                    index,
                    slot,
                },
                Origin::ProductDefinition(slot) => Label::ProductDefinition {
                    member: c.member,
                    slot,
                },
            }))
            .collect()
    }

    pub fn values(&self, row: &[F]) -> Vec<F> {
        let n = self.members.len();
        let sum: F = row[..n].iter().copied().sum();
        let mut out: Vec<F> = row[..n].iter().map(|&s| s * (s - F::ONE)).collect();
        out.push(sum * (sum - F::ONE));
        out.extend(
            self.multiplicities
                .iter()
                .map(|&(i, m)| (F::ONE - row[i]) * row[m]),
        );
        out.extend(self.constraints.iter().map(|c| {
            let get = |e| Self::get(row, e);
            row[c.member] * get(&c.gate) * (get(&c.left) * get(&c.right) - get(&c.target))
        }));
        out
    }

    pub fn failures(&self, row: &[F]) -> Vec<Label> {
        self.labels()
            .into_iter()
            .zip(self.values(row))
            .filter(|(_, value)| *value != F::ZERO)
            .map(|(label, _)| label)
            .collect()
    }

    pub fn gate_and_target(&self, k: usize, row: &[F]) -> (F, F) {
        let n = self.members.len();
        let c = &self.constraints[k - n - 1 - self.multiplicities.len()];
        (Self::get(row, &c.gate), Self::get(row, &c.target))
    }

    pub fn product(&self, member: usize, slot: usize, row: &[F]) -> (usize, F) {
        let (left, right) = &self.layouts[member].products[slot];
        (
            self.aux_base() + slot,
            Self::get(row, left) * Self::get(row, right),
        )
    }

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

    pub fn interaction_values(&self, row: &[F]) -> Vec<(u16, Vec<F>, F, &'static str)> {
        self.interactions
            .iter()
            .zip(self.counts(row))
            .map(|(interaction, (_, count))| {
                (
                    interaction.bus.index(),
                    interaction
                        .message
                        .iter()
                        .map(|e| Self::get(row, e))
                        .collect(),
                    count,
                    match interaction.kind {
                        InteractionKind::Lookup => "lookup",
                        InteractionKind::Provider => "provider",
                        InteractionKind::FixedProvider => "fixed provider",
                    },
                )
            })
            .collect()
    }

    pub fn member_columns(&self, i: usize) -> &[usize] {
        &self.layouts[i].columns
    }

    pub fn multiplicity_columns(&self, i: usize) -> Vec<usize> {
        self.multiplicities
            .iter()
            .filter(|&&(member, _)| member == i)
            .map(|&(_, m)| m)
            .collect()
    }

    pub fn member_values(&self, i: usize, row: &[F]) -> Vec<F> {
        let mut values: Vec<F> = self.layouts[i].columns.iter().map(|&k| row[k]).collect();
        values[VALID] = F::ONE;
        values
    }

    pub fn standalone_failures(&self, i: usize, values: &[F]) -> Vec<usize> {
        let get = |e: &E| {
            e.eval(|cell| match cell {
                Cell::Local(k) => values[k],
                _ => unreachable!(),
            })
        };
        self.members[i]
            .constraints
            .iter()
            .enumerate()
            .filter(|(_, c)| {
                get(&c.gate) * (get(&c.left) * get(&c.right) - get(&c.target)) != F::ZERO
            })
            .map(|(index, _)| index)
            .collect()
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

        let mut sum = AB::Expr::ZERO;
        for i in 0..n {
            builder.assert_zero(sel(i) * (sel(i) - AB::Expr::ONE));
            sum += sel(i);
        }
        builder.assert_zero(sum.clone() * (sum - AB::Expr::ONE));
        for &(i, m) in &self.multiplicities {
            builder.assert_zero((AB::Expr::ONE - sel(i)) * local[m].into());
        }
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
