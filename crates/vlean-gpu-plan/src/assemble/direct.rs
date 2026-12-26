//! Rows of the packed kernel witness from partition records, without a certificate row between.
//!
//! The checks of [`vlean_cert::schema`] and the normalized identifiers of the witness are the same
//! as for a certificate. Everything that the names of a rule determine is resolved once per shape.
use super::{context, shift, table::Records, Numbering, Rank, Unit, CHUNK};
use eyre::{bail, ensure, eyre, OptionExt, Result, WrapErr};
use openvm_stark_backend::p3_maybe_rayon::prelude::*;
use p3_field::{PrimeCharacteristicRing, PrimeField32};
use std::ops::Range;
use vlean_cert::{
    schema::{catalog, premise_rank_key, FieldType},
    width::INTEGER_LIMIT,
    Row, Slot,
};
use vlean_dag::{Dag, ExpressionTag, Kind, Origin, Shape};
use vlean_gpu_witness::kernel::witness::compact::{split_rows, DirectRows, Programs};
use vlean_hash::F;

/// More than an expression takes, so that the packed columns stay in one allocation.
const EXPRESSION_CELLS: usize = 32;

/// When a rule reads a ranked premise.
enum Guard {
    Always,
    /// Unless two fields are equal.
    Differ(usize, usize),
    /// Always or only if a flag is set.
    Flag {
        field: usize,
        otherwise: bool,
    },
}

impl Guard {
    fn reads(&self, operands: &[u64]) -> Result<bool> {
        Ok(match *self {
            Self::Always => true,
            Self::Differ(a, b) => operands[a] != operands[b],
            Self::Flag { field, otherwise } => match operands[field] {
                0 => otherwise,
                1 => true,
                _ => bail!("invalid schema flag field"),
            },
        })
    }
}

enum Target {
    Integer(Kind, Option<usize>),
    Digest([Option<usize>; 8]),
    /// Of a premise. The column of the rank.
    Rank(Option<usize>),
}

/// How the rows of one shape are packed.
struct Layout {
    /// The rule's place among the direct ones.
    rule: usize,
    width: usize,
    valid: Option<usize>,
    /// Only for a rule with a rank.
    rank: Option<Option<usize>>,
    /// By field of the shape.
    targets: Vec<Target>,
    /// The field with the rank of each premise.
    premises: Vec<Option<usize>>,
    /// Each premise of the schema, and whether the shape has its rank.
    guards: Vec<(Guard, bool)>,
}

/// What becomes of the rows of a shape.
enum Plan {
    Direct(Layout),
    /// They stay in the certificate.
    Certificate,
    Invalid(eyre::Report),
}

/// The direct rules and their shapes.
pub struct Plans {
    shapes: Vec<Plan>,
    /// Member of the circuit and columns of each direct rule.
    rules: Vec<(usize, usize)>,
}

fn accepts(ty: FieldType, kind: Kind, admission: bool) -> bool {
    match ty {
        FieldType::Expression => kind == Kind::Expression,
        FieldType::Level => kind == Kind::Level,
        FieldType::ExpressionArray => kind == Kind::ExpressionArray,
        FieldType::LevelArray => kind == Kind::LevelArray,
        FieldType::Slot => kind == Kind::Slot,
        FieldType::AxiomSet => kind == Kind::AxiomSet,
        FieldType::Natural if admission => kind == Kind::AdmissionRank,
        FieldType::Natural => kind == Kind::Natural,
        FieldType::Digest => kind == Kind::Digest,
        FieldType::Digests => kind == Kind::Digests,
    }
}

impl Plans {
    pub fn new(dag: &Dag, programs: &Programs) -> Self {
        let mut rules = Vec::new();
        let shapes = dag.shapes().iter().map(|shape| {
            Self::plan(shape, programs, &mut rules)
                .wrap_err_with(|| format!("invalid shape of {}", shape.rule))
                .unwrap_or_else(Plan::Invalid)
        });
        let shapes = shapes.collect();
        Self { shapes, rules }
    }

    pub fn is_direct(&self, shape: usize) -> bool {
        matches!(self.shapes[shape], Plan::Direct(_))
    }

    fn plan(shape: &Shape, programs: &Programs, rules: &mut Vec<(usize, usize)>) -> Result<Plan> {
        let schema = catalog()
            .rule(&shape.rule)
            .ok_or_eyre("unknown registry rule")?;
        let direct = programs.direct_rule(&shape.rule);
        let Some(direct) = direct.filter(|_| !schema.reference_only) else {
            return Ok(Plan::Certificate);
        };
        let find = |name: &str| shape.fields.iter().position(|field| field.name == name);
        let mut targets = Vec::with_capacity(shape.fields.len());
        for (i, field) in shape.fields.iter().enumerate() {
            ensure!(
                find(&field.name) == Some(i),
                "repeated field {}",
                field.name
            );
            targets.push(match (schema.fields.get(&field.name), field.kind) {
                (None, Kind::PremiseRank) => Target::Rank(direct.column(&field.name)),
                (Some(&ty), kind) if accepts(ty, kind, schema.is_admission_rank(&field.name)) => {
                    match kind {
                        Kind::Digests => return Ok(Plan::Certificate),
                        Kind::Digest => Target::Digest(direct.digest(&field.name)),
                        _ => Target::Integer(kind, direct.column(&field.name)),
                    }
                }
                _ => bail!("wrong kind of field {}", field.name),
            });
        }
        ensure!(
            schema.fields.keys().all(|name| find(name).is_some()),
            "missing field"
        );
        let field = |name: &str| find(name).ok_or_eyre("missing guard field");
        let mut guards = Vec::with_capacity(schema.premises.len());
        for (i, premise) in schema.premises.iter().enumerate() {
            let guard = match (&premise.optional_equal, &premise.present_if) {
                (Some([a, b]), _) => Guard::Differ(field(a)?, field(b)?),
                (None, Some(flag)) => Guard::Flag {
                    field: field(flag)?,
                    otherwise: premise.otherwise.is_some(),
                },
                (None, None) => Guard::Always,
            };
            guards.push((guard, find(&premise_rank_key(i)).is_some()));
        }
        let ranks = targets.iter().filter(|t| matches!(t, Target::Rank(_)));
        ensure!(
            ranks.count() == guards.iter().filter(|(_, has)| *has).count(),
            "extra premise rank"
        );
        let entry = (direct.member, direct.width);
        let rule = rules.iter().position(|rule| *rule == entry);
        Ok(Plan::Direct(Layout {
            rule: rule.unwrap_or_else(|| {
                rules.push(entry);
                rules.len() - 1
            }),
            width: direct.width,
            valid: direct.column("valid"),
            rank: schema.ranked.then(|| direct.column("rank")),
            targets,
            premises: (0..schema.premises.len())
                .map(|i| find(&premise_rank_key(i)))
                .collect(),
            guards,
        }))
    }
}

/// Everything that a row can refer to.
pub struct Context<'a> {
    pub dag: &'a Dag,
    pub tables: &'a super::table::Tables,
    pub numbering: &'a Numbering,
    pub slots: &'a [Row<Slot>],
    /// One plus the identifier of each expression in the packed store.
    expressions: Vec<u32>,
}

/// The provider of an expression in the packed store.
fn arity(tag: u64) -> Result<u32> {
    use ExpressionTag::*;
    Ok(match ExpressionTag::from_code(tag)? {
        Bvar => 0,
        Sort | Nat | Str => 1,
        Let | Proj => 3,
        Fvar | Const | App | Lam | Pi => 2,
    })
}

impl<'a> Context<'a> {
    pub fn new(
        dag: &'a Dag,
        tables: &'a super::table::Tables,
        numbering: &'a Numbering,
        slots: &'a [Row<Slot>],
    ) -> Result<Self> {
        let ids = &numbering.ids[Kind::Expression as usize];
        ensure!(
            ids.objects.len() as u64 * 4 <= INTEGER_LIMIT.into(),
            "store exceeds circuit identifier width"
        );
        let expressions = ids
            .ids
            .par_iter()
            .enumerate()
            .with_min_len(CHUNK)
            .map(|(object, &id)| match id.checked_sub(1) {
                None => Ok(0),
                Some(id) => Ok(id * 4 + arity(tables.expressions.get(object as u64, 0)?)? + 1),
            })
            .collect::<Result<_>>()?;
        Ok(Self {
            dag,
            tables,
            numbering,
            slots,
            expressions,
        })
    }

    /// An operand in the packed certificate.
    fn operand(&self, kind: Kind, value: u64, base: u64) -> Result<u64> {
        let id = match kind {
            Kind::Expression => self
                .expressions
                .get(value as usize)
                .and_then(|id| id.checked_sub(1))
                .map(u64::from)
                .ok_or_else(|| eyre!("unresolved {kind:?} id {value}"))?,
            // The circuit has its own empty set at zero.
            Kind::AxiomSet => self.numbering.get(kind, value)? + 1,
            Kind::Natural | Kind::PremiseRank => value,
            Kind::AdmissionRank => shift(value, base)?,
            _ => self.numbering.get(kind, value)?,
        };
        ensure!(
            id < INTEGER_LIMIT.into(),
            "certificate natural exceeds 28 bits"
        );
        Ok(id)
    }

    fn row(
        &self,
        layout: &Layout,
        rows: &Records,
        (node, record): (u64, u64),
        base: u64,
        operands: &mut Vec<u64>,
        out: &mut [F],
    ) -> Result<()> {
        operands.clear();
        let ranked = rows.get(record, 0)? != 0;
        ensure!(
            ranked == layout.rank.is_some(),
            "wrong conclusion rank presence"
        );
        for i in 0..layout.targets.len() {
            operands.push(rows.get(record, i + 1)?);
        }
        for (guard, has) in &layout.guards {
            ensure!(
                guard.reads(operands)? == *has,
                "missing or unexpected premise rank"
            );
        }
        let mut put = |column: Option<usize>, value: u64| {
            if let Some(column) = column {
                out[column] = F::from_u32(value as u32);
            }
        };
        put(layout.valid, 1);
        for i in self.tables.premises_of(node)? {
            let slot = self.tables.premises.get(i, 0)?;
            let Some(position) = slot.checked_sub(1) else {
                continue;
            };
            let source = self.tables.premises.get(i, 2)?;
            let rank = match Origin::from_code(self.tables.premises.get(i, 1)?)? {
                Origin::Node | Origin::Group => self
                    .numbering
                    .rank(source)
                    .and_then(|rank: Rank| rank.within(base))
                    .ok_or_eyre("missing ranked provider")?,
                Origin::Import => self
                    .slots
                    .get(self.numbering.get(Kind::Slot, source)? as usize)
                    .ok_or_eyre("unknown premise slot")?
                    .node
                    .role
                    .admission_rank()
                    .unwrap_or(0),
            };
            let place = layout.premises.get(position as usize).copied().flatten();
            operands[place.ok_or_eyre("missing premise rank")?] = rank;
        }
        for (target, &value) in layout.targets.iter().zip(&*operands) {
            match target {
                Target::Integer(kind, column) => put(*column, self.operand(*kind, value, base)?),
                Target::Rank(column) => put(*column, self.operand(Kind::PremiseRank, value, 0)?),
                Target::Digest(columns) => {
                    for (i, &column) in columns.iter().enumerate() {
                        let limb = self.tables.digests.get(value, i)?;
                        ensure!(limb < F::ORDER_U32.into(), "noncanonical digest limb");
                        put(column, limb);
                    }
                }
            }
        }
        if let Some(column) = layout.rank {
            let rank = self.numbering.rank(node).and_then(|rank| rank.within(base));
            let rank = rank.ok_or_eyre("missing rank")?;
            put(column, self.operand(Kind::PremiseRank, rank, 0)?);
        }
        Ok(())
    }
}

/// The unit of each item in a chunk of the certificate rows.
struct Units<'a> {
    units: &'a [Unit],
    at: usize,
}

impl Units<'_> {
    fn advance(&mut self, item: usize) -> &Unit {
        while self
            .units
            .get(self.at + 1)
            .is_some_and(|next| next.rules <= item)
        {
            self.at += 1;
        }
        &self.units[self.at]
    }
}

/// What a chunk of the certificate has.
struct Count {
    /// Rows of each direct rule.
    rows: Vec<usize>,
    kept: Vec<usize>,
}

impl AsRef<[usize]> for Count {
    fn as_ref(&self) -> &[usize] {
        &self.rows
    }
}

/// The packed rows of the direct rules, and the positions of the others in the certificate.
pub fn rules(
    context_: &Context<'_>,
    plans: &Plans,
    units: &Range<usize>,
) -> Result<(DirectRows, Vec<usize>)> {
    let Context {
        dag,
        tables,
        numbering,
        ..
    } = context_;
    let nodes = &numbering.rules;
    let place = |node: u64| -> Result<(usize, u64)> {
        let row = tables.nodes.get(node, 0)?;
        let shape = dag.shapes().partition_point(|s| s.rows.end <= row);
        let start = dag.shapes().get(shape).ok_or_eyre("node without a row")?;
        Ok((shape, row - start.rows.start))
    };
    let counts = nodes
        .par_chunks(CHUNK)
        .enumerate()
        .map(|(chunk, nodes)| {
            let mut count = Count {
                rows: vec![0; plans.rules.len()],
                kept: Vec::new(),
            };
            for (i, &node) in nodes.iter().enumerate() {
                match &plans.shapes[place(node)?.0] {
                    Plan::Direct(layout) => count.rows[layout.rule] += 1,
                    Plan::Certificate => count.kept.push(chunk * CHUNK + i),
                    Plan::Invalid(error) => bail!("{error:#}"),
                }
            }
            Ok(count)
        })
        .collect::<Result<Vec<_>>>()?;

    let rows: Vec<usize> = (0..plans.rules.len())
        .map(|rule| counts.iter().map(|count| count.rows[rule]).sum())
        .collect();
    let cells = rows.iter().zip(&plans.rules).map(|(n, rule)| n * rule.1);
    // The witness appends the other tables. Untouched memory costs nothing.
    let cells: usize = cells.sum();
    let mut inputs =
        F::zero_vec(cells + EXPRESSION_CELLS * numbering.objects(Kind::Expression).len());
    inputs.truncate(cells);
    let widths: Vec<_> = plans.rules.iter().map(|&(_, width)| width).collect();
    let parts = split_rows(&mut inputs, &counts, &widths);
    parts
        .into_par_iter()
        .zip(nodes.par_chunks(CHUNK))
        .enumerate()
        .try_for_each(|(chunk, (mut part, nodes))| {
            let first = chunk * CHUNK;
            let mut walk = Units {
                units: &numbering.units,
                at: numbering.unit_of(first, |unit| unit.rules),
            };
            let mut operands = Vec::new();
            for (i, &node) in nodes.iter().enumerate() {
                let (shape, record) = place(node)?;
                let Plan::Direct(layout) = &plans.shapes[shape] else {
                    continue;
                };
                let base = walk.advance(first + i).base;
                let rest = std::mem::take(&mut part[layout.rule]);
                let (out, rest) = rest.split_at_mut(layout.width);
                part[layout.rule] = rest;
                context_
                    .row(
                        layout,
                        tables.rows(shape)?,
                        (node, record),
                        base,
                        &mut operands,
                        out,
                    )
                    .wrap_err_with(|| {
                        let rule = &dag.shapes()[shape].rule;
                        format!("{}: rule {rule}", context(units.start + walk.at))
                    })?;
            }
            Ok::<_, eyre::Report>(())
        })?;
    let members = plans.rules.iter().zip(rows).filter(|(_, rows)| *rows != 0);
    let members = members.map(|(&(member, _), rows)| (member, rows)).collect();
    let kept = counts.into_iter().flat_map(|count| count.kept).collect();
    Ok((DirectRows { inputs, members }, kept))
}
