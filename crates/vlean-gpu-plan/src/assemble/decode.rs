//! From partition records to certificate rows.
use super::{shift, table::Tables, Numbering, Rank};
use eyre::{bail, ensure, eyre, OptionExt, Result};
use vlean_cert::{
    schema::{catalog, premise_rank_key, FieldType, RuleSchema},
    ArrayNode, AxiomSet, Digest, ExprNode, Expression, ExpressionArray, Field, Fields, Id, Import,
    Level, LevelArray, LevelNode, NameComponent, Row, RuleInstance, Slot, SlotKind, SlotRole,
};
use vlean_dag::{
    Dag, ExpressionTag, Kind, LevelTag, NameTag, OpeningKind, OpeningRole, Reader, Shape,
    Slot as Premise, Source, Table,
};

/// What the catalog says about an operand. A rank of a premise is not in the catalog.
fn kind(schema: &RuleSchema, name: &str, fields: &Fields) -> Kind {
    match schema.operand_type(name, fields) {
        Some(FieldType::Expression) => Kind::Expression,
        Some(FieldType::ExpressionArray) => Kind::ExpressionArray,
        Some(FieldType::Level) => Kind::Level,
        Some(FieldType::LevelArray) => Kind::LevelArray,
        Some(FieldType::Slot) => Kind::Slot,
        Some(FieldType::AxiomSet) => Kind::AxiomSet,
        Some(FieldType::Natural) if schema.is_admission_rank(name) => Kind::AdmissionRank,
        Some(FieldType::Natural) => Kind::Natural,
        Some(FieldType::Digest) => Kind::Digest,
        Some(FieldType::Digests) => Kind::Digests,
        None => Kind::PremiseRank,
    }
}

fn check_kinds(schema: &RuleSchema, shape: &Shape, fields: &Fields) -> Result<()> {
    for field in &shape.fields {
        ensure!(
            kind(schema, &field.name, fields) == field.kind,
            "wrong kind of field {} in {}",
            field.name,
            shape.rule
        );
    }
    Ok(())
}

/// The rows of one shape differ from this one only in their values.
struct Template {
    schema: &'static RuleSchema,
    fields: Fields,
    /// The shape's field at each place of `fields`.
    order: Vec<usize>,
    /// The place in `fields` of each premise rank.
    premises: Vec<Option<usize>>,
    /// The meaning of some operand depends on the values of the row.
    dependent: bool,
}

impl Template {
    fn new(shape: &Shape) -> Result<Self> {
        let schema = catalog()
            .rule(&shape.rule)
            .ok_or_eyre("unknown registry rule")?;
        let numbered = shape.fields.iter().zip(0..);
        let fields: Fields = numbered
            .map(|(field, i)| (field.name.clone(), Field::Integer(i)))
            .collect();
        ensure!(
            fields.len() == shape.fields.len(),
            "repeated field in {}",
            shape.rule
        );
        let order = fields
            .values()
            .map(|field| match field {
                &Field::Integer(i) => i as usize,
                _ => unreachable!("numbered above"),
            })
            .collect();
        let premises = (0..shape.fields.len())
            .map(|i| fields.keys().position(|name| *name == premise_rank_key(i)))
            .collect();
        // Flags are zero or one.
        let flags = |value| -> Fields {
            let set = |name: &String| (name.clone(), Field::Integer(value));
            fields.keys().map(set).collect()
        };
        let [off, on] = [flags(0), flags(1)];
        let dependent = fields
            .keys()
            .any(|name| kind(schema, name, &off) != kind(schema, name, &on));
        if !dependent {
            check_kinds(schema, shape, &fields)?;
        }
        Ok(Self {
            schema,
            fields,
            order,
            premises,
            dependent,
        })
    }
}

/// By shape. A shape that is not valid is only an error for a batch that uses it.
pub struct Templates(Vec<Result<Template>>);

impl Templates {
    pub fn new(dag: &Dag) -> Self {
        Self(dag.shapes().iter().map(Template::new).collect())
    }
}

fn flag(value: u64) -> Result<bool> {
    match value {
        0 => Ok(false),
        1 => Ok(true),
        _ => bail!("invalid flag {value}"),
    }
}

pub struct Decoder<'a> {
    pub reader: &'a mut Reader,
    pub tables: &'a Tables,
    pub numbering: &'a Numbering,
}

impl Decoder<'_> {
    fn get(&self, kind: Kind, object: u64) -> Result<Id> {
        self.numbering.get(kind, object)
    }

    fn digests(&mut self, list: u64) -> Result<Vec<Digest>> {
        let ids = self.reader.list(list)?;
        ids.into_iter().map(|id| self.reader.digest(id)).collect()
    }

    pub fn axiom_set(&mut self, id: Id) -> Result<AxiomSet> {
        let object = self.numbering.objects(Kind::AxiomSet)[id as usize];
        let r = self.reader.object(Table::AxiomSets, object)?;
        Ok(AxiomSet {
            id,
            digest: self.reader.digest(r[0])?,
            addresses: match r[1].checked_sub(1) {
                Some(list) => Some(self.digests(list)?),
                None => None,
            },
        })
    }

    pub fn level(&mut self, object: u64) -> Result<Level> {
        let r = self.reader.object(Table::Levels, object)?;
        let get = |id| self.get(Kind::Level, id);
        let node = match LevelTag::from_code(r[0])? {
            LevelTag::Zero => LevelNode::Zero,
            LevelTag::Succ => LevelNode::Succ { level: get(r[1])? },
            LevelTag::Max => LevelNode::Max {
                left: get(r[1])?,
                right: get(r[2])?,
            },
            LevelTag::Imax => LevelNode::Imax {
                left: get(r[1])?,
                right: get(r[2])?,
            },
            LevelTag::Param => LevelNode::Param { index: r[1] },
        };
        Ok(Level { node, lpb: r[3] })
    }

    fn array(&self, r: &[u64], array: Kind, entry: Kind) -> Result<ArrayNode> {
        Ok(match r[0].checked_sub(1) {
            None => ArrayNode::Nil,
            Some(prefix) => ArrayNode::Snoc {
                prefix: self.get(array, prefix)?,
                entry: self.get(entry, r[1])?,
            },
        })
    }

    pub fn level_array(&mut self, object: u64) -> Result<LevelArray> {
        let r = self.reader.object(Table::LevelArrays, object)?;
        Ok(LevelArray {
            node: self.array(&r, Kind::LevelArray, Kind::Level)?,
            len: r[2],
            lpb: r[3],
        })
    }

    pub fn expression_array(&mut self, object: u64) -> Result<ExpressionArray> {
        let r = self.tables.expression_array(object)?;
        Ok(ExpressionArray {
            node: self.array(&r, Kind::ExpressionArray, Kind::Expression)?,
            len: r[2],
            lbr: r[3],
            fvb: r[4],
        })
    }

    pub fn expression(&mut self, object: u64) -> Result<Expression> {
        use ExpressionTag as T;
        let r = self.tables.expression(object)?;
        let get = |id| self.get(Kind::Expression, id);
        let slot = |id| self.get(Kind::Slot, id);
        let [a, b, c] = [r[1], r[2], r[3]];
        let node = match T::from_code(r[0])? {
            T::Bvar => ExprNode::Bvar { index: a },
            T::Fvar => ExprNode::Fvar {
                level: a,
                ty: get(b)?,
            },
            T::Sort => ExprNode::Sort {
                level: self.get(Kind::Level, a)?,
            },
            T::Const => ExprNode::Const {
                slot: slot(a)?,
                levels: self.get(Kind::LevelArray, b)?,
            },
            T::App => ExprNode::App {
                function: get(a)?,
                argument: get(b)?,
            },
            T::Lam => ExprNode::Lam {
                domain: get(a)?,
                body: get(b)?,
            },
            T::Pi => ExprNode::Pi {
                domain: get(a)?,
                body: get(b)?,
            },
            T::Let => ExprNode::Let {
                ty: get(a)?,
                value: get(b)?,
                body: get(c)?,
            },
            T::Proj => ExprNode::Proj {
                structure: slot(a)?,
                index: b,
                target: get(c)?,
            },
            T::Nat => {
                let bytes = self.reader.text(a)?;
                let (digits, rest) = bytes.as_chunks();
                ensure!(rest.is_empty(), "invalid natural literal");
                ExprNode::Nat {
                    digits: digits.iter().map(|&d| u32::from_le_bytes(d)).collect(),
                }
            }
            T::Str => ExprNode::Str {
                value: self.reader.string(a)?,
            },
        };
        Ok(Expression {
            node,
            lbr: r[4],
            fvb: r[5],
            lpb: r[6],
            ax: self.get(Kind::AxiomSet, r[7])?,
        })
    }

    /// A rank in the slot's role is still relative to the unit.
    pub fn opening(&mut self, object: u64) -> Result<Slot> {
        let r = self.reader.object(Table::Openings, object)?;
        let components = self.reader.list(r[6])?;
        let (components, rest) = components.as_chunks();
        ensure!(rest.is_empty(), "invalid name components");
        let components = components.iter().map(|&[tag, text]| {
            let text = self.reader.string(text)?;
            Ok(match NameTag::from_code(tag)? {
                NameTag::Str => NameComponent::Str(text),
                NameTag::Num => NameComponent::Num(text),
            })
        });
        Ok(Slot {
            name_components: components.collect::<Result<_>>()?,
            kind: match OpeningKind::from_code(r[1])? {
                OpeningKind::Axiom => SlotKind::Axiom,
                OpeningKind::Definition => SlotKind::Definition,
                OpeningKind::Theorem => SlotKind::Theorem,
                OpeningKind::Opaque => SlotKind::Opaque,
                OpeningKind::Inductive => SlotKind::Inductive,
                OpeningKind::Constructor => SlotKind::Constructor,
                OpeningKind::Recursor => SlotKind::Recursor,
                OpeningKind::Quot => SlotKind::Quot,
                OpeningKind::QuotMk => SlotKind::QuotMk,
                OpeningKind::QuotLift => SlotKind::QuotLift,
                OpeningKind::QuotInd => SlotKind::QuotInd,
            },
            u: r[2],
            ty: self.get(Kind::Expression, r[3])?,
            value: match r[4].checked_sub(1) {
                Some(value) => Some(self.get(Kind::Expression, value)?),
                None => None,
            },
            name: self.reader.digest(r[5])?,
            ax: self.get(Kind::AxiomSet, r[7])?,
            role: match OpeningRole::from_code(r[8])? {
                OpeningRole::Imported => SlotRole::Imported,
                OpeningRole::Admitted => SlotRole::Admitted { rank: r[9] },
                OpeningRole::Private => SlotRole::Private { rank: r[9] },
            },
        })
    }

    pub fn import(&mut self, object: u64) -> Result<Import> {
        let r = self.reader.object(Table::Imports, object)?;
        let list = self.reader.list(r[4])?;
        let (list, rest) = list.as_chunks();
        ensure!(rest.is_empty(), "invalid import fields");
        let mut fields = Vec::new();
        for &[name, kind, value] in list {
            let value = match Kind::from_code(kind)? {
                Kind::Natural => Field::Integer(value),
                Kind::Digest => Field::Digest(self.reader.digest(value)?),
                Kind::Digests => Field::Digests(self.digests(value)?),
                kind => bail!("invalid import field of kind {kind:?}"),
            };
            fields.push((self.reader.string(name)?, value));
        }
        let count = fields.len();
        let info_fields: Fields = fields.into_iter().collect();
        ensure!(info_fields.len() == count, "repeated import field");
        Ok(Import {
            slot: self.get(Kind::Slot, r[0])?,
            address: self.reader.digest(r[1])?,
            info: self.reader.digest(r[2])?,
            axioms: self.reader.digest(r[3])?,
            info_fields,
            recursor_rules: self.digests(r[5])?,
            bind_type: flag(r[6])?,
            bind_value: flag(r[7])?,
        })
    }

    /// The row of a node in a unit that is admitted above `base`.
    pub fn rule(
        &mut self,
        node: u64,
        base: u64,
        templates: &Templates,
        slots: &[Row<Slot>],
    ) -> Result<RuleInstance> {
        let id = self.reader.node(node)?.row;
        let row = self.reader.row(id)?;
        let dag = self.reader.dag().clone();
        let shape = &dag.shapes()[row.shape];
        let template = templates.0[row.shape]
            .as_ref()
            .map_err(|error| eyre!("{error}"))?;
        let mut fields = template.fields.clone();
        for (field, &i) in fields.values_mut().zip(&template.order) {
            let value = row.operands[i];
            *field = match shape.fields[i].kind {
                Kind::Natural | Kind::PremiseRank => Field::Integer(value),
                Kind::AdmissionRank => Field::Integer(shift(value, base)?),
                Kind::Digest => Field::Digest(self.reader.digest(value)?),
                Kind::Digests => Field::Digests(self.digests(value)?),
                kind => Field::Integer(self.get(kind, value)?),
            };
        }
        if template.dependent {
            check_kinds(template.schema, shape, &fields)?;
        }
        for premise in self.reader.premises(node)? {
            let Premise::Ranked(position) = premise.slot else {
                continue;
            };
            let rank = match premise.source {
                Source::Node(id) | Source::Group(id) => self
                    .numbering
                    .rank(id)
                    .and_then(|rank: Rank| rank.within(base))
                    .ok_or_eyre("missing ranked provider")?,
                Source::Import(symbol) => slots
                    .get(self.get(Kind::Slot, symbol)? as usize)
                    .ok_or_eyre("unknown premise slot")?
                    .node
                    .role
                    .admission_rank()
                    .unwrap_or(0),
            };
            let place = template.premises.get(position as usize).copied().flatten();
            *place
                .and_then(|place| fields.values_mut().nth(place))
                .ok_or_eyre("missing premise rank")? = Field::Integer(rank);
        }
        Ok(RuleInstance {
            rule: shape.rule.clone(),
            fields,
            rank: self.numbering.rank(node).and_then(|rank| rank.within(base)),
        })
    }
}
