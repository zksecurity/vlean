//! From global records to the exact certificate of a unit.
use super::{encode::Ids, Derivation, Objects, Premise, Premises, Provider};
use eyre::{bail, ensure, ContextCompat, OptionExt, Result};
use rustc_hash::FxHashMap;
use vlean_cert::{
    ArrayNode, AxiomSet, Certificate, ExprNode, Expression, ExpressionArray, Field, Fields, Id,
    Import, Level, LevelArray, LevelNode, NameComponent, Row, RuleInstance, Slot, SlotKind,
    SlotRole, Store, Stores,
};
use vlean_dag::{
    ExpressionTag, Kind, LevelTag, NameTag, OpeningKind, OpeningRole, Reader, Source, StoreKind,
    Table,
};

struct Decoder<'a> {
    ids: Ids,
    reader: &'a mut Reader,
}

fn flag(value: u64) -> Result<bool> {
    match value {
        0 => Ok(false),
        1 => Ok(true),
        _ => bail!("invalid flag {value}"),
    }
}

impl Decoder<'_> {
    /// The rows of a store by position, still with global IDs as nodes. Binds
    /// local IDs for the given kind.
    fn layout(&mut self, unit: u64, store: StoreKind, kind: Kind) -> Result<Store<u64>> {
        let store = self.reader.store(unit, store)?;
        let providers = store.providers.try_into()?;
        let mut rows = Vec::with_capacity(store.objects.len());
        for (seq, tag, node) in store.rows() {
            let tag = tag.try_into()?;
            let row = Row { seq, tag, node };
            // Slots are bound by symbol instead.
            if kind != Kind::Slot {
                let local = row.id(providers).context("invalid local ID")?;
                self.ids.insert(kind, node, local)?;
            }
            rows.push(row);
        }
        Ok(Store { providers, rows })
    }

    fn store<T>(
        &mut self,
        store: &Store<u64>,
        table: Table,
        node: impl Fn(&mut Self, &[u64]) -> Result<T>,
    ) -> Result<Store<T>> {
        let rows = store.rows.iter().map(|row| {
            let record = self.reader.object(table, row.node)?;
            Ok(Row {
                seq: row.seq,
                tag: row.tag,
                node: node(self, &record)?,
            })
        });
        Ok(Store {
            rows: rows.collect::<Result<_>>()?,
            providers: store.providers,
        })
    }

    fn digests(&mut self, list: u64) -> Result<Vec<[u32; 8]>> {
        let ids = self.reader.list(list)?;
        ids.into_iter().map(|id| self.reader.digest(id)).collect()
    }

    fn level(&mut self, r: &[u64]) -> Result<Level> {
        let get = |id| self.ids.get(Kind::Level, id);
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
                prefix: self.ids.get(array, prefix)?,
                entry: self.ids.get(entry, r[1])?,
            },
        })
    }

    fn expression(&mut self, r: &[u64]) -> Result<Expression> {
        use ExpressionTag as T;
        let get = |id| self.ids.get(Kind::Expression, id);
        let slot = |id| self.ids.get(Kind::Slot, id);
        let [a, b, c] = [r[1], r[2], r[3]];
        let node = match T::from_code(r[0])? {
            T::Bvar => ExprNode::Bvar { index: a },
            T::Fvar => ExprNode::Fvar {
                level: a,
                ty: get(b)?,
            },
            T::Sort => ExprNode::Sort {
                level: self.ids.get(Kind::Level, a)?,
            },
            T::Const => ExprNode::Const {
                slot: slot(a)?,
                levels: self.ids.get(Kind::LevelArray, b)?,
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
            ax: self.ids.get(Kind::AxiomSet, r[7])?,
        })
    }

    fn opening(&mut self, r: &[u64]) -> Result<Slot> {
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
            ty: self.ids.get(Kind::Expression, r[3])?,
            value: match r[4].checked_sub(1) {
                Some(value) => Some(self.ids.get(Kind::Expression, value)?),
                None => None,
            },
            name: self.reader.digest(r[5])?,
            ax: self.ids.get(Kind::AxiomSet, r[7])?,
            role: match OpeningRole::from_code(r[8])? {
                OpeningRole::Imported => SlotRole::Imported,
                OpeningRole::Admitted => SlotRole::Admitted { rank: r[9] },
                OpeningRole::Private => SlotRole::Private { rank: r[9] },
            },
        })
    }

    fn import(&mut self, r: &[u64]) -> Result<Import> {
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
            slot: self.ids.get(Kind::Slot, r[0])?,
            address: self.reader.digest(r[1])?,
            info: self.reader.digest(r[2])?,
            axioms: self.reader.digest(r[3])?,
            info_fields,
            recursor_rules: self.digests(r[5])?,
            bind_type: flag(r[6])?,
            bind_value: flag(r[7])?,
        })
    }

    fn rule(&mut self, id: u64) -> Result<RuleInstance> {
        let row = self.reader.row(id)?;
        let dag = self.reader.dag().clone();
        let shape = &dag.shapes()[row.shape];
        let mut integers = Vec::with_capacity(row.operands.len());
        let mut digests = Vec::new();
        for (field, &value) in shape.fields.iter().zip(&row.operands) {
            let name = field.name.as_str();
            match field.kind {
                Kind::Natural | Kind::PremiseRank | Kind::AdmissionRank => {
                    integers.push((name, value))
                }
                Kind::Digest => {
                    digests.push((name.into(), Field::Digest(self.reader.digest(value)?)))
                }
                Kind::Digests => digests.push((name.into(), Field::Digests(self.digests(value)?))),
                kind => integers.push((name, self.ids.get(kind, value)?)),
            }
        }
        let mut fields = Fields::from_integers(&integers, &[]);
        fields.extend(digests);
        ensure!(
            fields.len() == shape.fields.len(),
            "repeated field in {}",
            shape.rule
        );
        Ok(RuleInstance {
            rule: shape.rule.clone(),
            fields,
            rank: row.rank,
        })
    }

    fn premises(&mut self, nodes: &[u64]) -> Result<Premises> {
        // Replay uses the first of several equal rows.
        let mut rows = FxHashMap::default();
        for (row, &node) in nodes.iter().enumerate() {
            rows.entry(node).or_insert(row);
        }
        let mut out = Vec::with_capacity(nodes.len());
        for &node in nodes {
            let mut row = Vec::new();
            for premise in self.reader.premises(node)? {
                let provider = match premise.source {
                    Source::Node(id) | Source::Group(id) => {
                        Provider::Row(*rows.get(&id).ok_or_eyre("premise outside its unit")?)
                    }
                    Source::Import(symbol) => Provider::Import {
                        slot: self.ids.get(Kind::Slot, symbol)?,
                        symbol,
                    },
                };
                row.push(Premise {
                    slot: premise.slot,
                    provider,
                });
            }
            out.push(row);
        }
        Ok(Premises::new(out))
    }
}

/// This checks references and types, not the derivation.
pub(super) fn decode(reader: &mut Reader, unit: u64, partition: usize) -> Result<Derivation> {
    let mut d = Decoder {
        ids: Ids::default(),
        reader,
    };
    let axiom_ids = d.layout(unit, StoreKind::AxiomSets, Kind::AxiomSet)?;
    ensure!(axiom_ids.providers == 1, "invalid axiom set layout");
    let mut axiom_sets = Vec::with_capacity(axiom_ids.rows.len());
    for row in &axiom_ids.rows {
        let record = d.reader.object(Table::AxiomSets, row.node)?;
        axiom_sets.push(AxiomSet {
            id: row.seq,
            digest: d.reader.digest(record[0])?,
            addresses: match record[1].checked_sub(1) {
                Some(list) => Some(d.digests(list)?),
                None => None,
            },
        });
    }
    let slot_ids = d.layout(unit, StoreKind::Slots, Kind::Slot)?;
    let mut symbols = Vec::with_capacity(slot_ids.rows.len());
    for row in &slot_ids.rows {
        let symbol = d.reader.object(Table::Openings, row.node)?[0];
        let local: Id = row
            .id(slot_ids.providers)
            .context("invalid local slot ID")?;
        d.ids.insert(Kind::Slot, symbol, local)?;
        symbols.push(symbol);
    }
    let level_ids = d.layout(unit, StoreKind::Levels, Kind::Level)?;
    let level_array_ids = d.layout(unit, StoreKind::LevelArrays, Kind::LevelArray)?;
    let expression_ids = d.layout(unit, StoreKind::Expressions, Kind::Expression)?;
    let expression_array_ids =
        d.layout(unit, StoreKind::ExpressionArrays, Kind::ExpressionArray)?;
    let stores = Stores {
        levels: d.store(&level_ids, Table::Levels, Decoder::level)?,
        level_arrays: d.store(&level_array_ids, Table::LevelArrays, |d, r| {
            Ok(LevelArray {
                node: d.array(r, Kind::LevelArray, Kind::Level)?,
                len: r[2],
                lpb: r[3],
            })
        })?,
        expressions: d.store(&expression_ids, Table::Expressions, Decoder::expression)?,
        expression_arrays: d.store(&expression_array_ids, Table::ExpressionArrays, |d, r| {
            Ok(ExpressionArray {
                node: d.array(r, Kind::ExpressionArray, Kind::Expression)?,
                len: r[2],
                lbr: r[3],
                fvb: r[4],
            })
        })?,
        axiom_sets,
    };
    let slots = d.store(&slot_ids, Table::Openings, Decoder::opening)?;
    let parts = d.reader.unit(unit)?;
    let mut imports = Vec::new();
    for id in d.reader.values(Table::UnitImports, parts.imports)? {
        let record = d.reader.object(Table::Imports, id)?;
        imports.push(d.import(&record)?);
    }
    let exports = d.reader.values(Table::UnitExports, parts.exports)?;
    let exports = exports
        .into_iter()
        .map(|symbol| d.ids.get(Kind::Slot, symbol))
        .collect::<Result<_>>()?;
    let nodes = d.reader.values(Table::UnitNodes, parts.nodes)?;
    let mut rules = Vec::with_capacity(nodes.len());
    let mut rows = Vec::with_capacity(nodes.len());
    for &node in &nodes {
        let row = d.reader.node(node)?.row;
        rules.push(row);
        rows.push(d.rule(row)?);
    }
    let premises = d.premises(&nodes)?;
    let global = |store: Store<u64>| store.rows.into_iter().map(|row| row.node).collect();
    Ok(Derivation {
        partition,
        certificate: Certificate {
            rules: rows,
            stores,
            slots,
            imports,
            exports,
            boundary: None,
        },
        rules,
        nodes,
        premises,
        objects: Objects {
            expressions: global(expression_ids),
            levels: global(level_ids),
            expression_arrays: global(expression_array_ids),
            level_arrays: global(level_array_ids),
            axiom_sets: global(axiom_ids),
            symbols,
            openings: global(slot_ids),
        },
    })
}
