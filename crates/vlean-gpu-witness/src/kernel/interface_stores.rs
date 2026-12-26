//! The few store rows that public inductive interfaces read, as a small certificate.
//!
//! [`interfaces::Stores`] indexes every row that it is given, which is slow for a whole batch. A
//! row that is missing here is also an error there.
use vlean_cert::{
    inductive::interfaces::{self, Group},
    ArrayNode, Certificate, ExprNode, Field, Id, Row, Store, Stores,
};

/// Rows of a normalized store, whose sequence numbers are their positions.
struct Selection {
    providers: u64,
    seen: Vec<u64>,
    rows: Vec<usize>,
}

impl Selection {
    fn new<T>(store: &Store<T>) -> Self {
        Self {
            providers: store.providers.into(),
            seen: vec![0; store.rows.len().div_ceil(64)],
            rows: Vec::new(),
        }
    }

    /// The row of an identifier, if it exists and is new.
    fn insert<'a, T>(&mut self, store: &'a Store<T>, id: Id) -> Option<&'a T> {
        let at = usize::try_from(id / self.providers).ok()?;
        let row = store.rows.get(at)?;
        let (word, bit) = (&mut self.seen[at / 64], 1 << (at % 64));
        if *word & bit != 0 {
            return None;
        }
        *word |= bit;
        self.rows.push(at);
        Some(&row.node)
    }

    fn select<T: Clone>(mut self, store: &Store<T>) -> Store<T> {
        self.rows.sort_unstable();
        let row = |at: usize| -> Row<T> { store.rows[at].clone() };
        Store {
            providers: store.providers,
            rows: self.rows.into_iter().map(row).collect(),
        }
    }
}

fn certificate(cert: &Certificate, expressions: Selection, arrays: Selection) -> Certificate {
    Certificate {
        stores: Stores {
            expressions: expressions.select(&cert.stores.expressions),
            levels: Store {
                providers: 1,
                rows: vec![],
            },
            expression_arrays: arrays.select(&cert.stores.expression_arrays),
            level_arrays: Store {
                providers: 1,
                rows: vec![],
            },
            axiom_sets: vec![],
        },
        slots: cert.slots.clone(),
        imports: vec![],
        exports: vec![],
        rules: vec![],
        boundary: None,
    }
}

/// What [`interfaces::groups`] reads. The arrays that a publication names have constants, and the
/// head of each declared type tells whether a constructor has a field.
pub fn for_groups(cert: &Certificate) -> Certificate {
    let (exprs, arrays) = (&cert.stores.expressions, &cert.stores.expression_arrays);
    let mut expressions = Selection::new(exprs);
    let mut selected = Selection::new(arrays);
    for slot in &cert.slots.rows {
        expressions.insert(exprs, slot.node.ty);
    }
    let publications = cert
        .rules
        .iter()
        .filter(|row| row.rule.starts_with("adm-") || row.rule == "family-ctor");
    for row in publications {
        for key in [
            "ctors", "rules", "block", "params", "minors", "indices", "fields",
        ] {
            let Some(&Field::Integer(mut id)) = row.fields.get(key) else {
                continue;
            };
            while let Some(array) = selected.insert(arrays, id) {
                let ArrayNode::Snoc { prefix, entry } = array.node else {
                    break;
                };
                expressions.insert(exprs, entry);
                id = prefix;
            }
        }
    }
    certificate(cert, expressions, selected)
}

/// What the openings of these groups read: the types and rules of all their members.
pub fn for_openings<'a>(
    cert: &Certificate,
    groups: impl IntoIterator<Item = &'a Group>,
) -> Certificate {
    let exprs = &cert.stores.expressions;
    let mut expressions = Selection::new(exprs);
    let mut pending = Vec::new();
    for member in groups.into_iter().flat_map(|group| group.members.values()) {
        let slot = cert.slots.rows.get(member.slot as usize);
        pending.extend(slot.map(|slot| slot.node.ty));
        pending.extend(
            member
                .rules
                .values()
                .map(|rule: &interfaces::Rule| rule.rhs),
        );
    }
    while let Some(id) = pending.pop() {
        match expressions.insert(exprs, id).map(|expr| &expr.node) {
            Some(&(ExprNode::Pi { domain, body } | ExprNode::Lam { domain, body })) => {
                pending.extend([domain, body]);
            }
            Some(&ExprNode::App { function, argument }) => pending.extend([function, argument]),
            Some(&ExprNode::Let { ty, value, body }) => pending.extend([ty, value, body]),
            Some(&ExprNode::Proj { target, .. }) => pending.push(target),
            _ => (),
        }
    }
    let arrays = Selection::new(&cert.stores.expression_arrays);
    certificate(cert, expressions, arrays)
}
