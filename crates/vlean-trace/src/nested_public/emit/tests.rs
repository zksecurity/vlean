use std::collections::HashMap;

use vlean_cert::{self as c, ArrayNode, ExprNode, LevelNode};
use vlean_hash as h;

use super::{emit, CertSink};
use crate::env::{load, ConstKind, Declaration};
use crate::nested_public::{produce, Produced};

const NESTED_ADMISSION: &[u8] = include_bytes!("../../../../../tests/lean/NestedAdmission.ndjson");

#[test]
fn emitters_follow_the_schema_order() {
    assert_eq!(
        super::FAMILIES.map(|family| family.name),
        vlean_cert::schema::NESTED_PUBLIC_FAMILIES
    );
}

#[test]
fn header_fields_follow_the_bus_contract() {
    let contract = include_str!("../../../../vlean-circuit/src/rule/nested_public/contract.tsv");
    let fields = contract
        .lines()
        .find(|line| line.starts_with("header\tNpHdr\t"))
        .unwrap()
        .split('\t')
        .nth(3)
        .unwrap();
    let mut names = fields.split_whitespace();
    assert_eq!(names.next(), Some("K"));
    let names = names.map(|field| field.split_once(':').unwrap().0.to_ascii_lowercase());
    assert_eq!(names.collect::<Vec<_>>(), super::header::HDR);
}

fn produced(block: &str) -> Produced {
    let (mut env, decls) = load(NESTED_ADMISSION).unwrap();
    for d in decls {
        match d {
            Declaration::Simple(c) => env.add(c),
            Declaration::Inductive { types, ctors, recs } => {
                let nested = types.iter().any(
                    |t| matches!(t.kind, ConstKind::Induct { num_nested, .. } if num_nested > 0),
                );
                if nested && env.name_string(types[0].name) == block {
                    return produce(&env, &types, &ctors, &recs).unwrap();
                }
                for c in types.into_iter().chain(ctors).chain(recs) {
                    env.add(c);
                }
            }
        }
    }
    panic!("no nested block {block}")
}

fn store<T>() -> c::Store<T> {
    c::Store {
        providers: 1,
        rows: vec![],
    }
}

/// An empty certificate with one hand-made slot (empty axiom set, no type) per constant.
fn with_slots(x: &Produced) -> (c::Certificate, HashMap<u64, u64>) {
    let empty = h::to_u32s(&h::axiom_set(&[]).unwrap());
    let mut cert = c::Certificate {
        stores: c::Stores {
            expressions: store(),
            levels: store(),
            expression_arrays: store(),
            level_arrays: store(),
            axiom_sets: vec![c::AxiomSet {
                id: 0,
                digest: empty,
                addresses: Some(vec![]),
            }],
        },
        slots: store(),
        imports: vec![],
        exports: vec![],
        rules: vec![],
        boundary: None,
    };
    let mut slots = HashMap::new();
    for (i, name) in super::constants(x).into_iter().enumerate() {
        cert.slots.rows.push(c::Row {
            seq: i as u64,
            tag: 0,
            node: c::Slot {
                kind: c::SlotKind::Axiom,
                u: 0,
                ty: 0,
                value: None,
                name: [0; 8],
                name_components: vec![],
                ax: 0,
                role: c::SlotRole::Imported,
            },
        });
        slots.insert(name, i as u64);
    }
    (cert, slots)
}

/// The fully expanded text of every node of a store, memoized.
struct Expanded<'c> {
    cert: &'c c::Certificate,
    levels: HashMap<u64, String>,
    exprs: HashMap<u64, String>,
    arrays: HashMap<(bool, u64), String>,
}

impl Expanded<'_> {
    fn level(&mut self, id: u64) -> String {
        if let Some(s) = self.levels.get(&id) {
            return s.clone();
        }
        let s = match self.cert.stores.levels.rows[id as usize].node.node {
            LevelNode::Zero => "0".into(),
            LevelNode::Param { index } => format!("p{index}"),
            LevelNode::Succ { level } => format!("s({})", self.level(level)),
            LevelNode::Max { left, right } => {
                format!("max({},{})", self.level(left), self.level(right))
            }
            LevelNode::Imax { left, right } => {
                format!("imax({},{})", self.level(left), self.level(right))
            }
        };
        self.levels.insert(id, s.clone());
        s
    }

    fn array(&mut self, universe: bool, id: u64) -> String {
        if let Some(s) = self.arrays.get(&(universe, id)) {
            return s.clone();
        }
        let node = if universe {
            &self.cert.stores.level_arrays.rows[id as usize].node.node
        } else {
            &self.cert.stores.expression_arrays.rows[id as usize]
                .node
                .node
        };
        let s = match *node {
            ArrayNode::Nil => "[]".into(),
            ArrayNode::Snoc { prefix, entry } => {
                let entry = if universe {
                    self.level(entry)
                } else {
                    self.expr(entry)
                };
                format!("{}:{entry}", self.array(universe, prefix))
            }
        };
        self.arrays.insert((universe, id), s.clone());
        s
    }

    fn expr(&mut self, id: u64) -> String {
        if let Some(s) = self.exprs.get(&id) {
            return s.clone();
        }
        let s = match &self.cert.stores.expressions.rows[id as usize].node.node {
            ExprNode::Bvar { index } => format!("#{index}"),
            ExprNode::Fvar { level, ty } => format!("f{level}({})", self.expr(*ty)),
            ExprNode::Sort { level } => format!("S({})", self.level(*level)),
            ExprNode::Const { slot, levels } => format!("c{slot}{}", self.array(true, *levels)),
            ExprNode::App { function, argument } => {
                format!("({} {})", self.expr(*function), self.expr(*argument))
            }
            ExprNode::Lam { domain, body } => {
                format!("λ{}.{}", self.expr(*domain), self.expr(*body))
            }
            ExprNode::Pi { domain, body } => {
                format!("Π{}.{}", self.expr(*domain), self.expr(*body))
            }
            ExprNode::Let { ty, value, body } => format!(
                "let {}:={};{}",
                self.expr(*ty),
                self.expr(*value),
                self.expr(*body)
            ),
            ExprNode::Proj {
                structure,
                index,
                target,
            } => format!("{}.{structure}.{index}", self.expr(*target)),
            ExprNode::Nat { digits } => format!("n{digits:?}"),
            ExprNode::Str { value } => format!("s{value:?}"),
        };
        self.exprs.insert(id, s.clone());
        s
    }
}

/// Each expanded text has one id per store.
fn assert_unique(name: &str, texts: impl Iterator<Item = (u64, String)>) {
    let mut seen: HashMap<String, u64> = HashMap::new();
    for (id, text) in texts {
        if let Some(other) = seen.insert(text.clone(), id) {
            panic!("{name}: ids {other} and {id} are both {text}");
        }
    }
}

#[test]
fn structurally_equal_terms_of_a_certificate_have_one_id() {
    for block in ["Rose", "Layers", "LeftNested"] {
        let x = produced(block);
        let (mut cert, slots) = with_slots(&x);
        {
            let mut importer = vlean_import::Import::new();
            importer.read(NESTED_ADMISSION).unwrap();
            let blocks = super::source_blocks(&importer);
            let mut sink = CertSink::new(&mut cert, slots).with_blocks(blocks);
            emit(&mut sink, &x, 1, 1, &["compare", "infer"]).unwrap();
        }
        assert!(!cert.rules.is_empty(), "{block}: no row");
        let mut ex = Expanded {
            cert: &cert,
            levels: HashMap::new(),
            exprs: HashMap::new(),
            arrays: HashMap::new(),
        };
        let s = &cert.stores;
        let levels: Vec<_> = (0..s.levels.rows.len() as u64)
            .map(|i| (i, ex.level(i)))
            .collect();
        let exprs: Vec<_> = (0..s.expressions.rows.len() as u64)
            .map(|i| (i, ex.expr(i)))
            .collect();
        let eas: Vec<_> = (0..s.expression_arrays.rows.len() as u64)
            .map(|i| (i, ex.array(false, i)))
            .collect();
        let las: Vec<_> = (0..s.level_arrays.rows.len() as u64)
            .map(|i| (i, ex.array(true, i)))
            .collect();
        assert_unique("levels", levels.into_iter());
        assert_unique("expressions", exprs.into_iter());
        assert_unique("expression arrays", eas.into_iter());
        assert_unique("level arrays", las.into_iter());
    }
}
