//! A nested admission whose private (shadow) block is an existing ordinary family must be
//! rejected: the private block has to consist of slots created for that admission.
//!
//! `tests/lean/NestedShadowCapture.lean` declares an ordinary family `{CapS, CapA}`, a container
//! `CapJ` whose constructor takes `CapS`, and the nested block `CapT` with `nest : CapJ CapT →
//! CapT`. The honest certificate admits `CapT` with a fresh private block in which `CapS` is an
//! external type. The rewrite below makes `{CapS, CapA}` itself the private block. Expansion
//! leaves the `CapS` in the copied constructor alone, the family treats it as a recursive
//! field, and restoration maps it to `CapT`. The published `CapT.rec` and `CapT.rec_1` then
//! differ from the recursors the official kernel generates for the same declaration.
use super::*;
use p3_field::PrimeField32;
use std::collections::HashSet;
use vlean_cert::schema::{catalog, FieldType};
use vlean_cert::{ArrayNode, Expression, ExpressionArray, NameComponent};
use vlean_trace::{
    env::{ConstInfo, ConstKind, Declaration, RecRule},
    expr,
};

const CAPTURE: &str = include_str!("../../../../../tests/lean/NestedShadowCapture.ndjson");

pub(super) fn slot_name(cert: &Certificate, slot: u64) -> String {
    cert.slots.rows[slot as usize]
        .node
        .name_components
        .iter()
        .map(|part| match part {
            NameComponent::Str(s) | NameComponent::Num(s) => s.clone(),
        })
        .collect::<Vec<_>>()
        .join(".")
}

fn slot_by_name(cert: &Certificate, name: &str) -> u64 {
    (0..cert.slots.rows.len() as u64)
        .find(|&slot| slot_name(cert, slot) == name)
        .unwrap_or_else(|| panic!("no slot named {name}"))
}

fn entries(cert: &Certificate, mut array: u64) -> Vec<u64> {
    let mut out = Vec::new();
    while let ArrayNode::Snoc { prefix, entry } =
        cert.stores.expression_arrays.rows[array as usize].node.node
    {
        out.push(entry);
        array = prefix;
    }
    out.reverse();
    out
}

fn constant(cert: &Certificate, e: u64) -> u64 {
    match cert.stores.expressions.rows[e as usize].node.node {
        ExprNode::Const { slot, .. } => slot,
        ref other => panic!("expected a constant, found {other:?}"),
    }
}

fn array_slots(cert: &Certificate, array: u64) -> Vec<u64> {
    entries(cert, array)
        .into_iter()
        .map(|e| constant(cert, e))
        .collect()
}

fn set(row: &mut RuleInstance, key: &str, value: u64) {
    assert!(row.fields.contains_key(key), "{} lacks {key}", row.rule);
    row.fields.insert(key.into(), Field::Integer(value));
}

fn has_digest(row: &RuleInstance) -> bool {
    row.fields
        .values()
        .any(|field| !matches!(field, Field::Integer(_)))
}

pub(super) fn render_level(cert: &Certificate, l: u64) -> String {
    match cert.stores.levels.rows[l as usize].node.node {
        LevelNode::Zero => "0".into(),
        LevelNode::Succ { level } => format!("({} + 1)", render_level(cert, level)),
        LevelNode::Max { left, right } => {
            format!(
                "(max {} {})",
                render_level(cert, left),
                render_level(cert, right)
            )
        }
        LevelNode::Imax { left, right } => {
            format!(
                "(imax {} {})",
                render_level(cert, left),
                render_level(cert, right)
            )
        }
        LevelNode::Param { index } => format!("u{index}"),
    }
}

/// A readable rendering with named binders, for comparing recursor types.
fn render(cert: &Certificate, e: u64, binders: &mut Vec<String>) -> String {
    render_named(cert, e, binders, &|slot| slot_name(cert, slot))
}

fn render_named(
    cert: &Certificate,
    e: u64,
    binders: &mut Vec<String>,
    name: &dyn Fn(u64) -> String,
) -> String {
    match cert.stores.expressions.rows[e as usize].node.node.clone() {
        ExprNode::Bvar { index } => binders
            .len()
            .checked_sub(1 + index as usize)
            .map_or_else(|| format!("#{index}"), |k| binders[k].clone()),
        ExprNode::Sort { level } => format!("Sort {}", render_level(cert, level)),
        ExprNode::Const { slot, .. } => name(slot),
        ExprNode::App { function, argument } => format!(
            "({} {})",
            render_named(cert, function, binders, name),
            render_named(cert, argument, binders, name)
        ),
        ExprNode::Pi { domain, body } | ExprNode::Lam { domain, body } => {
            let lam = matches!(
                cert.stores.expressions.rows[e as usize].node.node,
                ExprNode::Lam { .. }
            );
            let binder = format!("x{}", binders.len());
            let domain = render_named(cert, domain, binders, name);
            binders.push(binder.clone());
            let body = render_named(cert, body, binders, name);
            binders.pop();
            if lam {
                format!("(fun ({binder} : {domain}) => {body})")
            } else {
                format!("(({binder} : {domain}) → {body})")
            }
        }
        other => format!("{other:?}"),
    }
}

fn slot_type(cert: &Certificate, slot: u64) -> u64 {
    cert.slots.rows[slot as usize].node.ty
}

/// The certificate being rewritten, with content indices so that a translated term reuses the
/// identifier of an existing structurally equal term.
struct Stores {
    cert: Certificate,
    expressions: HashMap<String, u64>,
    arrays: HashMap<String, u64>,
}

impl Stores {
    fn new(cert: Certificate) -> Self {
        let mut expressions = HashMap::new();
        for (id, row) in cert.stores.expressions.rows.iter().enumerate() {
            assert_eq!((row.seq, row.tag), (id as u64, 0));
            expressions
                .entry(format!("{:?}", row.node))
                .or_insert(id as u64);
        }
        let mut arrays = HashMap::new();
        for (id, row) in cert.stores.expression_arrays.rows.iter().enumerate() {
            assert_eq!((row.seq, row.tag), (id as u64, 0));
            arrays.entry(format!("{:?}", row.node)).or_insert(id as u64);
        }
        Self {
            cert,
            expressions,
            arrays,
        }
    }

    fn push_expression(&mut self, node: Expression) -> u64 {
        let rows = &mut self.cert.stores.expressions.rows;
        let seq = rows.len() as u64;
        rows.push(Row { seq, tag: 0, node });
        seq
    }

    fn expression(&mut self, node: Expression) -> u64 {
        let key = format!("{node:?}");
        if let Some(&id) = self.expressions.get(&key) {
            return id;
        }
        let id = self.push_expression(node);
        self.expressions.insert(key, id);
        id
    }

    fn array(&mut self, node: ExpressionArray) -> u64 {
        let key = format!("{node:?}");
        if let Some(&id) = self.arrays.get(&key) {
            return id;
        }
        let rows = &mut self.cert.stores.expression_arrays.rows;
        let seq = rows.len() as u64;
        rows.push(Row { seq, tag: 0, node });
        self.arrays.insert(key, seq);
        seq
    }
}

/// A renaming of declaration slots, extended to the terms and arrays that mention them.
struct Renaming {
    slots: HashMap<u64, u64>,
    expressions: HashMap<u64, u64>,
    arrays: HashMap<u64, u64>,
}

impl Renaming {
    fn new(pairs: impl IntoIterator<Item = (u64, u64)>) -> Self {
        let mut slots = HashMap::new();
        for (from, to) in pairs {
            assert!(slots.insert(from, to).is_none_or(|old| old == to));
        }
        let images: HashSet<_> = slots.values().collect();
        assert_eq!(images.len(), slots.len(), "the renaming must be injective");
        Self {
            slots,
            expressions: HashMap::new(),
            arrays: HashMap::new(),
        }
    }

    fn slot(&self, slot: u64) -> u64 {
        self.slots.get(&slot).copied().unwrap_or(slot)
    }

    fn expression(&mut self, st: &mut Stores, id: u64) -> u64 {
        if let Some(&done) = self.expressions.get(&id) {
            return done;
        }
        let old = st.cert.stores.expressions.rows[id as usize].node.clone();
        use ExprNode::*;
        let node = match old.node.clone() {
            Fvar { level, ty } => Fvar {
                level,
                ty: self.expression(st, ty),
            },
            Const { slot, levels } => Const {
                slot: self.slot(slot),
                levels,
            },
            App { function, argument } => App {
                function: self.expression(st, function),
                argument: self.expression(st, argument),
            },
            Lam { domain, body } => Lam {
                domain: self.expression(st, domain),
                body: self.expression(st, body),
            },
            Pi { domain, body } => Pi {
                domain: self.expression(st, domain),
                body: self.expression(st, body),
            },
            Let { ty, value, body } => Let {
                ty: self.expression(st, ty),
                value: self.expression(st, value),
                body: self.expression(st, body),
            },
            Proj {
                structure,
                index,
                target,
            } => Proj {
                structure: self.slot(structure),
                index,
                target: self.expression(st, target),
            },
            leaf => leaf,
        };
        let new = if node == old.node {
            id
        } else {
            let fresh = matches!(node, Fvar { .. });
            let node = Expression { node, ..old };
            // Distinct free variables may carry equal data; never merge them.
            if fresh {
                st.push_expression(node)
            } else {
                st.expression(node)
            }
        };
        self.expressions.insert(id, new);
        new
    }

    fn array(&mut self, st: &mut Stores, id: u64) -> u64 {
        if let Some(&done) = self.arrays.get(&id) {
            return done;
        }
        let old = st.cert.stores.expression_arrays.rows[id as usize]
            .node
            .clone();
        let new = match old.node {
            ArrayNode::Nil => id,
            ArrayNode::Snoc { prefix, entry } => {
                let node = ArrayNode::Snoc {
                    prefix: self.array(st, prefix),
                    entry: self.expression(st, entry),
                };
                if node == old.node {
                    id
                } else {
                    st.array(ExpressionArray { node, ..old })
                }
            }
        };
        self.arrays.insert(id, new);
        new
    }

    /// Rename every identifier of a rule row, by the field types of its schema.
    fn row(&mut self, st: &mut Stores, row: &RuleInstance) -> RuleInstance {
        let Some(schema) = catalog().rule(&row.rule) else {
            return row.clone();
        };
        let mut out = row.clone();
        for (key, field) in &mut out.fields {
            let Field::Integer(value) = field else {
                continue;
            };
            *value = match schema.fields.get(key) {
                Some(FieldType::Expression) => self.expression(st, *value),
                Some(FieldType::ExpressionArray) => self.array(st, *value),
                Some(FieldType::Slot) => self.slot(*value),
                _ => *value,
            };
        }
        out
    }
}

/// Digests of terms over the Lean declarations of the fixture, from the importer's addresses.
struct Digests<'a> {
    cert: &'a Certificate,
    addresses: HashMap<u64, hash::Digest>,
    memo: HashMap<u64, Option<hash::Digest>>,
}

impl<'a> Digests<'a> {
    fn new(cert: &'a Certificate, importer: &vlean_import::Import) -> Self {
        let mut addresses = HashMap::new();
        for decl in &importer.decls {
            let name = importer.name_string(decl.name);
            if let Some(slot) =
                (0..cert.slots.rows.len() as u64).find(|&slot| slot_name(cert, slot) == name)
            {
                addresses.insert(slot, decl.address);
            }
        }
        Self {
            cert,
            addresses,
            memo: HashMap::new(),
        }
    }

    fn level(&self, l: u64) -> hash::Digest {
        match self.cert.stores.levels.rows[l as usize].node.node {
            LevelNode::Zero => hash::level_zero(),
            LevelNode::Succ { level } => hash::level_succ(&self.level(level)),
            LevelNode::Max { left, right } => {
                hash::level_max(&self.level(left), &self.level(right))
            }
            LevelNode::Imax { left, right } => {
                hash::level_imax(&self.level(left), &self.level(right))
            }
            LevelNode::Param { index } => hash::level_param(index).unwrap(),
        }
    }

    fn levels(&self, mut array: u64) -> hash::Digest {
        let mut out = Vec::new();
        while let ArrayNode::Snoc { prefix, entry } =
            self.cert.stores.level_arrays.rows[array as usize].node.node
        {
            out.push(self.level(entry));
            array = prefix;
        }
        out.reverse();
        hash::level_list(&out).unwrap()
    }

    /// `None` when the term mentions a slot the Lean export does not declare.
    fn expression(&mut self, e: u64) -> Option<hash::Digest> {
        if let Some(done) = self.memo.get(&e) {
            return *done;
        }
        let digest = match self.cert.stores.expressions.rows[e as usize]
            .node
            .node
            .clone()
        {
            ExprNode::Bvar { index } => Some(hash::expr_bvar(index).unwrap()),
            ExprNode::Sort { level } => Some(hash::expr_sort(&self.level(level))),
            ExprNode::Const { slot, levels } => self
                .addresses
                .get(&slot)
                .map(|address| hash::expr_const(address, &self.levels(levels))),
            ExprNode::App { function, argument } => {
                match (self.expression(function), self.expression(argument)) {
                    (Some(f), Some(a)) => Some(hash::expr_app(&f, &a)),
                    _ => None,
                }
            }
            ExprNode::Lam { domain, body } => {
                match (self.expression(domain), self.expression(body)) {
                    (Some(d), Some(b)) => Some(hash::expr_lam(&d, &b)),
                    _ => None,
                }
            }
            ExprNode::Pi { domain, body } => {
                match (self.expression(domain), self.expression(body)) {
                    (Some(d), Some(b)) => Some(hash::expr_pi(&d, &b)),
                    _ => None,
                }
            }
            _ => None,
        };
        self.memo.insert(e, digest);
        digest
    }
}

/// The recursor information chain of every member of the nested block `block`, as the
/// publication rows must carry it: `previous` of each rule row and `rules` of each type row.
/// Returns the final `rules` digest (the recursor's info) per member.
fn publication_digests(
    cert: &Certificate,
    importer: &vlean_import::Import,
    block: u64,
) -> (Vec<(usize, &'static str, hash::Digest)>, Vec<hash::Digest>) {
    let mut digests = Digests::new(cert, importer);
    let rows = |rule: &str| -> Vec<usize> {
        (0..cert.rules.len())
            .filter(|&k| cert.rules[k].rule == rule && number(&cert.rules[k], "block") == block)
            .collect()
    };
    let mut heads = rows("nested-publish-type");
    heads.extend(rows("nested-publish-aux"));
    heads.sort_by_key(|&k| number(&cert.rules[k], "i"));
    let mut steps = rows("nested-publish-ctor");
    steps.extend(rows("nested-publish-rule"));
    let mut updates = Vec::new();
    let mut infos = Vec::new();
    for head in heads {
        let row = &cert.rules[head];
        let n = |key| number(row, key);
        let rec = &cert.slots.rows[n("r") as usize].node;
        let ty = digests.expression(rec.ty).expect("recursor type digest");
        let mut chain = hash::hash_tagged(
            hash::tag::INFO_REC,
            &[
                rec.u,
                n("np"),
                n("ni"),
                n("count"),
                n("nminors"),
                0,
                n("nctors"),
            ],
            &[hash::from_u32s(rec.name), ty],
        )
        .unwrap();
        for j in 0..n("nctors") {
            let step = steps
                .iter()
                .copied()
                .find(|&k| {
                    number(&cert.rules[k], "i") == n("i") && number(&cert.rules[k], "j") == j
                })
                .expect("publication row of a recursor rule");
            let rule = &cert.rules[step];
            // A constructor's address commits to the public interface of its block; the
            // importer's is the one the recorder and the import rows use.
            let address = digests.addresses[&number(rule, "k")];
            let rhs = digests
                .expression(number(rule, "rhs"))
                .expect("rule right-hand side digest");
            let item = hash::hash_tagged(
                hash::tag::REC_RULE,
                &[number(rule, "nfields")],
                &[address, rhs],
            )
            .unwrap();
            updates.push((step, "previous", chain));
            chain = hash::compress(&chain, &item);
        }
        updates.push((head, "rules", chain));
        infos.push(chain);
    }
    (updates, infos)
}

/// Rules that state structural facts about terms and arrays.
const STRUCTURAL: &[&str] = &[
    "abs-",
    "annotation-",
    "apps-",
    "array-occurs-",
    "close-",
    "concat-",
    "contains-",
    "get-",
    "ind-app",
    "ind-args-",
    "ind-member-",
    "inst-",
    "lam-tail-",
    "linst-",
    "linsts-",
    "locals-after-",
    "lparams-",
    "occurs-",
    "pi-tail-",
    "reverse-",
    "scope-clear",
    "spine-",
    "uniform-",
];

struct Rewritten {
    cert: Certificate,
    /// The family reused as the private block and the rank of its seal.
    family_rank: u64,
    recursor_infos: Vec<hash::Digest>,
}

/// Replace the private block of `CapT` by the earlier ordinary family `{CapS, CapA}`.
fn capture(honest: &Certificate, importer: &vlean_import::Import) -> Rewritten {
    let cert = honest.clone();
    let slot = |name: &str| slot_by_name(&cert, name);
    let seal = |first: u64| -> RuleInstance {
        cert.rules
            .iter()
            .find(|r| {
                r.rule == "adm-nested-block"
                    && array_slots(&cert, number(r, "block")).first() == Some(&first)
            })
            .expect("nested seal")
            .clone()
    };
    let (target, analogue) = (seal(slot("CapT")), seal(slot("CapT2")));
    let family = cert
        .rules
        .iter()
        .find(|r| {
            r.rule == "adm-family-block"
                && array_slots(&cert, number(r, "block")).first() == Some(&slot("CapS"))
        })
        .expect("family seal of {CapS, CapA}")
        .clone();
    let family_block = number(&family, "block");
    let family_rank = family.rank.unwrap();
    let mut members: Vec<_> = cert
        .rules
        .iter()
        .filter(|r| r.rule == "adm-family" && number(r, "block") == family_block)
        .collect();
    members.sort_by_key(|r| number(r, "i"));
    let family_types = array_slots(&cert, family_block);
    let family_ctors: Vec<u64> = members
        .iter()
        .flat_map(|r| array_slots(&cert, number(r, "ctors")))
        .collect();
    let family_recs = array_slots(&cert, number(&family, "rec_entries"));
    let private = |seal: &RuleInstance| -> Vec<(u64, u64)> {
        let of = |key| array_slots(&cert, number(seal, key));
        let pairs: Vec<_> = of("shadows")
            .into_iter()
            .zip(family_types.clone())
            .chain(of("shadow_ctors").into_iter().zip(family_ctors.clone()))
            .chain(of("shadow_recs").into_iter().zip(family_recs.clone()))
            .collect();
        assert_eq!(
            pairs.len(),
            family_types.len() + family_ctors.len() + family_recs.len()
        );
        pairs
    };
    // sigma: the honest private block of CapT becomes the family {CapS, CapA}.
    let mut sigma = Renaming::new(private(&target));
    // rho: the whole CapT2 derivation becomes a derivation about CapT over the same family.
    let public = |key| {
        array_slots(&cert, number(&analogue, key))
            .into_iter()
            .zip(array_slots(&cert, number(&target, key)))
    };
    let mut rho = Renaming::new(
        private(&analogue)
            .into_iter()
            .chain(public("block"))
            .chain(public("public_ctors"))
            .chain(public("public_recs"))
            .chain(
                [
                    ("CapJ2", "CapJ"),
                    ("CapJ2.mk", "CapJ.mk"),
                    ("CapJ2.rec", "CapJ.rec"),
                ]
                .map(|(from, to)| (slot(from), slot(to))),
            ),
    );

    let (block, aliases) = (number(&target, "block"), number(&target, "aliases"));
    let (block2, aliases2) = (number(&analogue, "block"), number(&analogue, "aliases"));
    let honest_rules = cert.rules.clone();
    let mut st = Stores::new(cert);
    let mut rules: Vec<RuleInstance> = Vec::new();
    let mut maps_rank = None;
    // 1. Every nested row of CapT except restoration: rename the private block in place and
    //    point the premises about its members at the family's seal.
    for row in &honest_rules {
        let nested = row.rule.starts_with("nested-") || row.rule == "adm-nested-block";
        if !nested {
            rules.push(row.clone());
            continue;
        }
        let of = |key: &str| match row.fields.get(key) {
            Some(Field::Integer(value)) => Some(*value),
            _ => None,
        };
        if row.rule.starts_with("nested-restore-") && of("aliases") == Some(aliases) {
            continue;
        }
        if row.rule.starts_with("nested-recursor-") && of("block") == Some(block) {
            continue;
        }
        let mut new = sigma.row(&mut st, row);
        if of("block") == Some(block) {
            match row.rule.as_str() {
                "nested-visit-step" => set(&mut new, "premise_2_rank", family_rank),
                "nested-scan-original" | "nested-scan-aux" => {
                    set(&mut new, "premise_1_rank", family_rank)
                }
                "nested-map-seal" => {
                    set(&mut new, "premise_1_rank", family_rank);
                    maps_rank = new.rank;
                }
                _ => (),
            }
            if new.fields.contains_key("private_rank") {
                set(&mut new, "private_rank", family_rank);
            }
        }
        rules.push(new);
    }
    let maps_rank = maps_rank.expect("nested-map-seal of CapT");
    let renamed_seal = rules
        .iter()
        .find(|r| r.rule == "adm-nested-block" && number(r, "block") == block)
        .unwrap()
        .clone();
    // 2. Restoration: the rows of the analogue CapT2, whose private block has the same shape
    //    as {CapS, CapA}, renamed onto CapT. Their premises are other restoration rows only.
    for row in &honest_rules {
        if row.rule.starts_with("nested-restore-") && number(row, "aliases") == aliases2 {
            rules.push(rho.row(&mut st, row));
        }
        if row.rule.starts_with("nested-recursor-") && number(row, "block") == block2 {
            let rule = row.rule == "nested-recursor-rule";
            let honest = honest_rules
                .iter()
                .find(|r| {
                    r.rule == row.rule
                        && number(r, "block") == block
                        && number(r, "i") == number(row, "i")
                        && (!rule || number(r, "j") == number(row, "j"))
                })
                .expect("the honest recursor row of CapT at the same position");
            let mut new = rho.row(&mut st, row);
            new.rank = honest.rank;
            set(&mut new, "private_rank", family_rank);
            set(&mut new, "premise_0_rank", maps_rank);
            set(&mut new, "premise_1_rank", family_rank);
            if rule {
                set(&mut new, "premise_2_rank", number(honest, "premise_2_rank"));
                set(&mut new, "premise_3_rank", family_rank);
            } else {
                set(&mut new, "premise_2_rank", family_rank);
            }
            // Both renamings arrive at the same context.
            for key in [
                "block",
                "shadows",
                "templates",
                "public_ctors",
                "shadow_ctors",
                "source_ctors",
                "ctor_recipes",
                "aliases",
                "targets",
                "aux_types",
                "aux_ctors",
                "ctor_sources",
                "shadow_recs",
                "public_recs",
                "hidden",
                "private_rank",
            ] {
                assert_eq!(new.fields[key], renamed_seal.fields[key], "context {key}");
            }
            rules.push(new);
        }
    }
    // 3. The published recursor types and rule right-hand sides are the restored ones.
    for (from, to) in array_slots(&st.cert, number(&analogue, "public_recs"))
        .into_iter()
        .zip(array_slots(&st.cert, number(&target, "public_recs")))
    {
        let ty = slot_type(&st.cert, from);
        st.cert.slots.rows[to as usize].node.ty = rho.expression(&mut st, ty);
    }
    for row in &mut rules {
        if !matches!(
            row.rule.as_str(),
            "nested-publish-ctor" | "nested-publish-rule"
        ) || number(row, "block") != block
        {
            continue;
        }
        let source = honest_rules
            .iter()
            .find(|r| {
                r.rule == row.rule
                    && number(r, "block") == block2
                    && number(r, "i") == number(row, "i")
                    && number(r, "j") == number(row, "j")
            })
            .expect("the analogue's publication row");
        let rhs = rho.expression(&mut st, number(source, "rhs"));
        set(row, "rhs", rhs);
    }
    // 4. Structural facts about the renamed terms and arrays: the analogue's own, renamed.
    //    The renaming is injective, so each stays true.
    let family_root = importer.blocks[importer
        .decls
        .iter()
        .find(|d| importer.name_string(d.name) == "CapS")
        .unwrap()
        .block
        .unwrap() as usize]
        .address;
    let mut present: HashSet<String> = rules.iter().map(|r| format!("{r:?}")).collect();
    for row in &honest_rules {
        if row.rank.is_some() {
            continue;
        }
        let mut new = rho.row(&mut st, row);
        if new == *row {
            continue;
        }
        if row.rule == "ctor-parent" {
            // Constructor membership of the family's own constructors, under its block root.
            if !family_types.contains(&number(&new, "c")) {
                continue;
            }
            new.fields
                .insert("root".into(), Field::Digest(hash::to_u32s(&family_root)));
        } else if has_digest(row) || !STRUCTURAL.iter().any(|p| row.rule.starts_with(p)) {
            continue;
        }
        if present.insert(format!("{new:?}")) {
            rules.push(new);
        }
    }
    st.cert.rules = rules;
    // 5. The publication chain commits to the recursor type and rules: recompute it.
    let (updates, recursor_infos) = publication_digests(&st.cert, importer, block);
    for (row, key, digest) in updates {
        st.cert.rules[row]
            .fields
            .insert(key.into(), Field::Digest(hash::to_u32s(&digest)));
    }
    Rewritten {
        cert: st.cert,
        family_rank,
        recursor_infos,
    }
}

fn names(importer: &vlean_import::Import) -> Vec<String> {
    importer
        .decls
        .iter()
        .map(|d| importer.name_string(d.name))
        .filter(|name| name.starts_with("Cap"))
        .collect()
}

fn hex(digest: &hash::Digest) -> String {
    hash::to_u32s(digest)
        .iter()
        .map(|w| format!("{w:08x}"))
        .collect()
}

const KERNEL_REC: &str = "((x0 : ((x0 : CapT) → Sort u0)) → ((x1 : ((x1 : (CapJ CapT)) → Sort u0)) → ((x2 : (x0 CapT.base)) → ((x3 : ((x3 : (CapJ CapT)) → ((x4 : (x1 x3)) → (x0 (CapT.nest x3))))) → ((x4 : ((x4 : CapS) → (x1 ((CapJ.mk CapT) x4)))) → ((x5 : CapT) → (x0 x5)))))))";
const PUBLISHED_REC: &str = "((x0 : ((x0 : CapT) → Sort u0)) → ((x1 : ((x1 : (CapJ CapT)) → Sort u0)) → ((x2 : (x0 CapT.base)) → ((x3 : ((x3 : (CapJ CapT)) → ((x4 : (x1 x3)) → (x0 (CapT.nest x3))))) → ((x4 : ((x4 : CapT) → ((x5 : (x0 x4)) → (x1 ((CapJ.mk CapT) x4))))) → ((x5 : CapT) → (x0 x5)))))))";

/// The name of a bus index, for messages.
fn bus_name(index: u16) -> String {
    use vlean_circuit::air::Bus;
    [
        Bus::Range,
        Bus::Range12,
        Bus::Check,
        Bus::ConstType,
        Bus::FamilyGroup,
        Bus::FamilyGroupChain,
        Bus::FamilySeal,
        Bus::SlotPrivate,
        Bus::ExprPrivate,
        Bus::PrivateRecItem,
        Bus::NestedStageSlot,
    ]
    .into_iter()
    .find(|bus| bus.index() == index)
    .map_or_else(|| format!("bus {index}"), |bus| format!("{bus:?}"))
}

/// What K and the reference checker say about a certificate.
#[derive(Debug)]
struct Verdict {
    refcheck: Result<(), String>,
    /// Lookups without a provider, counted per bus.
    missing: std::collections::BTreeMap<String, usize>,
    failing: std::collections::BTreeSet<String>,
    unbalanced: std::collections::BTreeSet<String>,
}

impl Verdict {
    fn accepted(&self) -> bool {
        self.missing.is_empty() && self.failing.is_empty() && self.unbalanced.is_empty()
    }
}

fn judge(harness: &nested::Mutations, cert: &Certificate) -> (Verdict, Traces) {
    let refcheck = vlean_refcheck::check(cert)
        .map(|_| ())
        .map_err(|error| error.to_string());
    let (traces, lookups) =
        vlean_prove::kernel::witness::build(&harness.circuit, cert, &harness.vk).unwrap();
    let mut missing = std::collections::BTreeMap::new();
    for (bus, _) in lookups.keys() {
        *missing.entry(bus_name(*bus)).or_insert(0) += 1;
    }
    let verdict = Verdict {
        refcheck,
        missing,
        failing: harness.failing_airs(&traces),
        unbalanced: harness
            .unbalanced_buses(&traces)
            .into_iter()
            .map(bus_name)
            .collect(),
    };
    (verdict, traces)
}

fn fixture() -> (Certificate, vlean_import::Import, Vec<String>) {
    let mut importer = vlean_import::Import::new();
    importer.read(Cursor::new(CAPTURE)).unwrap();
    let members = names(&importer);
    let names: Vec<&str> = members.iter().map(String::as_str).collect();
    let (honest, importer) = emit_with_importer(CAPTURE, &names);
    (honest, importer, members)
}

/// The forged admission of `CapT` over the public ordinary family `{CapS, CapA}`.
#[test]
fn forged_capture_unrepaired_is_rejected() {
    let (honest, importer, _) = fixture();
    let harness = nested::Mutations::new();
    vlean_refcheck::check(&honest).unwrap();
    harness.honest(&honest);
    let kernel = render(
        &honest,
        slot_type(&honest, slot_by_name(&honest, "CapT.rec")),
        &mut Vec::new(),
    );
    assert_eq!(kernel, KERNEL_REC);

    let rewritten = capture(&honest, &importer);
    let cert = &rewritten.cert;
    let published = render(
        cert,
        slot_type(cert, slot_by_name(cert, "CapT.rec")),
        &mut Vec::new(),
    );
    assert_eq!(published, PUBLISHED_REC);
    let (verdict, traces) = judge(&harness, cert);
    println!("forged, family public: {verdict:#?}");
    assert!(!verdict.accepted());
    assert!(verdict.refcheck.is_err());
    // The seal needs a private family; the family here is public.
    assert!(verdict.missing.contains_key("FamilySeal"));
    assert!(verdict.unbalanced.contains("FamilySeal"));
    reject_trace(&harness.engine, &harness.circuit, &traces, "public family");

    // A prover who only flips the seal's `private` witness bit, leaving the slots public.
    let mut flipped = traces.clone();
    let (air, rows) = rule_rows(&harness.circuit, &flipped, "adm-family-block");
    let column = witness_column(&harness.circuit, "adm-family-block", "private");
    let block_column = witness_column(&harness.circuit, "adm-family-block", "block");
    let seal = cert
        .rules
        .iter()
        .find(|r| {
            r.rule == "adm-nested-block"
                && array_slots(cert, number(r, "block")).first()
                    == Some(&slot_by_name(cert, "CapT"))
        })
        .unwrap();
    let shadows = number(seal, "shadows");
    let matrix = &mut flipped[air].as_mut().unwrap().matrix;
    let width = matrix.width;
    let mut hits = 0;
    for row in rows {
        // Expression array identifiers are stored with their arity tag.
        let stored = matrix.values[row * width + block_column];
        if stored == F::from_u64(shadows) {
            assert_eq!(matrix.values[row * width + column], F::ZERO);
            matrix.values[row * width + column] = F::ONE;
            hits += 1;
        }
    }
    assert_eq!(hits, 1, "the family seal row of the captured family");
    let unbalanced: Vec<String> = harness
        .unbalanced_buses(&flipped)
        .into_iter()
        .map(bus_name)
        .collect();
    let failing = harness.failing_airs(&flipped);
    println!(
        "seal private bit flipped in the trace: unbalanced {unbalanced:?} failing {failing:?}"
    );
    assert!(unbalanced
        .iter()
        .any(|b| b == "FamilyGroup" || b == "FamilyGroupChain"));
    reject_trace(
        &harness.engine,
        &harness.circuit,
        &flipped,
        "public family, flipped seal",
    );
}

/// The same forgery after the prover marks the captured family private, as the new seal
/// premise requires, and stops exporting it.
#[test]
fn forged_capture_with_a_private_family_is_rejected() {
    use vlean_cert::SlotRole;
    let (honest, importer, _) = fixture();
    let harness = nested::Mutations::new();
    let rewritten = capture(&honest, &importer);
    let mut cert = rewritten.cert.clone();
    let mut private = Vec::new();
    for row in &mut cert.slots.rows {
        if row.node.role.admission_rank() == Some(rewritten.family_rank) {
            row.node.role = SlotRole::Private {
                rank: rewritten.family_rank,
            };
            private.push(row.seq);
        }
    }
    cert.exports.retain(|slot| !private.contains(slot));
    let names: Vec<String> = private.iter().map(|&s| slot_name(&cert, s)).collect();
    println!("private slots: {names:?}");
    assert_eq!(names.len(), 7);
    let (verdict, traces) = judge(&harness, &cert);
    println!("forged, family private: {verdict:#?}");
    assert!(!verdict.accepted());
    assert!(verdict.refcheck.is_err());
    // The seal premise is now met, and the privacy lookups are what fail.
    assert!(!verdict.missing.contains_key("FamilySeal"));
    assert!(verdict.missing.contains_key("ExprPrivate"));
    reject_trace(&harness.engine, &harness.circuit, &traces, "private family");

    // Which lookups: print the rules and store rows whose ExprPrivate/SlotPrivate lookups fail.
    let (_, lookups) =
        vlean_prove::kernel::witness::build(&harness.circuit, &cert, &harness.vk).unwrap();
    for (bus, message) in lookups.keys() {
        let name = bus_name(*bus);
        if name == "ExprPrivate" || name == "SlotPrivate" {
            let id = message[0].as_canonical_u32() as u64;
            let what = if name == "ExprPrivate" {
                render(&cert, id >> 2, &mut Vec::new())
            } else {
                slot_name(&cert, id)
            };
            println!(
                "unprovided {name}{:?}: {what}",
                message
                    .iter()
                    .map(|m| m.as_canonical_u32())
                    .collect::<Vec<_>>()
            );
        }
    }

    // A prover who also forces the expression store's `private` flags of those terms to 0.
    let mut forced = traces.clone();
    let mut changed = 0;
    for arity in 0..4 {
        let rule = format!("expression-{arity}");
        let Some((air, _)) = harness.circuit.locate(&rule) else {
            continue;
        };
        let Some(trace) = forced[air].as_mut() else {
            continue;
        };
        let column = witness_column(&harness.circuit, &rule, "private");
        let width = trace.matrix.width;
        for row in trace.matrix.values.chunks_mut(width) {
            if row[0] == F::ONE && row[column] == F::ONE {
                row[column] = F::ZERO;
                changed += 1;
            }
        }
    }
    assert!(changed > 0);
    let failing = harness.failing_airs(&forced);
    println!("expression private flags forced to 0 ({changed} rows): failing {failing:?}");
    assert!(failing.iter().any(|air| air.starts_with("expression-")));
    reject_trace(
        &harness.engine,
        &harness.circuit,
        &forced,
        "private family, forced flags",
    );
}
fn name_index(env: &env::Env, name: &str) -> expr::N {
    (0..env.names.len() as expr::N)
        .find(|&n| env.name_string(n) == name)
        .unwrap_or_else(|| panic!("the export does not name {name}"))
}

fn declared(decls: &[Declaration], name: expr::N) -> ConstInfo {
    decls
        .iter()
        .flat_map(|decl| match decl {
            Declaration::Simple(c) => vec![c],
            Declaration::Inductive { types, ctors, recs } => {
                types.iter().chain(ctors).chain(recs).collect()
            }
        })
        .find(|c| c.name == name)
        .expect("declaration of the export")
        .clone()
}

/// A term of the recorder's store with its constants renamed.
fn rename_term(store: &mut expr::Store, names: &HashMap<expr::N, expr::N>, e: expr::E) -> expr::E {
    use expr::ExprNode as K;
    match store.node(e) {
        K::Const(n, levels) => {
            let levels = store.llist(levels).to_vec();
            store.cnst(names.get(&n).copied().unwrap_or(n), &levels)
        }
        K::App(f, a) => {
            let (f, a) = (rename_term(store, names, f), rename_term(store, names, a));
            store.app(f, a)
        }
        K::Lam(t, b) => {
            let (t, b) = (rename_term(store, names, t), rename_term(store, names, b));
            store.lam(t, b)
        }
        K::Pi(t, b) => {
            let (t, b) = (rename_term(store, names, t), rename_term(store, names, b));
            store.pi(t, b)
        }
        K::BVar(_) | K::Sort(_) => e,
        other => panic!("unexpected node {other:?} in a recursor"),
    }
}

fn digest_of(values: &[F]) -> hash::Digest {
    values.try_into().expect("eight public values")
}

/// The forged `CapT.rec` and `CapT.rec_1` in the recorder's store: the analogue `CapT2`'s
/// recursors renamed onto `CapT`, as the forged admission publishes them.
fn forged_infos(env: &mut env::Env, decls: &[Declaration]) -> HashMap<expr::N, ConstInfo> {
    let renaming: HashMap<expr::N, expr::N> = [
        ("CapT2", "CapT"),
        ("CapT2.base", "CapT.base"),
        ("CapT2.nest", "CapT.nest"),
        ("CapT2.rec", "CapT.rec"),
        ("CapT2.rec_1", "CapT.rec_1"),
        ("CapJ2", "CapJ"),
        ("CapJ2.mk", "CapJ.mk"),
        ("CapJ2.rec", "CapJ.rec"),
    ]
    .map(|(from, to)| (name_index(env, from), name_index(env, to)))
    .into_iter()
    .collect();
    let mut forged_recursors = HashMap::new();
    for (target, source) in [("CapT.rec", "CapT2.rec"), ("CapT.rec_1", "CapT2.rec_1")] {
        let kernel = declared(decls, name_index(env, target));
        let analogue = declared(decls, name_index(env, source));
        assert_eq!(kernel.lparams, analogue.lparams);
        let ConstKind::Rec {
            all: block,
            num_params,
            num_indices,
            num_motives,
            num_minors,
            k,
            rules: kernel_rules,
        } = kernel.kind.clone()
        else {
            panic!("{target} is a recursor")
        };
        let ConstKind::Rec { rules, .. } = analogue.kind.clone() else {
            panic!("{source} is a recursor")
        };
        assert_eq!(kernel_rules.len(), rules.len());
        let ty = rename_term(&mut env.store, &renaming, analogue.ty);
        assert_ne!(ty, kernel.ty);
        let rules = rules
            .into_iter()
            .map(|rule| RecRule {
                ctor: renaming[&rule.ctor],
                nfields: rule.nfields,
                rhs: rename_term(&mut env.store, &renaming, rule.rhs),
            })
            .collect();
        forged_recursors.insert(
            kernel.name,
            ConstInfo {
                name: kernel.name,
                lparams: kernel.lparams,
                ty,
                kind: ConstKind::Rec {
                    all: block,
                    num_params,
                    num_indices,
                    num_motives,
                    num_minors,
                    rules,
                    k,
                },
            },
        );
    }
    forged_recursors
}

/// The `Check` premises the publication rows now require have no derivation for the forged
/// terms: every forged recursor type and rule body is ill-typed for the kernel port, with the
/// honest environment and also with the forged recursor types staged in it. The kernel's own
/// recursor terms pass the same check.
#[test]
fn forged_recursor_terms_are_ill_typed() {
    use vlean_trace::tc::{Options, TypeChecker};
    let (mut env, decls) = env::load(Cursor::new(CAPTURE)).unwrap();
    let forged = forged_infos(&mut env, &decls);
    let honest: Vec<ConstInfo> = ["CapT.rec", "CapT.rec_1"]
        .map(|name| declared(&decls, name_index(&env, name)))
        .to_vec();
    let report = vlean_trace::check_all(&mut env, decls, Options::default());
    assert!(report.failed.is_empty(), "{:?}", report.failed);
    let terms = |c: &ConstInfo| -> Vec<expr::E> {
        let ConstKind::Rec { rules, .. } = &c.kind else {
            unreachable!()
        };
        std::iter::once(c.ty)
            .chain(rules.iter().map(|r| r.rhs))
            .collect()
    };
    let mut honest_terms = 0;
    for c in &honest {
        for term in terms(c) {
            let mut tc = TypeChecker::new(&mut env, Options::default());
            tc.check(term, &c.lparams).unwrap();
            honest_terms += 1;
        }
    }
    assert_eq!(honest_terms, 5);
    for staged in [false, true] {
        if staged {
            for c in forged.values() {
                env.add(c.clone());
            }
        }
        let mut rejected = 0;
        for c in forged.values() {
            for term in terms(c) {
                let mut tc = TypeChecker::new(&mut env, Options::default());
                let error = tc.check(term, &c.lparams).unwrap_err();
                println!("staged={staged} {}: {}", env.name_string(c.name), error.0);
                rejected += 1;
            }
        }
        assert_eq!(rejected, 5);
    }
}
/// Three batches: A, the forged admission, is rejected, so no accepted batch exports the forged
/// recursor cores. B is the honest admission. P, a batch that uses the forged recursors, may
/// still be valid relative to its imports: it imports the forged cores, which no accepted batch
/// exports.
#[test]
fn forged_three_batch_scenario_is_cut_at_the_forged_admission() {
    let harness = nested::Mutations::new();
    let mut importer = vlean_import::Import::new();
    importer.read(Cursor::new(CAPTURE)).unwrap();
    let all: Vec<String> = importer
        .decls
        .iter()
        .map(|d| importer.name_string(d.name))
        .collect();
    let empty = hash::axiom_set(&[]).unwrap();
    let recursors = ["CapT.rec", "CapT.rec_1"];

    // Batch A, as in the test above: `CapT` over the family `{CapS, CapA}`. The forged cores are
    // the kernel's recursor addresses with the forged infos. A member address commits to the
    // interface of its block, so even batch A would publish the forged infos at other addresses.
    let cap: Vec<&str> = all
        .iter()
        .map(String::as_str)
        .filter(|name| name.starts_with("Cap"))
        .collect();
    let (honest_cap, cap_importer) = emit_with_importer(CAPTURE, &cap);
    let forged = capture(&honest_cap, &cap_importer);
    let (verdict_a, _) = judge(&harness, &forged.cert);
    println!("batch A: {verdict_a:#?}");
    assert!(!verdict_a.accepted() && verdict_a.refcheck.is_err());
    let forged_cores: Vec<hash::Digest> = (0..recursors.len())
        .map(|i| {
            let address = cap_importer
                .decls
                .iter()
                .find(|d| cap_importer.name_string(d.name) == recursors[i])
                .unwrap()
                .address;
            hash::core(&address, &forged.recursor_infos[i], &empty)
        })
        .collect();

    // Batch B, honest: the recorder on the unmodified export admits everything Lean accepted
    // without the hypothesis, including `capD` and `capGood : capD = false`.
    let accepted: Vec<&str> = all
        .iter()
        .map(String::as_str)
        .filter(|name| !matches!(*name, "capBad" | "capBadHypothesis"))
        .collect();
    let (honest, mut honest_importer) = emit_with_importer(CAPTURE, &accepted);
    vlean_refcheck::check(&honest).unwrap();
    let honest_traces = harness.honest(&honest);
    let honest_exports = expected_exports(&honest, &mut honest_importer, &accepted);
    assert_eq!(
        honest_traces[EXPORTS_AIR].as_ref().unwrap().public_values,
        hash::export_tree(
            &honest_exports
                .iter()
                .map(|(_, core)| *core)
                .collect::<Vec<_>>()
        )
        .to_vec()
    );
    let exported_by_b: HashMap<&str, hash::Digest> = honest_exports.into_iter().collect();
    for name in ["capD", "capGood", "CapT.rec", "CapT.rec_1"] {
        assert!(exported_by_b.contains_key(name), "{name}");
    }

    // Batch P: `capBad` proved by reflexivity through the forged recursors.
    let (mut env, mut decls) = env::load(Cursor::new(CAPTURE)).unwrap();
    let forged_recursors = forged_infos(&mut env, &decls);
    let ConstKind::Thm { value: refl } = declared(&decls, name_index(&env, "capGood")).kind else {
        panic!("capGood is a theorem")
    };
    let bad = name_index(&env, "capBad");
    for decl in &mut decls {
        match decl {
            Declaration::Simple(c) if c.name == bad => c.kind = ConstKind::Thm { value: refl },
            Declaration::Inductive { recs, .. } => {
                for rec in recs {
                    if let Some(forged) = forged_recursors.get(&rec.name) {
                        *rec = forged.clone();
                    }
                }
            }
            _ => (),
        }
    }
    // The recorder takes addresses and infos from the importer. Give it the infos batch A
    // exports for the two recursors; it recomputes them from the environment and refuses a
    // mismatch. `capBad` no longer depends on the hypothesis.
    let mut poisoned = vlean_import::Import::new();
    poisoned.read(Cursor::new(CAPTURE)).unwrap();
    assert!(poisoned.axiom_sets[0].is_empty());
    for index in 0..poisoned.decls.len() {
        let name = poisoned.name_string(poisoned.decls[index].name);
        if let Some(i) = recursors.iter().position(|r| *r == name) {
            assert_ne!(poisoned.decls[index].info, forged.recursor_infos[i]);
            poisoned.decls[index].info = forged.recursor_infos[i];
        }
        if name == "capBad" {
            poisoned.decls[index].axioms = 0;
        }
    }
    let boundary = Boundary::from_export(&env, &decls, &mut poisoned).unwrap();
    let cert = emit_selected(env, decls, boundary, &["capBad".to_string()]).unwrap();

    // What P states.
    assert!(cert.boundary.is_none());
    assert_eq!(cert.exports.len(), 1);
    let theorem = cert.slots.rows[cert.exports[0] as usize].node.clone();
    assert_eq!(slot_name(&cert, cert.exports[0]), "capBad");
    assert_eq!(theorem.kind, SlotKind::Theorem);
    let by_digest: HashMap<[u32; 8], String> = (0..importer.decls.len())
        .map(|index| {
            let name = importer.decls[index].name;
            (
                hash::to_u32s(&importer.name_digest(name)),
                importer.name_string(name),
            )
        })
        .collect();
    let mut import_cores = Vec::new();
    let mut imported = Vec::new();
    for import in &cert.imports {
        let slot = &cert.slots.rows[import.slot as usize].node;
        let name = by_digest[&slot.name].as_str();
        let core = hash::core(
            &hash::from_u32s(import.address),
            &hash::from_u32s(import.info),
            &hash::from_u32s(import.axioms),
        );
        match recursors.iter().position(|r| *r == name) {
            // The two recursors: the forged cores, not the kernel's.
            Some(i) => {
                assert_eq!(core, forged_cores[i], "{name}");
                assert_ne!(core, exported_by_b[name], "{name}");
            }
            // Everything else: a core the honest batch B exports.
            None => assert_eq!(core, exported_by_b[name], "{name}"),
        }
        import_cores.push(core);
        imported.push((name.to_string(), import.bind_value));
    }
    println!("imports of P: {imported:?}");
    for name in recursors {
        assert!(imported.iter().any(|(n, _)| n == name), "{name}");
    }
    assert!(imported.contains(&("capD".to_string(), true)));
    // Imported slots carry no name components; name them through the importer.
    let named = |slot: u64| by_digest[&cert.slots.rows[slot as usize].node.name].clone();
    let statement = render_named(&cert, theorem.ty, &mut Vec::new(), &named);
    let proof = render_named(&cert, theorem.value.unwrap(), &mut Vec::new(), &named);
    println!("capBad : {statement}");
    println!("proof  : {proof}");
    assert_eq!(statement, "(((Eq Bool) capD) Bool.true)");
    assert_eq!(proof, "((Eq.refl Bool) capD)");
    let capd = cert
        .imports
        .iter()
        .find(|import| named(import.slot) == "capD")
        .unwrap();
    println!(
        "capD   : {}",
        render_named(
            &cert,
            cert.slots.rows[capd.slot as usize].node.value.unwrap(),
            &mut Vec::new(),
            &named
        )
    );
    let uses = |rule: &str, key: &str, name: &str| {
        cert.rules.iter().any(|row| {
            row.rule == rule
                && by_digest[&cert.slots.rows[number(row, key) as usize].node.name] == name
        })
    };
    assert!(uses("red-delta", "c", "capD"));
    assert!(uses("red-iota", "r", "CapT.rec"));
    assert!(uses("red-iota", "r", "CapT.rec_1"));

    let (verdict_p, traces) = judge(&harness, &cert);
    println!("batch P: {verdict_p:#?}");
    // P checks relative to its imports. Its two recursor imports are the forged cores, which
    // only the rejected batch A could have exported; batch B exports other cores for them.
    for (i, name) in recursors.iter().enumerate() {
        assert_ne!(forged_cores[i], exported_by_b[name]);
    }
    if !verdict_p.accepted() {
        println!("batch P is rejected on its own as well");
        return;
    }

    // Public values. IMPORTS folds the cores checked above. EXPORTS is the single core of
    // `capBad`: the address and info the importer computes from the Lean statement
    // `capD = true`, with the empty axiom set.
    let imports_pv = digest_of(&traces[IMPORTS_AIR].as_ref().unwrap().public_values);
    let exports_pv = digest_of(&traces[EXPORTS_AIR].as_ref().unwrap().public_values);
    assert_eq!(imports_pv, hash::import_fold(&import_cores).unwrap());
    let index = importer
        .decls
        .iter()
        .position(|d| importer.name_string(d.name) == "capBad")
        .unwrap();
    let lean = importer.decls[index].clone();
    let core = hash::core(&lean.address, &lean.info, &empty);
    assert_eq!(exports_pv, hash::export_tree(&[core]));
    // Lean's own `capBad` rests on the hypothesis axiom; P's does not.
    assert_ne!(importer.core(index as u32), core);
    println!("capBad address: {}", hex(&lean.address));
    println!("capBad axioms : {} (empty set)", hex(&empty));
    println!("IMPORTS public value: {}", hex(&imports_pv));
    println!("EXPORTS public value: {}", hex(&exports_pv));
}

/// Cert-level privacy mutations of an honest nested admission (`CapT` with its fresh private
/// block). The witness builder derives every `private` witness flag from the slot roles, so a
/// role change here is a prover who sets the flags consistently everywhere.
#[test]
fn privacy_mutations_of_an_honest_nested_admission_are_rejected() {
    use vlean_cert::SlotRole;
    let mut importer = vlean_import::Import::new();
    importer.read(Cursor::new(CAPTURE)).unwrap();
    let all: Vec<String> = importer
        .decls
        .iter()
        .map(|d| importer.name_string(d.name))
        .filter(|name| !matches!(name.as_str(), "capBad" | "capBadHypothesis"))
        .collect();
    let all: Vec<&str> = all.iter().map(String::as_str).collect();
    let honest = emit(CAPTURE, &all);
    let harness = nested::Mutations::new();
    vlean_refcheck::check(&honest).unwrap();
    harness.honest(&honest);
    let seal = honest
        .rules
        .iter()
        .find(|r| {
            r.rule == "adm-nested-block"
                && array_slots(&honest, number(r, "block")).first()
                    == Some(&slot_by_name(&honest, "CapT"))
        })
        .unwrap()
        .clone();
    let of = |key: &str| array_slots(&honest, number(&seal, key));
    let (shadows, shadow_ctors, shadow_recs) =
        (of("shadows"), of("shadow_ctors"), of("shadow_recs"));
    for &slot in shadows.iter().chain(&shadow_ctors).chain(&shadow_recs) {
        assert!(honest.slots.rows[slot as usize].node.role.is_private());
    }
    let private_rank = number(&seal, "private_rank");
    let last = seal.rank.unwrap();
    let first = number(&seal, "first");
    println!(
        "CapT: private block {:?} at rank {private_rank}, public interval [{first}, {last}]",
        shadows
            .iter()
            .chain(&shadow_ctors)
            .chain(&shadow_recs)
            .map(|&s| slot_name(&honest, s))
            .collect::<Vec<_>>()
    );
    let publish = |cert: &mut Certificate, slot: u64| {
        let rank = cert.slots.rows[slot as usize]
            .node
            .role
            .admission_rank()
            .unwrap();
        cert.slots.rows[slot as usize].node.role = SlotRole::Admitted { rank };
    };
    let hide = |cert: &mut Certificate, slot: u64| {
        let rank = cert.slots.rows[slot as usize]
            .node
            .role
            .admission_rank()
            .unwrap();
        cert.slots.rows[slot as usize].node.role = SlotRole::Private { rank };
        cert.exports.retain(|&id| id != slot);
    };
    let mut cases: Vec<(&str, Certificate)> = Vec::new();
    let mut case = |label: &'static str, f: &dyn Fn(&mut Certificate)| {
        let mut cert = honest.clone();
        f(&mut cert);
        cases.push((label, cert));
    };
    case("one private recursor made public", &|c| {
        publish(c, shadow_recs[0])
    });
    case("one private constructor made public", &|c| {
        publish(c, shadow_ctors[0])
    });
    case("the private copy of CapT made public", &|c| {
        publish(c, shadows[0])
    });
    case("the auxiliary private type made public", &|c| {
        publish(c, shadows[1])
    });
    case("the whole private block public", &|c| {
        for &s in shadows.iter().chain(&shadow_ctors).chain(&shadow_recs) {
            publish(c, s)
        }
    });
    case("public CapT.rec_1 made private", &|c| {
        hide(c, slot_by_name(c, "CapT.rec_1"))
    });
    case("public CapT.nest made private", &|c| {
        hide(c, slot_by_name(c, "CapT.nest"))
    });
    case("public CapT made private", &|c| {
        hide(c, slot_by_name(c, "CapT"))
    });
    case("container CapJ made private", &|c| {
        for name in ["CapJ", "CapJ.mk", "CapJ.rec"] {
            hide(c, slot_by_name(c, name))
        }
    });
    case("external field type CapS made private", &|c| {
        for name in [
            "CapS",
            "CapA",
            "CapS.base",
            "CapS.nest",
            "CapA.mk",
            "CapS.rec",
            "CapA.rec",
        ] {
            hide(c, slot_by_name(c, name))
        }
    });
    case("private slot exported", &|c| c.exports.push(shadow_recs[0]));
    case("a definition made private", &|c| {
        hide(c, slot_by_name(c, "capD"))
    });
    case(
        "publication cites another sort for the recursor type",
        &|c| {
            let i = (0..c.rules.len())
                .find(|&i| {
                    c.rules[i].rule == "nested-publish-type"
                        && number(&c.rules[i], "block") == number(&seal, "block")
                })
                .unwrap();
            let other = number(&c.rules[i], "entry");
            assert_ne!(other, number(&c.rules[i], "S"));
            set(&mut c.rules[i], "S", other);
        },
    );
    case("stage outside the interval (rank = last)", &|c| {
        let i = (0..c.rules.len())
            .find(|&i| {
                c.rules[i].rule == "nested-stage"
                    && number(&c.rules[i], "block") == number(&seal, "block")
            })
            .unwrap();
        c.rules[i].rank = Some(last);
    });
    case("stage a slot of another declaration", &|c| {
        let i = (0..c.rules.len())
            .find(|&i| {
                c.rules[i].rule == "nested-stage"
                    && number(&c.rules[i], "block") == number(&seal, "block")
            })
            .unwrap();
        let other = slot_by_name(c, "capD");
        set(&mut c.rules[i], "c", other);
    });
    drop(case);
    for (label, cert) in &cases {
        let refcheck = vlean_refcheck::check(cert)
            .map(|_| ())
            .map_err(|e| e.to_string());
        let built = catch_unwind(AssertUnwindSafe(|| {
            vlean_prove::kernel::witness::build(&harness.circuit, cert, &harness.vk)
        }));
        let summary = match built {
            Ok(Ok((traces, lookups))) => {
                let mut missing = std::collections::BTreeMap::new();
                for (bus, _) in lookups.keys() {
                    *missing.entry(bus_name(*bus)).or_insert(0usize) += 1;
                }
                let failing = harness.failing_airs(&traces);
                let unbalanced: Vec<String> = harness
                    .unbalanced_buses(&traces)
                    .into_iter()
                    .map(bus_name)
                    .collect();
                assert!(
                    !failing.is_empty() || !unbalanced.is_empty(),
                    "{label}: K accepts"
                );
                reject_trace(&harness.engine, &harness.circuit, &traces, label);
                format!("K: missing {missing:?} failing {failing:?} unbalanced {unbalanced:?}")
            }
            Ok(Err(error)) => format!("K: witness generation refuses: {error}"),
            Err(payload) => format!("K: witness generation panics: {}", panic_message(&*payload)),
        };
        println!("MUTATION {label}\n    refcheck: {refcheck:?}\n    {summary}");
        assert!(refcheck.is_err(), "{label}: the reference checker accepts");
    }
}

const SHARED: &str = include_str!("../../../../../tests/lean/NestedSharedFamily.ndjson");

/// Two public nested blocks `ShT1` and `ShT2` with isomorphic auxiliary blocks. The rewrite
/// points every nested row of `ShT2` at the private family admitted for `ShT1`, leaving
/// `ShT2`'s own private family unused. A private family serving two public blocks is only
/// acceptable if what `ShT2` publishes is still the kernel's content.
#[test]
fn a_private_family_shared_by_two_public_blocks_publishes_the_kernel_content() {
    let mut importer = vlean_import::Import::new();
    importer.read(Cursor::new(SHARED)).unwrap();
    let all: Vec<String> = importer
        .decls
        .iter()
        .map(|d| importer.name_string(d.name))
        .filter(|name| name.starts_with("Sh"))
        .collect();
    let names: Vec<&str> = all.iter().map(String::as_str).collect();
    let (honest, mut importer) = emit_with_importer(SHARED, &names);
    let harness = nested::Mutations::new();
    vlean_refcheck::check(&honest).unwrap();
    let honest_traces = harness.honest(&honest);

    let seal = |first: &str| -> RuleInstance {
        honest
            .rules
            .iter()
            .find(|r| {
                r.rule == "adm-nested-block"
                    && array_slots(&honest, number(r, "block")).first()
                        == Some(&slot_by_name(&honest, first))
            })
            .unwrap()
            .clone()
    };
    let (one, two) = (seal("ShT1"), seal("ShT2"));
    let private = |seal: &RuleInstance| -> Vec<u64> {
        ["shadows", "shadow_ctors", "shadow_recs"]
            .into_iter()
            .flat_map(|key| array_slots(&honest, number(seal, key)))
            .collect()
    };
    let (family_one, family_two) = (private(&one), private(&two));
    assert_eq!(family_one.len(), family_two.len());
    let rank_one = number(&one, "private_rank");
    let (block_two, aliases_two) = (number(&two, "block"), number(&two, "aliases"));
    let mut sigma = Renaming::new(family_two.iter().copied().zip(family_one.iter().copied()));
    let honest_rules = honest.rules.clone();
    let mut st = Stores::new(honest.clone());
    let mut rules: Vec<RuleInstance> = Vec::new();
    for row in &honest_rules {
        let nested = row.rule.starts_with("nested-") || row.rule == "adm-nested-block";
        if !nested {
            rules.push(row.clone());
            continue;
        }
        let of = |key: &str| match row.fields.get(key) {
            Some(Field::Integer(value)) => Some(*value),
            _ => None,
        };
        let ours = of("block") == Some(block_two) || of("aliases") == Some(aliases_two);
        let mut new = sigma.row(&mut st, row);
        if ours {
            match row.rule.as_str() {
                "nested-visit-step" => set(&mut new, "premise_2_rank", rank_one),
                "nested-scan-original" | "nested-scan-aux" | "nested-map-seal" => {
                    set(&mut new, "premise_1_rank", rank_one)
                }
                "nested-recursor-type" => {
                    set(&mut new, "premise_1_rank", rank_one);
                    set(&mut new, "premise_2_rank", rank_one);
                }
                "nested-recursor-rule" => {
                    set(&mut new, "premise_1_rank", rank_one);
                    set(&mut new, "premise_3_rank", rank_one);
                }
                _ => (),
            }
            if new.fields.contains_key("private_rank") {
                set(&mut new, "private_rank", rank_one);
            }
        }
        rules.push(new);
    }
    let mut present: HashSet<String> = rules.iter().map(|r| format!("{r:?}")).collect();
    for row in &honest_rules {
        if row.rank.is_some() {
            continue;
        }
        let new = sigma.row(&mut st, row);
        if new == *row || has_digest(row) || !STRUCTURAL.iter().any(|p| row.rule.starts_with(p)) {
            continue;
        }
        if present.insert(format!("{new:?}")) {
            rules.push(new);
        }
    }
    st.cert.rules = rules;
    let cert = st.cert;
    let renamed_seal = cert
        .rules
        .iter()
        .find(|r| r.rule == "adm-nested-block" && number(r, "block") == block_two)
        .unwrap();
    assert_eq!(
        array_slots(&cert, number(renamed_seal, "shadows")),
        array_slots(&honest, number(&one, "shadows"))
    );
    assert_eq!(number(renamed_seal, "private_rank"), rank_one);

    let (verdict, traces) = judge(&harness, &cert);
    println!("shared private family: {verdict:#?}");
    if verdict.accepted() {
        // Accepted: then the exports must be exactly the honest (kernel) cores.
        assert!(verdict.refcheck.is_ok());
        harness
            .engine
            .debug(&harness.circuit.airs(), &proving_ctx(&traces));
        let expected = expected_exports(&cert, &mut importer, &names);
        let root = hash::export_tree(&expected.iter().map(|(_, core)| *core).collect::<Vec<_>>());
        assert_eq!(traces[EXPORTS_AIR].as_ref().unwrap().public_values, root);
        assert_eq!(
            traces[EXPORTS_AIR].as_ref().unwrap().public_values,
            honest_traces[EXPORTS_AIR].as_ref().unwrap().public_values
        );
        println!("accepted, and the exported cores are the importer's (kernel content)");
    } else {
        assert!(verdict.refcheck.is_err());
        println!("rejected");
    }
}
