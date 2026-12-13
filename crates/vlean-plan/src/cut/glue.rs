//! Single-store replay oracle. The only inputs are serialized piece contents.
//! Identify nodes only where a shared declaration interface or a judgment
//! junction forces equality. Unrelated binder witnesses keep separate ids.
use eyre::{ensure, OptionExt, Result};
use std::borrow::Cow;
use std::collections::{BTreeMap, HashMap, HashSet};
use vlean_cert::{
    schema::{catalog, FieldType},
    *,
};
use vlean_refcheck::{check, dependencies::observe_piece, CheckedOpening};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
enum Table {
    Expr,
    Level,
    Ea,
    La,
    Slot,
    Ax,
}
type Key = (usize, Table, Id);

#[derive(Clone, PartialEq, Debug)]
enum Data {
    Expr(Expression),
    Level(Level),
    Ea(ExpressionArray),
    La(LevelArray),
    Slot(Slot),
    Ax(AxiomSet),
}
impl Data {
    fn visit(&mut self, mut ref_id: impl FnMut(Table, &mut Id)) {
        use Table::*;
        match self {
            Self::Expr(e) => {
                ref_id(Ax, &mut e.ax);
                match &mut e.node {
                    ExprNode::Fvar { ty, .. } => ref_id(Expr, ty),
                    ExprNode::Sort { level } => ref_id(Level, level),
                    ExprNode::Const { slot, levels } => {
                        ref_id(Slot, slot);
                        ref_id(La, levels);
                    }
                    ExprNode::App {
                        function: a,
                        argument: b,
                    }
                    | ExprNode::Lam { domain: a, body: b }
                    | ExprNode::Pi { domain: a, body: b } => {
                        ref_id(Expr, a);
                        ref_id(Expr, b);
                    }
                    ExprNode::Let { ty, value, body } => {
                        ref_id(Expr, ty);
                        ref_id(Expr, value);
                        ref_id(Expr, body);
                    }
                    ExprNode::Proj {
                        structure, target, ..
                    } => {
                        ref_id(Slot, structure);
                        ref_id(Expr, target);
                    }
                    _ => (),
                }
            }
            Self::Level(l) => match &mut l.node {
                LevelNode::Succ { level } => ref_id(Level, level),
                LevelNode::Max { left, right } | LevelNode::Imax { left, right } => {
                    ref_id(Level, left);
                    ref_id(Level, right);
                }
                _ => (),
            },
            Self::Ea(a) => {
                if let ArrayNode::Snoc { prefix, entry } = &mut a.node {
                    ref_id(Ea, prefix);
                    ref_id(Expr, entry);
                }
            }
            Self::La(a) => {
                if let ArrayNode::Snoc { prefix, entry } = &mut a.node {
                    ref_id(La, prefix);
                    ref_id(Level, entry);
                }
            }
            Self::Slot(s) => {
                ref_id(Expr, &mut s.ty);
                if let Some(v) = &mut s.value {
                    ref_id(Expr, v);
                }
                ref_id(Ax, &mut s.ax);
            }
            Self::Ax(s) => s.id = 0,
        }
    }
    fn structure(&self, piece: usize) -> (Self, Vec<Key>) {
        let mut shape = self.clone();
        let mut children = vec![];
        shape.visit(|t, id| {
            children.push((piece, t, *id));
            *id = 0;
        });
        (shape, children)
    }
}

#[derive(Default)]
struct StoresToMerge {
    data: BTreeMap<Key, Data>,
    parents: HashMap<Key, Key>,
}
impl StoresToMerge {
    fn root(&self, mut k: Key) -> Key {
        while let Some(&p) = self.parents.get(&k) {
            k = p;
        }
        k
    }
    fn identify(&mut self, a: Key, b: Key) -> Result<()> {
        let mut stack = vec![(a, b)];
        while let Some((a, b)) = stack.pop() {
            let (a, b) = (self.root(a), self.root(b));
            if a == b {
                continue;
            }
            let (sa, ca) = self.data[&a].structure(a.0);
            let (sb, cb) = self.data[&b].structure(b.0);
            ensure!(
                sa == sb,
                "incompatible store rows at junction {a:?} / {b:?}"
            );
            self.parents.insert(a.max(b), a.min(b));
            stack.extend(ca.into_iter().zip(cb));
        }
        Ok(())
    }
    fn numbering(&self) -> Result<HashMap<Key, Id>> {
        let mut numbers = HashMap::new();
        let mut visiting = HashSet::new();
        let mut next = BTreeMap::new();
        for &key in self.data.keys() {
            let mut stack = vec![(self.root(key), false)];
            while let Some((k, post)) = stack.pop() {
                if numbers.contains_key(&k) {
                    continue;
                }
                if post {
                    visiting.remove(&k);
                    let n = next.entry(k.1).or_insert(0);
                    numbers.insert(k, *n);
                    *n += 1;
                } else {
                    ensure!(visiting.insert(k), "cyclic store junction");
                    stack.push((k, true));
                    let (_, children) = self.data[&k].structure(k.0);
                    stack.extend(
                        children
                            .into_iter()
                            .filter(|c| c.1 == k.1)
                            .map(|c| (self.root(c), false)),
                    );
                }
            }
        }
        for &k in self.data.keys() {
            numbers.insert(k, numbers[&self.root(k)]);
        }
        Ok(numbers)
    }
}
fn empty<T>() -> Store<T> {
    Store {
        providers: 1,
        rows: vec![],
    }
}
fn add<T>(s: &mut Store<T>, seq: Id, node: T) {
    s.rows.push(Row { seq, tag: 0, node });
}

pub fn glue(pieces: &[&Certificate]) -> Result<Certificate> {
    let c = assemble_glued(pieces.iter().copied().map(Cow::Borrowed).collect())?;
    check(&c)?;
    Ok(c)
}

pub(crate) fn assemble_glued(pieces: Vec<Cow<'_, Certificate>>) -> Result<Certificate> {
    super::check_import_agreement(pieces.iter().map(AsRef::as_ref))?;
    let mut world = StoresToMerge::default();
    let mut slots: HashMap<(Digest, Digest, Digest), (Key, usize)> = HashMap::new();
    let mut providers = HashMap::new();
    let mut rank_base = 0;
    let mut remaps = Vec::with_capacity(pieces.len());
    let mut imports: Vec<(usize, Import)> = vec![];
    let mut exports = vec![];
    for (i, c) in pieces.iter().enumerate() {
        let b = check(c)?;
        let edges = observe_piece(c)?;
        macro_rules! load {
            ($s:expr,$t:ident) => {
                for r in &$s.rows {
                    world.data.insert(
                        (i, Table::$t, r.id($s.providers).unwrap()),
                        Data::$t(r.node.clone()),
                    );
                }
            };
        }
        load!(c.stores.expressions, Expr);
        load!(c.stores.levels, Level);
        load!(c.stores.expression_arrays, Ea);
        load!(c.stores.level_arrays, La);
        for r in &c.slots.rows {
            let mut slot = r.node.clone();
            if let SlotRole::Admitted { rank } | SlotRole::Private { rank } = &mut slot.role {
                *rank += rank_base;
            }
            world.data.insert(
                (i, Table::Slot, r.id(c.slots.providers).unwrap()),
                Data::Slot(slot),
            );
        }
        for ax in &c.stores.axiom_sets {
            world
                .data
                .insert((i, Table::Ax, ax.id), Data::Ax(ax.clone()));
        }
        for d in c.declaration_imports() {
            let key = (i, Table::Slot, d.slot);
            if let Some(&(old, index)) = slots.get(&(d.address, d.info, d.axioms)) {
                world.identify(old, key)?;
                let kept: &mut Import = &mut imports[index].1;
                ensure!(
                    kept.info_fields == d.info_fields && kept.recursor_rules == d.recursor_rules,
                    "shared declaration interface opening"
                );
                kept.bind_type |= d.bind_type;
                kept.bind_value |= d.bind_value;
            } else {
                slots.insert((d.address, d.info, d.axioms), (key, imports.len()));
                imports.push((i, d.clone()));
            }
        }
        let mut assumed = vec![];
        for (op, core) in b.import_openings.iter().zip(&b.imports) {
            if let CheckedOpening::Judgment { opening, .. } = *op {
                let &(p, source, rank): &(usize, Judgment, u64) = providers
                    .get(&vlean_hash::to_u32s(&core.digest()))
                    .ok_or_eyre("no earlier judgment provider")?;
                let t = if opening.kind == JudgmentKind::LvlLeq {
                    Table::Level
                } else {
                    Table::Expr
                };
                world.identify((p, t, source.left), (i, t, opening.left))?;
                world.identify((p, t, source.right), (i, t, opening.right))?;
                assumed.push((opening, rank));
            }
        }
        // Store only the changes that cannot be computed from the piece's
        // rank base. Cloning the rule fields now retains a second whole
        // derivation throughout store numbering.
        let mut patches = vec![];
        for (row, e) in edges.into_iter().enumerate() {
            for (idx, opening) in e.assumptions {
                let (_, rank) = assumed
                    .iter()
                    .find(|(j, _)| *j == opening)
                    .ok_or_eyre("missing assumption at junction")?;
                patches.push((row, idx, *rank));
            }
        }
        remaps.push((rank_base, patches));
        let boundary = c.boundary.as_ref().ok_or_eyre("expected piece boundary")?;
        for (e, core) in boundary.exports.iter().zip(&b.exports) {
            match e {
                ExportEntry::Declaration(slot) => exports.push((i, Table::Slot, *slot)),
                ExportEntry::Judgment {
                    opening,
                    provider_rank,
                } => {
                    providers.insert(
                        vlean_hash::to_u32s(&core.digest()),
                        (i, *opening, provider_rank + rank_base),
                    );
                }
            }
        }
        rank_base += c.rules.iter().filter_map(|r| r.rank).max().unwrap_or(0);
    }
    drop(slots);
    drop(providers);
    let ids = world.numbering()?;
    let mut c = Certificate {
        stores: Stores {
            expressions: empty(),
            levels: empty(),
            expression_arrays: empty(),
            level_arrays: empty(),
            axiom_sets: vec![],
        },
        slots: empty(),
        rules: Vec::with_capacity(pieces.iter().map(|piece| piece.rules.len()).sum()),
        imports: vec![],
        exports: exports.iter().map(|k| ids[k]).collect(),
        boundary: None,
    };
    let mut rows: Vec<_> = world
        .data
        .keys()
        .copied()
        .filter(|k| !world.parents.contains_key(k))
        .collect();
    rows.sort_unstable_by_key(|k| (k.1, ids[k]));
    for k in rows {
        let mut node = world.data.remove(&k).unwrap();
        node.visit(|t, id| *id = ids[&(k.0, t, *id)]);
        let seq = ids[&k];
        match node {
            Data::Expr(x) => add(&mut c.stores.expressions, seq, x),
            Data::Level(x) => add(&mut c.stores.levels, seq, x),
            Data::Ea(x) => add(&mut c.stores.expression_arrays, seq, x),
            Data::La(x) => add(&mut c.stores.level_arrays, seq, x),
            Data::Slot(x) => add(&mut c.slots, seq, x),
            Data::Ax(mut x) => {
                x.id = seq;
                c.stores.axiom_sets.push(x);
            }
        }
    }
    drop(world);
    for (i, mut d) in imports {
        d.slot = ids[&(i, Table::Slot, d.slot)];
        c.imports.push(d);
    }
    for (i, (piece, (rank_base, patches))) in pieces.into_iter().zip(remaps).enumerate() {
        let mut patches = patches.into_iter().peekable();
        // All junctions and store ids are fixed. Scratch-backed inputs can
        // give up their field maps here instead of duplicating the derivation.
        let start = c.rules.len();
        match piece {
            Cow::Borrowed(piece) => c.rules.extend_from_slice(&piece.rules),
            Cow::Owned(piece) => c.rules.extend(piece.rules),
        }
        for (row, r) in c.rules[start..].iter_mut().enumerate() {
            r.rank = r.rank.map(|x| x + rank_base);
            for (name, value) in &mut r.fields {
                if name.starts_with("premise_") && name.ends_with("_rank") {
                    if let Field::Integer(rank) = value {
                        if *rank > 0 {
                            *rank += rank_base;
                        }
                    }
                }
            }
            while patches.peek().is_some_and(|p| p.0 == row) {
                let (_, idx, rank) = patches.next().unwrap();
                r.fields
                    .insert(format!("premise_{idx}_rank"), Field::Integer(rank));
            }
            for (name, t) in &catalog().rule(&r.rule).unwrap().fields {
                let t = match t {
                    FieldType::Expression => Table::Expr,
                    FieldType::Level => Table::Level,
                    FieldType::ExpressionArray => Table::Ea,
                    FieldType::LevelArray => Table::La,
                    FieldType::Slot => Table::Slot,
                    FieldType::AxiomSet => Table::Ax,
                    _ => continue,
                };
                if let Field::Integer(id) = r.fields.get_mut(name).unwrap() {
                    *id = ids[&(i, t, *id)];
                }
            }
        }
    }
    ensure!(c.exports.len() == 1, "glue needs one admitted declaration");
    Ok(c)
}
