//! Re-hash saved certificates against a fresh Lean export, keeping their recorded derivations.
//!
//! The recorder's route through a proof changes over time, so recording a fixture's declarations
//! again can lose rules that tests rely on. Each certificate keeps its rules and stores instead.
//! Its slots are named by aligning their stored types and values with the export. Every import
//! takes the entry that a current recording of that declaration produces. Slot names, axiom sets,
//! `digest` rows and constructor parent roots are recomputed. The reference checker must accept
//! the result, with the export cores of a fresh recording of the same declarations.
//!
//! The export must hold the declarations the certificates were recorded from. Alignment checks
//! structure, kinds and universe counts, but a changed proof that names another constant of the
//! same shape would be followed. Certificates with a mixed boundary or other digest-valued rule
//! fields are refused.
use std::{
    collections::{HashMap, HashSet},
    error::Error,
    fs,
    io::BufReader,
    path::PathBuf,
};
use vlean_cert::{
    ArrayNode, Certificate, ExprNode, Field, Format, Id, Import, LevelNode, NameComponent, SlotKind,
};
use vlean_hash as h;
use vlean_trace::{
    certificate,
    env::{self, ConstInfo, ConstKind, Declaration},
    expr::ExprNode as Kernel,
};

type R<T> = Result<T, Box<dyn Error>>;

fn joined(parts: &[NameComponent]) -> String {
    parts
        .iter()
        .map(|component| match component {
            NameComponent::Str(text) | NameComponent::Num(text) => text.clone(),
        })
        .collect::<Vec<_>>()
        .join(".")
}

fn index<T>(store: &vlean_cert::Store<T>) -> HashMap<Id, usize> {
    store
        .rows
        .iter()
        .enumerate()
        .map(|(i, row)| (row.id(store.providers).expect("valid store ID"), i))
        .collect()
}

fn integer(fields: &vlean_cert::Fields, key: &str) -> R<u64> {
    match fields.get(key) {
        Some(Field::Integer(n)) => Ok(*n),
        _ => Err(format!("missing integer field {key}").into()),
    }
}

fn kind(constant: &ConstInfo) -> SlotKind {
    match &constant.kind {
        ConstKind::Axiom => SlotKind::Axiom,
        ConstKind::Def { .. } => SlotKind::Definition,
        ConstKind::Thm { .. } | ConstKind::ReplacedThm => SlotKind::Theorem,
        ConstKind::Opaque { .. } => SlotKind::Opaque,
        ConstKind::Quot(k) => k.slot_kind(),
        ConstKind::Induct { .. } => SlotKind::Inductive,
        ConstKind::Ctor { .. } => SlotKind::Constructor,
        ConstKind::Rec { .. } => SlotKind::Recursor,
    }
}

fn exported_names(cert: &Certificate) -> R<Vec<String>> {
    let slots = index(&cert.slots);
    cert.exports
        .iter()
        .map(|id| {
            let slot = slots.get(id).ok_or("missing exported fixture slot")?;
            Ok(joined(&cert.slots.rows[*slot].node.name_components))
        })
        .collect()
}

struct Export {
    bytes: Vec<u8>,
    source: vlean_import::Import,
    consts: HashMap<u32, ConstInfo>,
    store: vlean_trace::expr::Store,
    by_name: HashMap<String, u32>,
    decl: HashMap<u32, usize>,
    by_address: HashMap<[u32; 8], u32>,
}

impl Export {
    fn new(bytes: Vec<u8>) -> R<Self> {
        let (environment, decls, source) = env::load_with_import(bytes.as_slice())?;
        let mut consts = environment.consts.clone();
        for d in decls {
            match d {
                Declaration::Simple(c) => {
                    consts.insert(c.name, c);
                }
                Declaration::Inductive { types, ctors, recs } => {
                    for c in types.into_iter().chain(ctors).chain(recs) {
                        consts.insert(c.name, c);
                    }
                }
            }
        }
        let by_name = consts
            .keys()
            .map(|&n| (environment.name_string(n), n))
            .collect();
        let decl = source
            .decls
            .iter()
            .enumerate()
            .map(|(i, d)| (d.name, i))
            .collect();
        let by_address = source
            .decls
            .iter()
            .map(|d| (h::to_u32s(&d.address), d.name))
            .collect();
        Ok(Self {
            bytes,
            source,
            consts,
            store: environment.store,
            by_name,
            decl,
            by_address,
        })
    }

    fn record(&self, names: &[String]) -> R<Certificate> {
        let mut source = vlean_import::Import::new();
        source.read(self.bytes.as_slice())?;
        let (environment, decls) = env::load(self.bytes.as_slice())?;
        let boundary = certificate::Boundary::from_export(&environment, &decls, &mut source)?;
        Ok(certificate::emit_selected(
            environment,
            decls,
            boundary,
            names,
        )?)
    }

    fn declaration(&self, name: u32) -> R<&vlean_import::Decl> {
        let i = self.decl.get(&name).ok_or("constant without an address")?;
        Ok(&self.source.decls[*i])
    }

    /// Name the slots reachable from `work` by matching stored types and values with the export.
    fn align(&self, cert: &Certificate, names: &mut HashMap<Id, u32>, mut work: Vec<Id>) -> R<()> {
        let slots = index(&cert.slots);
        let expressions = index(&cert.stores.expressions);
        let mut seen = HashSet::new();
        while let Some(id) = work.pop() {
            let constant = &self.consts[&names[&id]];
            let slot = &cert.slots.rows[slots[&id]].node;
            if kind(constant) != slot.kind || constant.lparams.len() as u64 != slot.u {
                return Err(
                    format!("slot {id} differs in kind or universes from the export").into(),
                );
            }
            let mut pairs = vec![(slot.ty, constant.ty)];
            if let (Some(value), Some(expected)) = (slot.value, constant.value()) {
                pairs.push((value, expected));
            }
            while let Some((stored, exported)) = pairs.pop() {
                if !seen.insert((stored, exported)) {
                    continue;
                }
                let mut bind = |slot: Id, n: u32| match names.insert(slot, n) {
                    None => {
                        work.push(slot);
                        Ok(())
                    }
                    Some(m) if m == n => Ok(()),
                    Some(_) => Err(format!("slot {slot} stands for two constants")),
                };
                let node = &cert.stores.expressions.rows[expressions[&stored]].node.node;
                match (node, self.store.node(exported)) {
                    (ExprNode::Const { slot, .. }, Kernel::Const(n, _)) => bind(*slot, n)?,
                    (ExprNode::App { function, argument }, Kernel::App(f, a)) => {
                        pairs.extend([(*function, f), (*argument, a)])
                    }
                    (ExprNode::Lam { domain, body }, Kernel::Lam(d, b))
                    | (ExprNode::Pi { domain, body }, Kernel::Pi(d, b)) => {
                        pairs.extend([(*domain, d), (*body, b)])
                    }
                    (ExprNode::Let { ty, value, body }, Kernel::Let(t, v, b)) => {
                        pairs.extend([(*ty, t), (*value, v), (*body, b)])
                    }
                    (
                        ExprNode::Proj {
                            structure, target, ..
                        },
                        Kernel::Proj(n, _, e),
                    ) => {
                        bind(*structure, n)?;
                        pairs.push((*target, e));
                    }
                    (ExprNode::Bvar { .. }, Kernel::BVar(_))
                    | (ExprNode::Sort { .. }, Kernel::Sort(_))
                    | (ExprNode::Nat { .. }, Kernel::NatLit(_))
                    | (ExprNode::Str { .. }, Kernel::StrLit(_)) => {}
                    (stored, exported) => {
                        return Err(format!(
                            "slot {id} does not match the export: {stored:?} and {exported:?}"
                        )
                        .into())
                    }
                }
            }
        }
        Ok(())
    }

    /// Name every slot. Slots that no named slot mentions are matched by kind and stored type
    /// digest with the imports of a fresh recording.
    fn names(&self, cert: &Certificate, fresh: &Certificate) -> R<HashMap<Id, u32>> {
        let mut names = HashMap::new();
        let mut work = vec![];
        for row in &cert.slots.rows {
            if !row.node.name_components.is_empty() {
                let name = joined(&row.node.name_components);
                let n = *self
                    .by_name
                    .get(&name)
                    .ok_or(format!("{name} not exported"))?;
                let id = row.id(cert.slots.providers).ok_or("invalid slot ID")?;
                names.insert(id, n);
                work.push(id);
            }
        }
        let fresh_slots = index(&fresh.slots);
        loop {
            self.align(cert, &mut names, work)?;
            let addresses = names
                .iter()
                .map(|(&id, &n)| Ok((id, self.declaration(n)?.address)))
                .collect::<R<_>>()?;
            let mut hasher = Hasher::new(cert, addresses);
            let used: HashSet<u32> = names.values().copied().collect();
            work = vec![];
            for row in &cert.slots.rows {
                let id = row.id(cert.slots.providers).ok_or("invalid slot ID")?;
                if names.contains_key(&id) {
                    continue;
                }
                let Ok(ty) = hasher.expr(row.node.ty) else {
                    continue;
                };
                let ty = Field::Digest(h::to_u32s(&ty));
                let candidates: Vec<u32> = fresh
                    .imports
                    .iter()
                    .filter(|i| {
                        fresh.slots.rows[fresh_slots[&i.slot]].node.kind == row.node.kind
                            && i.info_fields.get("type") == Some(&ty)
                    })
                    .map(|i| self.by_address[&i.address])
                    .filter(|n| !used.contains(n))
                    .collect();
                if let [n] = candidates[..] {
                    names.insert(id, n);
                    work.push(id);
                }
            }
            if work.is_empty() {
                break;
            }
        }
        for row in &cert.slots.rows {
            let id = row.id(cert.slots.providers).ok_or("invalid slot ID")?;
            if !names.contains_key(&id) {
                return Err(format!("slot {id} cannot be matched with the export").into());
            }
        }
        Ok(names)
    }

    /// Current import entries for `wanted`, from `fresh` or recordings of their smallest users.
    fn imports(&self, fresh: &Certificate, wanted: &[u32]) -> R<HashMap<u32, Import>> {
        let mut pool = HashMap::new();
        let absorb = |cert: &Certificate, pool: &mut HashMap<u32, Import>| {
            for import in &cert.imports {
                pool.entry(self.by_address[&import.address])
                    .or_insert_with(|| import.clone());
            }
        };
        absorb(fresh, &mut pool);
        let users = |n: u32| {
            let target = self.decl[&n] as u32;
            let mut users: Vec<_> = self
                .source
                .decls
                .iter()
                .filter(|d| d.block.is_none() && d.deps.contains(&target))
                .collect();
            users.sort_by_key(|d| (d.size, d.name));
            users
        };
        // Try the smallest user of every missing import in one recording first.
        let mut first: Vec<String> = wanted
            .iter()
            .filter(|n| !pool.contains_key(n))
            .filter_map(|&n| users(n).first().map(|d| self.source.name_string(d.name)))
            .collect();
        first.sort();
        first.dedup();
        if !first.is_empty() {
            if let Ok(cert) = self.record(&first) {
                absorb(&cert, &mut pool);
            }
        }
        for &n in wanted {
            if pool.contains_key(&n) {
                continue;
            }
            for user in users(n) {
                let name = self.source.name_string(user.name);
                if let Ok(cert) = self.record(std::slice::from_ref(&name)) {
                    absorb(&cert, &mut pool);
                    if pool.contains_key(&n) {
                        break;
                    }
                }
            }
            if !pool.contains_key(&n) {
                let name = self.source.name_string(n);
                return Err(format!("no recording imports {name}").into());
            }
        }
        Ok(pool)
    }

    fn migrate(&mut self, saved: &Certificate) -> R<Certificate> {
        if saved.boundary.is_some() {
            return Err("mixed boundaries are not supported".into());
        }
        for row in &saved.rules {
            for (key, value) in &row.fields {
                let handled = matches!(
                    (row.rule.as_str(), key.as_str()),
                    ("digest", "D") | ("ctor-parent", "root")
                );
                if !handled && !matches!(value, Field::Integer(_)) {
                    return Err(format!("{} carries the digest field {key}", row.rule).into());
                }
            }
        }
        let fresh = self.record(&exported_names(saved)?)?;
        let names = self.names(saved, &fresh)?;
        let wanted: Vec<_> = saved.imports.iter().map(|i| names[&i.slot]).collect();
        let pool = self.imports(&fresh, &wanted)?;
        let mut cert = saved.clone();
        for import in &mut cert.imports {
            let current = &pool[&names[&import.slot]];
            if current.info_fields.len() != import.info_fields.len()
                || current.recursor_rules.len() != import.recursor_rules.len()
                || import.info_fields.iter().any(|(key, value)| {
                    matches!(value, Field::Integer(_))
                        && current.info_fields.get(key) != Some(value)
                })
            {
                return Err(format!("import of slot {} changed its fields", import.slot).into());
            }
            import.address = current.address;
            import.info = current.info;
            import.axioms = current.axioms;
            import.info_fields = current.info_fields.clone();
            import.recursor_rules = current.recursor_rules.clone();
        }
        let mut addresses = HashMap::new();
        for row in &mut cert.slots.rows {
            let id = row.id(saved.slots.providers).ok_or("invalid slot ID")?;
            row.node.name = h::to_u32s(&self.source.name_digest(names[&id]));
            addresses.insert(id, self.declaration(names[&id])?.address);
        }
        // Both recordings of the same declarations open the same sets in the same order.
        let sets = &fresh.stores.axiom_sets;
        if sets.len() != cert.stores.axiom_sets.len()
            || sets.iter().zip(&cert.stores.axiom_sets).any(|(a, b)| {
                a.id != b.id
                    || a.addresses.as_ref().map(Vec::len) != b.addresses.as_ref().map(Vec::len)
            })
        {
            return Err("axiom sets differ from a fresh recording".into());
        }
        cert.stores.axiom_sets = sets.clone();
        let mut hasher = Hasher::new(&cert, addresses);
        let mut digests = Vec::new();
        for (i, row) in cert.rules.iter().enumerate() {
            let digest = match row.rule.as_str() {
                "digest" => hasher.expr(integer(&row.fields, "e")?)?,
                "ctor-parent" => {
                    let parent = self.declaration(names[&integer(&row.fields, "c")?])?;
                    let block =
                        &self.source.blocks[parent.block.ok_or("parent without block")? as usize];
                    h::inductive::bind_block(block.address, block.interfaces)
                }
                _ => continue,
            };
            digests.push((i, digest));
        }
        for (i, digest) in digests {
            let row = &mut cert.rules[i];
            let key = if row.rule == "digest" { "D" } else { "root" };
            row.fields
                .insert(key.into(), Field::Digest(h::to_u32s(&digest)));
        }
        let checked = vlean_refcheck::check(&cert)?;
        if checked.exports != vlean_refcheck::check(&fresh)?.exports {
            return Err("export cores differ from a fresh recording".into());
        }
        Ok(cert)
    }
}

/// Closed digests of stored expressions, with slot addresses from the export.
struct Hasher<'a> {
    cert: &'a Certificate,
    expressions: HashMap<Id, usize>,
    levels: HashMap<Id, usize>,
    level_arrays: HashMap<Id, usize>,
    addresses: HashMap<Id, h::Digest>,
    memo: HashMap<Id, h::Digest>,
}

impl<'a> Hasher<'a> {
    fn new(cert: &'a Certificate, addresses: HashMap<Id, h::Digest>) -> Self {
        Self {
            cert,
            expressions: index(&cert.stores.expressions),
            levels: index(&cert.stores.levels),
            level_arrays: index(&cert.stores.level_arrays),
            addresses,
            memo: HashMap::new(),
        }
    }

    fn level(&self, id: Id) -> R<h::Digest> {
        Ok(
            match &self.cert.stores.levels.rows[self.levels[&id]].node.node {
                LevelNode::Zero => h::level_zero(),
                LevelNode::Succ { level } => h::level_succ(&self.level(*level)?),
                LevelNode::Max { left, right } => {
                    h::level_max(&self.level(*left)?, &self.level(*right)?)
                }
                LevelNode::Imax { left, right } => {
                    h::level_imax(&self.level(*left)?, &self.level(*right)?)
                }
                LevelNode::Param { index } => h::level_param(*index)?,
            },
        )
    }

    fn level_list(&self, mut id: Id) -> R<h::Digest> {
        let mut entries = vec![];
        while let ArrayNode::Snoc { prefix, entry } = &self.cert.stores.level_arrays.rows
            [self.level_arrays[&id]]
            .node
            .node
        {
            entries.push(self.level(*entry)?);
            id = *prefix;
        }
        entries.reverse();
        Ok(h::level_list(&entries)?)
    }

    fn address(&self, slot: Id) -> R<h::Digest> {
        Ok(*self.addresses.get(&slot).ok_or("unknown slot")?)
    }

    fn expr(&mut self, id: Id) -> R<h::Digest> {
        if let Some(digest) = self.memo.get(&id) {
            return Ok(*digest);
        }
        let digest = match &self.cert.stores.expressions.rows[self.expressions[&id]]
            .node
            .node
        {
            ExprNode::Bvar { index } => h::expr_bvar(*index)?,
            ExprNode::Fvar { level, ty } => h::expr_fvar(*level, &self.expr(*ty)?)?,
            ExprNode::Sort { level } => h::expr_sort(&self.level(*level)?),
            ExprNode::Const { slot, levels } => {
                h::expr_const(&self.address(*slot)?, &self.level_list(*levels)?)
            }
            ExprNode::App { function, argument } => {
                h::expr_app(&self.expr(*function)?, &self.expr(*argument)?)
            }
            ExprNode::Lam { domain, body } => h::expr_lam(&self.expr(*domain)?, &self.expr(*body)?),
            ExprNode::Pi { domain, body } => h::expr_pi(&self.expr(*domain)?, &self.expr(*body)?),
            ExprNode::Let { ty, value, body } => {
                h::expr_let(&self.expr(*ty)?, &self.expr(*value)?, &self.expr(*body)?)
            }
            ExprNode::Proj {
                structure,
                index,
                target,
            } => h::expr_proj(&self.address(*structure)?, *index, &self.expr(*target)?)?,
            ExprNode::Nat { digits } => h::expr_nat_digits(digits)?,
            ExprNode::Str { value } => h::expr_str(value)?,
        };
        self.memo.insert(id, digest);
        Ok(digest)
    }
}

fn main() -> R<()> {
    let mut args = std::env::args_os().skip(1);
    let export = args
        .next()
        .ok_or("expected --names or a Lean export path")?;
    let fixtures = args.map(PathBuf::from).collect::<Vec<_>>();
    if fixtures.is_empty() {
        return Err("expected at least one binary certificate fixture".into());
    }
    let mut saved = Vec::new();
    for path in fixtures {
        let cert = Certificate::read(
            BufReader::new(fs::File::open(&path)?),
            Format::Bincode,
            1 << 26,
        )?;
        saved.push((path, cert));
    }
    if export == "--names" {
        for (_, cert) in &saved {
            for name in exported_names(cert)? {
                println!("{name}");
            }
        }
        return Ok(());
    }

    let mut export = Export::new(fs::read(export)?)?;
    let mut output = Vec::new();
    for (path, cert) in &saved {
        let migrated = export
            .migrate(cert)
            .map_err(|e| format!("{}: {e}", path.display()))?;
        let mut bytes = Vec::new();
        migrated.write(&mut bytes, Format::Bincode)?;
        output.push((path, bytes));
    }
    for (path, bytes) in output {
        if fs::read(path)? != bytes {
            fs::write(path, bytes)?;
            eprintln!("re-hashed {}", path.display());
        }
    }
    Ok(())
}
