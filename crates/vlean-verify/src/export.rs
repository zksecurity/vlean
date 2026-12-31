//! Consumer-side interpretation of kernel exports. Statement addresses are independent
//! of proof terms. Only the axiom-bound calculation follows proof dependencies.
mod hash;
mod numeral;
mod terms;
use crate::wire::{interface, Declaration, Hex, Preimage};
use eyre::{bail, ensure, eyre, OptionExt, Result, WrapErr};
use hash::Missing;
pub use hash::{DeclarationHash, ExportName};
use rustc_hash::{FxHashMap, FxHashSet};
use std::{
    collections::{HashMap, HashSet},
    io::BufRead,
};
use terms::{Memos, Own, Terms};
use vlean_export::{
    CtorVal, DeclRecord, ExprRecord, IndVal, InductiveDecl, LevelRecord, NameNode, RecVal, Record,
};
use vlean_hash::inductive::{bind_block, interface_root, Member};
use vlean_hash::{self as h, Digest};

#[derive(Clone, Copy)]
enum Decl {
    Simple(usize),
    Member(usize, Member),
}
impl Decl {
    fn index(self) -> usize {
        match self {
            Decl::Simple(i) | Decl::Member(i, _) => i,
        }
    }
}

struct DeclRow {
    record: DeclRecord,
    line: usize,
    /// A theorem without its proof. The record then repeats the type as the value.
    proof_omitted: bool,
}

/// The validated rows of an export. Every reference points to an earlier row.
#[derive(Default)]
pub struct Export {
    names: FxHashMap<u32, Digest>,
    levels: FxHashMap<u32, LevelRecord>,
    expressions: FxHashMap<u32, ExprRecord>,
    declarations: Vec<DeclRow>,
    by_name: HashMap<Digest, Decl>,
    display_names: HashMap<String, Vec<Digest>>,
}

/// Decode a row and tell whether it is a theorem without its proof.
fn parse_row(line: &str) -> Result<(Record, bool)> {
    let error = match vlean_export::parse_line(line) {
        Ok(record) => return Ok((record, false)),
        Err(error) => error,
    };
    // A statement-only export can omit the existential theorem witness. Intake
    // checks the record with its type in that position; the resolver keeps the
    // witness absent, so the theorem's axioms stay unknown.
    match vlean_export::parse_record(line) {
        Ok(("thm", mut row)) if row["thm"].get("value").is_none() => {
            row["thm"]["value"] = row["thm"]["type"].clone();
            Ok((Record::from_row(&row)?, true))
        }
        _ => Err(error),
    }
}

impl Export {
    pub fn read(reader: impl BufRead) -> Result<Self> {
        let mut s = Self::default();
        s.names.insert(0, h::name_anon());
        let mut display = FxHashMap::from_iter([(0, String::new())]);
        let mut validation = vlean_export::Validation::default();
        for (line_num, line) in reader.lines().enumerate() {
            let line = line?;
            if line.trim().is_empty() {
                continue;
            }
            (|| -> Result<()> {
                let (record, proof_omitted) = parse_row(&line)?;
                if let Record::Meta(meta) = &record {
                    ensure!(
                        meta["format"]["version"] == "3.1.0",
                        "expected export format 3.1.0, found {}",
                        meta["format"]["version"]
                    );
                }
                let recursor_indices = validation.observe(&record).map_err(|e| eyre!(e))?;
                match record {
                    Record::Meta(_) => {}
                    Record::Name(id, node) => {
                        let (prefix, digest, component) = match node {
                            NameNode::Str(prefix, part) => {
                                (prefix, h::name_str(&s.name(prefix)?, &part)?, part)
                            }
                            NameNode::Num(prefix, part) => {
                                (prefix, h::name_num(&s.name(prefix)?, &part)?, part)
                            }
                            NameNode::Anon => bail!("bad name"),
                        };
                        let prefix = &display[&prefix];
                        let spelling = if prefix.is_empty() {
                            component
                        } else {
                            format!("{prefix}.{component}")
                        };
                        display.insert(id, spelling);
                        s.names.insert(id, digest);
                    }
                    Record::Level(id, level) => {
                        s.levels.insert(id, level);
                    }
                    Record::Expr(id, expr) => {
                        s.expressions.insert(id, expr);
                    }
                    Record::Decl(record) => {
                        s.declare(&record, recursor_indices)?;
                        s.declarations.push(DeclRow {
                            record: *record,
                            line: line_num + 1,
                            proof_omitted,
                        });
                    }
                }
                Ok(())
            })()
            .map_err(|e| {
                if let Some(json) = e.downcast_ref::<serde_json::Error>() {
                    // Nested export objects are decoded from their own text, so a cause
                    // can carry an inner position; the column is the one in this line.
                    let detail = json.to_string();
                    let cause = detail
                        .split_once(" at line ")
                        .map_or(detail.as_str(), |(s, _)| s);
                    if json.line() == 0 {
                        eyre!("line {}: {cause}", line_num + 1)
                    } else {
                        eyre!("line {}: {cause} (column {})", line_num + 1, json.column())
                    }
                } else {
                    eyre!("line {}: {e:#}", line_num + 1)
                }
            })?;
        }
        validation.finish().map_err(|e| eyre!(e))?;
        for (id, spelling) in display {
            let digest = s.name(id)?;
            if s.by_name.contains_key(&digest) {
                s.display_names.entry(spelling).or_default().push(digest);
            }
        }
        Ok(s)
    }
    fn declaration_name(&self, name: &Digest) -> &str {
        self.display_names
            .iter()
            .find_map(|(label, names)| names.contains(name).then_some(label.as_str()))
            .unwrap_or("<anonymous>")
    }
    /// Bind the names of the next declaration.
    fn declare(&mut self, record: &DeclRecord, recursors: Vec<usize>) -> Result<()> {
        let index = self.declarations.len();
        let name = match record {
            DeclRecord::Axiom(d) => d.name,
            DeclRecord::Def(d) => d.name,
            DeclRecord::Thm(d) => d.name,
            DeclRecord::Opaque(d) => d.name,
            DeclRecord::Quot(d) => d.name,
            DeclRecord::Inductive(block) => {
                let mut bind = |name, role, i, j| {
                    let (i, j) = (i as u64, j as u64);
                    self.bind(name, Decl::Member(index, Member { role, i, j }))
                };
                for (i, t) in block.types.iter().enumerate() {
                    bind(t.name, h::role::INDUCTIVE, i, 0)?;
                    for (j, &c) in t.ctors.iter().enumerate() {
                        bind(c, h::role::CONSTRUCTOR, i, j)?;
                    }
                }
                for (r, i) in block.recs.iter().zip(recursors) {
                    bind(r.name, h::role::RECURSOR, i, 0)?;
                }
                return Ok(());
            }
        };
        self.bind(name, Decl::Simple(index))
    }
    fn bind(&mut self, name: u32, decl: Decl) -> Result<()> {
        ensure!(
            self.by_name.insert(self.name(name)?, decl).is_none(),
            "duplicate declaration name"
        );
        Ok(())
    }
    fn name(&self, n: u32) -> Result<Digest> {
        self.names
            .get(&n)
            .copied()
            .ok_or_else(|| eyre!("unknown name index {n}"))
    }
    /// The declaration that binds `name`, unless it is a member of an inductive block.
    fn simple(&self, name: Digest) -> Option<&DeclRecord> {
        match *self.by_name.get(&name)? {
            Decl::Simple(i) => Some(&self.declarations[i].record),
            Decl::Member(..) => None,
        }
    }
    pub(super) fn is_axiom(&self, n: Digest) -> bool {
        matches!(self.simple(n), Some(DeclRecord::Axiom(_)))
    }
    pub(super) fn axiom(&self, name: Digest) -> Result<Digest> {
        Resolver::new(self).axiom(name)
    }
    pub(super) fn theorem(&self, name: Digest) -> Result<h::AddrInfo> {
        Resolver::new(self).theorem(name)
    }

    /// The constants that the address of a declaration binds, except its own block's members
    /// where the address names them by position. Unsafe declarations have no address.
    fn address_dependencies(&self, i: usize) -> Result<Vec<Digest>> {
        match &self.declarations[i].record {
            DeclRecord::Thm(d) => self.constants([d.ty], &d.level_params),
            DeclRecord::Axiom(d) => {
                ensure!(!d.is_unsafe, "unsafe axiom");
                self.constants([d.ty], &d.level_params)
            }
            DeclRecord::Def(d) => {
                ensure!(d.safety == "safe", "unsafe or partial definition");
                self.constants([d.ty, d.value], &d.level_params)
            }
            DeclRecord::Opaque(d) => {
                ensure!(!d.is_unsafe, "unsafe opaque");
                self.constants([d.ty, d.value], &d.level_params)
            }
            DeclRecord::Quot(d) => {
                let mut found = self.constants([d.ty], &d.level_params)?;
                found.push(quotient_eq()?);
                Ok(found)
            }
            DeclRecord::Inductive(block) => {
                ensure!(block.types.iter().all(|t| !t.is_unsafe), "unsafe inductive");
                let mut found = self.block_constants(block)?;
                let mut members = HashSet::new();
                for member in members_of(block) {
                    members.insert(self.name(member.name())?);
                }
                for r in &block.recs {
                    let roots = r.rules.iter().map(|rule| rule.rhs).chain([r.ty]);
                    let mut outside = self.constants(roots, &r.level_params)?;
                    for rule in &r.rules {
                        outside.push(self.name(rule.ctor)?);
                    }
                    found.extend(outside.into_iter().filter(|n| !members.contains(n)));
                }
                Ok(found)
            }
        }
    }

    /// The constants in the types and constructors of a block, except the types themselves.
    fn block_constants(&self, block: &InductiveDecl) -> Result<Vec<Digest>> {
        let roots = block.types.iter().map(|t| t.ty);
        let roots = roots.chain(block.ctors.iter().map(|c| c.ty));
        let mut found = self.constants(roots, &block.types[0].level_params)?;
        for t in &block.types {
            let own = self.name(t.name)?;
            found.retain(|n| *n != own);
        }
        Ok(found)
    }
}

/// The equality type that the quotient primitives refer to.
fn quotient_eq() -> Result<Digest> {
    Ok(h::name_str(&h::name_anon(), "Eq")?)
}

/// A member of an inductive block.
#[derive(Clone, Copy)]
enum MemberRecord<'a> {
    Type(&'a IndVal),
    Ctor(&'a CtorVal),
    Rec(&'a RecVal),
}
impl MemberRecord<'_> {
    fn name(self) -> u32 {
        match self {
            Self::Type(t) => t.name,
            Self::Ctor(c) => c.name,
            Self::Rec(r) => r.name,
        }
    }
}
fn members_of(block: &InductiveDecl) -> impl Iterator<Item = MemberRecord<'_>> {
    let types = block.types.iter().map(MemberRecord::Type);
    let ctors = block.ctors.iter().map(MemberRecord::Ctor);
    let recs = block.recs.iter().map(MemberRecord::Rec);
    types.chain(ctors).chain(recs)
}

/// Computes addresses. A declaration is hashed after everything its address binds, so hashing
/// only looks addresses up.
pub(super) struct Resolver<'a> {
    export: &'a Export,
    addresses: HashMap<Digest, Digest>,
    blocks: HashMap<usize, Digest>,
    memos: Memos,
    axiom_sets: HashMap<usize, Option<Vec<Digest>>>,
}
impl<'a> Resolver<'a> {
    pub(super) fn new(export: &'a Export) -> Self {
        Self {
            export,
            addresses: HashMap::new(),
            blocks: HashMap::new(),
            memos: Memos::default(),
            axiom_sets: HashMap::new(),
        }
    }
    pub(super) fn axiom(&mut self, name: Digest) -> Result<Digest> {
        match self.export.simple(name) {
            Some(DeclRecord::Axiom(_)) => self.address(name),
            Some(_) => bail!("allowlist declaration is not an axiom"),
            None => bail!("unknown accepted axiom"),
        }
    }
    pub(super) fn theorem(&mut self, name: Digest) -> Result<h::AddrInfo> {
        ensure!(self.export.by_name.contains_key(&name), "unknown theorem");
        ensure!(
            matches!(self.export.simple(name), Some(DeclRecord::Thm(_))),
            "expected theorem"
        );
        self.interpreted(name)
    }
    fn address(&mut self, name: Digest) -> Result<Digest> {
        if let Some(&addr) = self.addresses.get(&name) {
            return Ok(addr);
        }
        let export = self.export;
        let mut stack = vec![(name, false)];
        let mut active = HashSet::new();
        while let Some((n, dependencies_done)) = stack.pop() {
            if self.addresses.contains_key(&n) {
                continue;
            }
            let i = export
                .by_name
                .get(&n)
                .ok_or(Missing("missing declaration in statement closure"))?
                .index();
            if dependencies_done {
                self.define(i).wrap_err_with(|| export.line(i))?;
                active.remove(&i);
                continue;
            }
            ensure!(
                active.insert(i),
                "cyclic declaration address at {:?}",
                export.declaration_name(&n)
            );
            let dependencies = export
                .address_dependencies(i)
                .wrap_err_with(|| export.line(i))?;
            stack.push((n, true));
            stack.extend(dependencies.into_iter().rev().map(|d| (d, false)));
        }
        Ok(self.addresses[&name])
    }
    /// Record the addresses of a declaration whose dependencies have theirs.
    fn define(&mut self, i: usize) -> Result<()> {
        let export = self.export;
        let DeclRecord::Inductive(block) = &export.declarations[i].record else {
            let (name, preimages) = self.simple_preimages(i)?;
            self.addresses.insert(name, as_info(&preimages)?.address);
            return Ok(());
        };
        let digest = self.block(block)?;
        self.blocks.insert(i, digest);
        for (member, name, _) in export.positions(block)? {
            let address = h::member_address(&digest, member.role, member.i, member.j)?;
            self.addresses.insert(name, address);
        }
        Ok(())
    }
    /// The name of a declaration outside inductive blocks, with the preimages of its hashes.
    fn simple_preimages(&mut self, i: usize) -> Result<(Digest, Declaration)> {
        let export = self.export;
        let (name, params, ty, value) = match &export.declarations[i].record {
            DeclRecord::Axiom(d) => (d.name, &d.level_params, d.ty, None),
            DeclRecord::Thm(d) => (d.name, &d.level_params, d.ty, None),
            DeclRecord::Def(d) => (d.name, &d.level_params, d.ty, Some(d.value)),
            DeclRecord::Opaque(d) => (d.name, &d.level_params, d.ty, Some(d.value)),
            DeclRecord::Quot(d) => (d.name, &d.level_params, d.ty, None),
            DeclRecord::Inductive(_) => bail!("expected a declaration outside inductive blocks"),
        };
        let name = export.name(name)?;
        let u = params.len() as u64;
        let mut terms = Terms::new(export, &self.addresses, Own::None, params, &mut self.memos);
        let ty = terms.expr(ty)?;
        let value = value.map(|value| terms.expr(value)).transpose()?;
        let pair = |a, i| {
            let mut ap = vec![name, ty];
            ap.extend(value);
            let mut ip = if a == 51 { vec![name, ty] } else { vec![ty] };
            if a == 49 {
                ip.extend(value)
            }
            [Preimage::new(a, &[u], &ap), Preimage::new(i, &[u], &ip)]
        };
        let preimages = match &export.declarations[i].record {
            DeclRecord::Thm(_) => pair(50, 66),
            DeclRecord::Axiom(_) => pair(48, 64),
            DeclRecord::Def(_) => pair(49, 65),
            DeclRecord::Opaque(_) => pair(51, 67),
            DeclRecord::Quot(d) => {
                let pkg = h::quotient::package();
                ensure!(terms.reference(quotient_eq()?)? == pkg.eq, "quotient Eq");
                let k = match d.kind.as_str() {
                    "type" => 0,
                    "ctor" => 1,
                    "lift" => 2,
                    "ind" => 3,
                    _ => bail!("quotient kind"),
                };
                let m = &pkg.members[k];
                ensure!(
                    name == m.name && u == m.universes && ty == m.ty,
                    "quotient signature"
                );
                [
                    Preimage::new(56, &[k as u64], &[h::quot_package(&pkg.eq)]),
                    Preimage::new(72, &[u], &[ty]),
                ]
            }
            DeclRecord::Inductive(_) => unreachable!(),
        };
        Ok((name, preimages))
    }
    fn block(&mut self, block: &InductiveDecl) -> Result<Digest> {
        let export = self.export;
        let mut types = HashMap::new();
        for (k, t) in block.types.iter().enumerate() {
            types.insert(export.name(t.name)?, k as u64);
        }
        let ctors: HashMap<_, _> = block.ctors.iter().map(|c| (c.name, c)).collect();
        let first = &block.types[0];
        let mut terms = Terms::new(
            export,
            &self.addresses,
            Own::Types(&types),
            &first.level_params,
            &mut self.memos,
        );
        let mut specs = Vec::new();
        for t in &block.types {
            let mut spec = h::IndSpec {
                name: export.name(t.name)?,
                ty: terms.expr(t.ty)?,
                ctors: Vec::new(),
            };
            for c in &t.ctors {
                let ctor = ctors.get(c).ok_or_eyre("missing constructor")?;
                spec.ctors.push((export.name(*c)?, terms.expr(ctor.ty)?));
            }
            specs.push(spec);
        }
        let u = first.level_params.len() as u64;
        let structure = h::block_address(u, first.num_params, &specs)?;

        let mut members = export.positions(block)?;
        members.sort_unstable_by_key(|&(member, ..)| member);
        let references = members
            .iter()
            .map(|&(member, name, _)| Ok((name, member.reference()?)))
            .collect::<Result<HashMap<_, _>>>()?;
        let mut interfaces = Vec::with_capacity(members.len());
        for (member, _, record) in members {
            let own = Own::Members(&references);
            let info = self.member_info(own, block, record)?;
            interfaces.push(member.interface(info.hash()?.digest())?);
        }
        Ok(bind_block(structure, interface_root(&interfaces)?))
    }
}

impl Export {
    fn line(&self, i: usize) -> String {
        format!("declaration on export line {}", self.declarations[i].line)
    }
    /// The members of a block with their positions and names.
    fn positions<'a>(
        &self,
        block: &'a InductiveDecl,
    ) -> Result<Vec<(Member, Digest, MemberRecord<'a>)>> {
        members_of(block)
            .map(|record| {
                let name = self.name(record.name())?;
                let Decl::Member(_, member) = self.by_name[&name] else {
                    bail!("expected block member");
                };
                Ok((member, name, record))
            })
            .collect()
    }
}

impl Resolver<'_> {
    pub(super) fn check_member_interface(
        &mut self,
        address: Hex,
        info: Hex,
        coordinates: &[u64],
    ) -> Result<()> {
        for (&name, &decl) in &self.export.by_name {
            let Decl::Member(_, member) = decl else {
                continue;
            };
            if coordinates == member.fields()
                && self
                    .address(name)
                    .is_ok_and(|candidate| Hex::from(candidate) == address)
            {
                let expected = self.interpreted(name)?;
                ensure!(
                    Hex::from(expected.info) == info,
                    "requested inductive member interface mismatch: {address}"
                );
                return Ok(());
            }
        }
        bail!("requested inductive member interface mismatch: {address}")
    }

    pub(super) fn check_interface(
        &mut self,
        spelling: &str,
        address: Digest,
        info: Digest,
    ) -> Result<()> {
        self.match_preimages(spelling, address.into(), info.into())
            .map(|_| ())
    }
    pub(super) fn check_initial_interface(
        &mut self,
        spelling: &str,
        name: Digest,
        address: Hex,
        info: Hex,
        coordinates: Option<&[u64]>,
    ) -> Result<bool> {
        ensure!(
            self.export
                .display_names
                .get(spelling)
                .is_none_or(|names| names.contains(&name)),
            "initial declaration interface mismatch for {spelling:?}"
        );
        if self.export.by_name.contains_key(&name) {
            let declaration = self.preimages(name).wrap_err_with(|| {
                format!("cannot derive initial declaration interface for {spelling:?}")
            })?;
            ensure!(
                interface(&declaration)? == (address, info),
                "initial declaration interface mismatch for {spelling:?}"
            );
            return Ok(true);
        }
        if let Some(coordinates) = coordinates {
            // The member address commits to the relative interface. Check it
            // independently when the ordinary info claims an unknown name.
            for (&candidate, &decl) in &self.export.by_name {
                let Decl::Member(_, member) = decl else {
                    continue;
                };
                ensure!(
                    coordinates != member.fields()
                        || !self.address(candidate).is_ok_and(|d| d == address.digest()),
                    "initial declaration interface mismatch for {spelling:?}"
                );
            }
        }
        Ok(false)
    }

    fn match_preimages(&mut self, spelling: &str, address: Hex, info: Hex) -> Result<Declaration> {
        let names = self
            .export
            .display_names
            .get(spelling)
            .ok_or_else(|| eyre!("missing publication declaration {spelling:?}"))?;
        for &name in names {
            let result = self.preimages(name);
            if let Ok(decl) = result {
                if interface(&decl)? == (address, info) {
                    return Ok(decl);
                }
            }
        }
        bail!("publication declaration interface mismatch for {spelling:?}")
    }
}
impl Export {
    pub(super) fn interpreted(&self, name: Digest) -> Result<h::AddrInfo> {
        Resolver::new(self).interpreted(name)
    }
}
impl Resolver<'_> {
    fn interpreted(&mut self, name: Digest) -> Result<h::AddrInfo> {
        as_info(&self.preimages(name)?)
    }
    fn preimages(&mut self, name: Digest) -> Result<Declaration> {
        let export = self.export;
        let decl = *export
            .by_name
            .get(&name)
            .ok_or_eyre("unknown declaration name")?;
        let _ = self.address(name)?;
        let i = decl.index();
        self.decl_preimages(name, decl)
            .wrap_err_with(|| export.line(i))
    }
    /// The preimages of a declaration whose address is known.
    fn decl_preimages(&mut self, name: Digest, decl: Decl) -> Result<Declaration> {
        let export = self.export;
        let i = decl.index();
        let (Decl::Member(_, member), DeclRecord::Inductive(block)) =
            (decl, &export.declarations[i].record)
        else {
            return Ok(self.simple_preimages(i)?.1);
        };
        let address = Preimage::new(54, &member.fields(), &[self.blocks[&i]]);
        let record = members_of(block)
            .find(|m| export.name(m.name()).is_ok_and(|n| n == name))
            .ok_or_eyre("missing assumed block member")?;
        Ok([address, self.member_info(Own::None, block, record)?])
    }
    fn member_info(
        &mut self,
        own: Own<'_>,
        block: &InductiveDecl,
        record: MemberRecord<'_>,
    ) -> Result<Preimage> {
        let export = self.export;
        let params = match record {
            MemberRecord::Rec(r) => &r.level_params,
            _ => &block.types[0].level_params,
        };
        let u = params.len() as u64;
        let name = export.name(record.name())?;
        let mut terms = Terms::new(export, &self.addresses, own, params, &mut self.memos);
        Ok(match record {
            MemberRecord::Type(t) => Preimage::new(
                68,
                &[
                    u,
                    t.num_params,
                    t.num_indices,
                    t.ctors.len() as u64,
                    t.is_rec as u64,
                ],
                &[name, terms.expr(t.ty)?],
            ),
            MemberRecord::Ctor(c) => Preimage::new(
                69,
                &[u, c.num_params, c.num_fields],
                &[name, terms.expr(c.ty)?],
            ),
            MemberRecord::Rec(r) => {
                let mut payload = vec![name, terms.expr(r.ty)?];
                for rule in &r.rules {
                    payload.push(h::rec_rule(&h::RecRule {
                        ctor: terms.reference(export.name(rule.ctor)?)?,
                        nfields: rule.nfields,
                        rhs: terms.expr(rule.rhs)?,
                    })?);
                }
                Preimage::new(
                    70,
                    &[
                        u,
                        r.num_params,
                        r.num_indices,
                        r.num_motives,
                        r.num_minors,
                        r.k as u64,
                        r.rules.len() as u64,
                    ],
                    &payload,
                )
            }
        })
    }
}

fn as_info(decl: &Declaration) -> Result<h::AddrInfo> {
    let (a, i) = interface(decl)?;
    Ok(h::AddrInfo {
        address: a.digest(),
        info: i.digest(),
    })
}

/// Resolves display hints against both digests, sharing dependency hashes across a publication.
pub struct DeclarationIndex<'a>(Resolver<'a>);
impl<'a> DeclarationIndex<'a> {
    pub fn new(export: &'a Export) -> Self {
        Self(Resolver::new(export))
    }
    pub fn opening(&mut self, spelling: &str, address: Hex, info: Hex) -> Result<Declaration> {
        self.0.match_preimages(spelling, address, info)
    }
}

#[cfg(test)]
mod comparison {
    use super::*;
    use std::{fs::File, io::BufReader, path::Path};

    #[test]
    fn consumer_matches_plain_mutual_and_nested_interfaces() -> Result<()> {
        let inductives = include_bytes!("../../../tests/lean/InductiveAdmission.ndjson");
        let nested = include_bytes!("../../../tests/lean/NestedAdmission.ndjson");
        for (fixture, names) in [
            (
                inductives.as_slice(),
                &[
                    "Nat",
                    "Nat.succ",
                    "Nat.rec",
                    "LeftTree.rec",
                    "RightTree.branch",
                    "RightTree.rec",
                ][..],
            ),
            (
                nested.as_slice(),
                &[
                    "Rose",
                    "Rose.node",
                    "Rose.rec",
                    "Rose.rec_1",
                    "Layers.rec_2",
                    "LeftNested.rec",
                    "RightNested.rec",
                    "LeftNested.rec_2",
                ][..],
            ),
        ] {
            let mut importer = vlean_import::Import::new();
            importer.read(fixture)?;
            let export = Export::read(fixture)?;
            let mut index = DeclarationIndex::new(&export);
            for name in names {
                let expected = importer
                    .decls
                    .iter()
                    .find(|d| importer.name_string(d.name) == *name)
                    .unwrap();
                let got = index.hash(&name.parse()?)?;
                assert_eq!(got.address.digest(), expected.address, "{name}");
                assert_eq!(got.info.digest(), expected.info, "{name}");
            }
        }
        Ok(())
    }

    #[test]
    #[ignore = "requires the pinned Init export"]
    fn pinned_init_address_and_info() -> Result<()> {
        let path = std::env::var_os("VLEAN_INIT_EXPORT")
            .map(std::path::PathBuf::from)
            .unwrap_or_else(|| {
                Path::new(env!("CARGO_MANIFEST_DIR")).join("../../target/c3-native-init.ndjson")
            });
        if !path.exists() {
            bail!(
                "missing pinned Init export {} (set VLEAN_INIT_EXPORT to the pinned export)",
                path.display()
            );
        }
        use sha2::{Digest as _, Sha256};
        let mut hash = Sha256::new();
        std::io::copy(&mut File::open(&path)?, &mut hash)?;
        assert_eq!(
            format!("{:x}", hash.finalize()),
            "93b61a432ed4241b1d2184de65354e0b98333bf4403a8d63922da18e10b430ba"
        );
        let mut importer = vlean_import::Import::new();
        importer.read(BufReader::new(File::open(&path)?))?;
        let expected = importer
            .decls
            .clone()
            .into_iter()
            .map(|d| {
                (
                    importer.name_digest(d.name),
                    importer.name_string(d.name),
                    h::AddrInfo {
                        address: d.address,
                        info: d.info,
                    },
                )
            })
            .collect::<Vec<_>>();
        drop(importer);
        let export = Export::read(BufReader::new(File::open(path)?))?;
        let mut resolver = Resolver::new(&export);
        assert_eq!(expected.len(), 59979);
        for (name, display, expected) in expected {
            let actual = resolver.interpreted(name)?;
            assert_eq!(actual, expected, "{display}");
        }
        Ok(())
    }
}
