//! Consumer-side interpretation of kernel exports. Statement addresses are independent
//! of proof terms. Only the axiom-bound calculation follows proof dependencies.
mod hash;
use crate::wire::{interface, Declaration, Hex, Preimage};
use eyre::{bail, ensure, eyre, OptionExt, Result, WrapErr};
use hash::Missing;
pub use hash::{DeclarationHash, ExportName};
use serde_json::Value;
use std::{
    collections::{HashMap, HashSet},
    io::BufRead,
};
use vlean_hash::inductive::{bind_block, interface_root, Member};
use vlean_hash::{self as h, Digest};

// Keep the large term DAG in export form. Parse only nodes reached by a statement.
type Table = HashMap<u64, Box<str>>;
fn num(v: &Value) -> Result<u64> {
    v.as_u64().ok_or_eyre("expected unsigned integer")
}
fn string(v: &Value) -> Result<&str> {
    v.as_str().ok_or_eyre("expected string")
}
fn array(v: &Value) -> Result<&[Value]> {
    Ok(v.as_array().ok_or_eyre("expected array")?)
}
fn numbers(v: &Value) -> Result<Vec<u64>> {
    array(v)?.iter().map(num).collect()
}
use vlean_export::variant;
#[derive(Clone, Copy)]
enum Decl {
    Simple(usize),
    Member(usize, u64, u64, u64),
}
#[derive(Default)]
pub struct Export {
    names: HashMap<u64, Digest>,
    levels: Table,
    expressions: Table,
    declarations: Vec<(String, Value)>,
    declaration_lines: Vec<usize>,
    by_name: HashMap<Digest, Decl>,
    display_names: HashMap<String, Vec<Digest>>,
}

impl Export {
    pub fn read(reader: impl BufRead) -> Result<Self> {
        let mut s = Self::default();
        s.names.insert(0, h::name_anon());
        let mut display = HashMap::from([(0, String::new())]);
        let mut validation = vlean_export::Validation::default();
        let mut header = false;
        for (line_num, line) in reader.lines().enumerate() {
            let line = line?;
            if line.trim().is_empty() {
                continue;
            }
            (|| -> Result<()> {
                let (key, row) = vlean_export::parse_record(&line)?;
                if key == "meta" {
                    ensure!(!header, "duplicate export header");
                    ensure!(
                        row["meta"]["format"]["version"] == "3.1.0",
                        "expected export format 3.1.0, found {}",
                        row["meta"]["format"]["version"]
                    );
                    header = true;
                }
                // A statement-only export can omit the existential theorem witness. Intake
                // checks the record with its type in that position; the resolver keeps the
                // witness absent, so the theorem's axioms stay unknown.
                let parsed: vlean_export::Line = if key == "thm" && row[key].get("value").is_none()
                {
                    let mut checked = row.clone();
                    checked[key]["value"] = row[key]["type"].clone();
                    serde::Deserialize::deserialize(&checked)?
                } else {
                    serde::Deserialize::deserialize(&row)?
                };
                let recursor_indices = validation.observe(&parsed).map_err(|e| eyre!(e))?;
                let v = &row[key];
                match key {
                    "meta" => {}
                    "in" => {
                        let (kind, part) = variant(&row, &["str", "num"])?;
                        let prefix = s.name(num(&part["pre"])?)?;
                        let digest = if kind == "str" {
                            h::name_str(&prefix, string(&part["str"])?)?
                        } else {
                            h::name_num(&prefix, &part["i"].to_string())?
                        };
                        let prefix = &display[&num(&part["pre"])?];
                        let component = if kind == "str" {
                            string(&part["str"])?.to_owned()
                        } else {
                            part["i"].to_string()
                        };
                        let spelling = if prefix.is_empty() {
                            component
                        } else {
                            format!("{prefix}.{component}")
                        };
                        display.insert(num(v)?, spelling);
                        ensure!(
                            s.names.insert(num(v)?, digest).is_none(),
                            "duplicate name index"
                        );
                    }
                    "il" | "ie" => {
                        let id = num(v)?;
                        ensure!(key == "ie" || id != 0, "level zero redefined");
                        let table = if key == "ie" {
                            &mut s.expressions
                        } else {
                            &mut s.levels
                        };
                        ensure!(
                            table.insert(id, line.into_boxed_str()).is_none(),
                            "duplicate term index"
                        );
                    }
                    _ => {
                        let index = s.declarations.len();
                        if key == "inductive" {
                            let types = array(&v["types"])?;
                            for (i, t) in types.iter().enumerate() {
                                let name = s.name(num(&t["name"])?)?;
                                s.bind(name, Decl::Member(index, h::role::INDUCTIVE, i as u64, 0))?;
                                for (j, c) in numbers(&t["ctors"])?.into_iter().enumerate() {
                                    s.bind(
                                        s.name(c)?,
                                        Decl::Member(
                                            index,
                                            h::role::CONSTRUCTOR,
                                            i as u64,
                                            j as u64,
                                        ),
                                    )?;
                                }
                            }
                            let recs = array(&v["recs"])?;
                            for (r, i) in recs.iter().zip(recursor_indices) {
                                s.bind(
                                    s.name(num(&r["name"])?)?,
                                    Decl::Member(index, h::role::RECURSOR, i as u64, 0),
                                )?;
                            }
                        } else {
                            s.bind(s.name(num(&v["name"])?)?, Decl::Simple(index))?;
                        }
                        s.declaration_lines.push(line_num + 1);
                        s.declarations.push((key.into(), v.clone()));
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
    fn bind(&mut self, n: Digest, d: Decl) -> Result<()> {
        ensure!(
            self.by_name.insert(n, d).is_none(),
            "duplicate declaration name"
        );
        Ok(())
    }
    fn name(&self, n: u64) -> Result<Digest> {
        self.names
            .get(&n)
            .copied()
            .ok_or_else(|| eyre!("unknown name index {n}"))
    }
    pub(super) fn is_axiom(&self, n: Digest) -> bool {
        matches!(self.by_name.get(&n), Some(Decl::Simple(i)) if self.declarations[*i].0 == "axiom")
    }
    pub(super) fn axiom(&self, name: Digest) -> Result<Digest> {
        let Some(Decl::Simple(i)) = self.by_name.get(&name) else {
            bail!("unknown accepted axiom")
        };
        ensure!(
            self.declarations[*i].0 == "axiom",
            "allowlist declaration is not an axiom"
        );
        Ok(Resolver::new(self).simple(*i)?.address)
    }
    pub(super) fn theorem(&self, name: Digest) -> Result<h::AddrInfo> {
        let Decl::Simple(i) = *self.by_name.get(&name).ok_or_eyre("unknown theorem")? else {
            bail!("expected theorem")
        };
        ensure!(self.declarations[i].0 == "thm", "expected theorem");
        Resolver::new(self).simple(i)
    }
}

pub(super) struct Resolver<'a> {
    export: &'a Export,
    addresses: HashMap<Digest, Digest>,
    blocks: HashMap<usize, Digest>,
    pending: Option<Vec<Digest>>,
    axiom_sets: HashMap<usize, Option<Vec<Digest>>>,
}
impl<'a> Resolver<'a> {
    pub(super) fn new(export: &'a Export) -> Self {
        Self {
            export,
            addresses: HashMap::new(),
            blocks: HashMap::new(),
            pending: None,
            axiom_sets: HashMap::new(),
        }
    }
    fn address(&mut self, name: Digest) -> Result<Digest> {
        if let Some(&addr) = self.addresses.get(&name) {
            return Ok(addr);
        }
        // While discovering dependencies the term digest is provisional. Recompute it
        // after the dependencies have their final addresses, before caching the result.
        if let Some(deps) = &mut self.pending {
            deps.push(name);
            return Ok(h::name_anon());
        }
        let mut stack = vec![(name, false)];
        let mut active = HashSet::new();
        while let Some((n, finish)) = stack.pop() {
            if self.addresses.contains_key(&n) {
                continue;
            }
            let decl = *self
                .export
                .by_name
                .get(&n)
                .ok_or(Missing("missing declaration in statement closure"))?;
            let i = match decl {
                Decl::Simple(i) | Decl::Member(i, ..) => i,
            };
            if !finish {
                ensure!(
                    active.insert(i),
                    "cyclic declaration address at {:?}",
                    self.export.declaration_name(&n)
                );
            }
            self.pending = Some(Vec::new());
            let value = match decl {
                Decl::Simple(i) => self.simple(i).map(|d| d.address),
                Decl::Member(i, r, k, j) => self
                    .block(i)
                    .and_then(|b| Ok(h::member_address(&b, r, k, j)?)),
            };
            let deps = self.pending.take().unwrap();
            let addr = value.wrap_err_with(|| {
                format!(
                    "declaration on export line {}",
                    self.export.declaration_lines[i]
                )
            })?;
            if deps.is_empty() {
                self.addresses.insert(n, addr);
                active.remove(&i);
            } else {
                ensure!(!finish, "unresolved declaration dependency");
                stack.push((n, true));
                stack.extend(deps.into_iter().rev().map(|d| (d, false)));
            }
        }
        Ok(self.addresses[&name])
    }
    fn simple(&mut self, i: usize) -> Result<h::AddrInfo> {
        as_info(&self.simple_preimages(i)?)
    }
    fn simple_preimages(&mut self, i: usize) -> Result<Declaration> {
        let (kind, d) = &self.export.declarations[i];
        let name = self.export.name(num(&d["name"])?)?;
        let params = numbers(&d["levelParams"])?;
        let u = params.len() as u64;
        let mut terms = Terms::new(self, params, HashMap::new())?;
        let ty = terms.expr(num(&d["type"])?)?;
        let pair = |a, i, extra: Option<Digest>| {
            let mut ap = vec![name, ty];
            ap.extend(extra);
            let mut ip = if a == 51 { vec![name, ty] } else { vec![ty] };
            if a == 49 {
                ip.extend(extra)
            }
            [Preimage::new(a, &[u], &ap), Preimage::new(i, &[u], &ip)]
        };
        Ok(match kind.as_str() {
            "thm" => pair(50, 66, None),
            "axiom" => {
                ensure!(d["isUnsafe"] == false, "unsafe axiom");
                pair(48, 64, None)
            }
            "def" => {
                ensure!(d["safety"] == "safe", "unsafe or partial definition");
                pair(49, 65, Some(terms.expr(num(&d["value"])?)?))
            }
            "opaque" => {
                ensure!(d["isUnsafe"] == false, "unsafe opaque");
                pair(51, 67, Some(terms.expr(num(&d["value"])?)?))
            }
            "quot" => {
                let pkg = h::quotient::package();
                ensure!(
                    self.address(h::name_str(&h::name_anon(), "Eq")?)? == pkg.eq
                        || self.pending.as_ref().is_some_and(|p| !p.is_empty()),
                    "quotient Eq"
                );
                let k = match string(&d["kind"])? {
                    "type" => 0,
                    "ctor" => 1,
                    "lift" => 2,
                    "ind" => 3,
                    _ => bail!("quotient kind"),
                };
                let m = &pkg.members[k];
                ensure!(
                    name == m.name
                        && u == m.universes
                        && (ty == m.ty || self.pending.as_ref().is_some_and(|p| !p.is_empty())),
                    "quotient signature"
                );
                [
                    Preimage::new(56, &[k as u64], &[h::quot_package(&pkg.eq)]),
                    Preimage::new(72, &[u], &[ty]),
                ]
            }
            _ => bail!("unsupported declaration kind"),
        })
    }
    fn block(&mut self, i: usize) -> Result<Digest> {
        if let Some(&a) = self.blocks.get(&i) {
            return Ok(a);
        }
        let e = self.export;
        let d = &e.declarations[i].1;
        let types = array(&d["types"])?;
        let mut relative = HashMap::new();
        for (k, t) in types.iter().enumerate() {
            ensure!(t["isUnsafe"] == false, "unsafe inductive");
            relative.insert(e.name(num(&t["name"])?)?, k as u64);
        }
        let cs = array(&d["ctors"])?
            .iter()
            .map(|c| Ok((e.name(num(&c["name"])?)?, c)))
            .collect::<Result<HashMap<_, _>>>()?;
        let params = numbers(&types[0]["levelParams"])?;
        let u = params.len() as u64;
        let mut terms = Terms::new(self, params, relative)?;
        let mut specs = Vec::new();
        for t in types {
            let mut ctors = Vec::new();
            for c in numbers(&t["ctors"])? {
                let name = e.name(c)?;
                let cv = cs.get(&name).ok_or_eyre("missing constructor")?;
                ctors.push((name, terms.expr(num(&cv["type"])?)?));
            }
            specs.push(h::IndSpec {
                name: e.name(num(&t["name"])?)?,
                ty: terms.expr(num(&t["type"])?)?,
                ctors,
            });
        }
        let structure = h::block_address(u, num(&types[0]["numParams"])?, &specs)?;
        let mut members = Vec::new();
        for (role, group) in ["types", "ctors", "recs"].into_iter().enumerate() {
            for m in array(&d[group])? {
                let name = e.name(num(&m["name"])?)?;
                let Decl::Member(_, member_role, i, j) = e.by_name[&name] else {
                    bail!("expected block member");
                };
                ensure!(member_role == role as u64, "member role mismatch");
                members.push((
                    Member {
                        role: member_role,
                        i,
                        j,
                    },
                    name,
                    m,
                ));
            }
        }
        members.sort_unstable_by_key(|&(member, _, _)| member);
        let references = members
            .iter()
            .map(|&(member, name, _)| Ok((name, member.reference()?)))
            .collect::<Result<HashMap<_, _>>>()?;
        let mut interfaces = Vec::with_capacity(members.len());
        for (member, _, value) in members {
            let info = self
                .member_info(d, member.role, value, &references)?
                .hash()?;
            interfaces.push(member.interface(info.digest())?);
        }
        let a = bind_block(structure, interface_root(&interfaces)?);
        if self.pending.as_ref().is_none_or(Vec::is_empty) {
            self.blocks.insert(i, a);
        }
        Ok(a)
    }
}

struct Terms<'a, 'e> {
    resolver: &'a mut Resolver<'e>,
    params: Vec<Digest>,
    relative: HashMap<Digest, u64>,
    references: Option<&'a HashMap<Digest, Digest>>,
    expressions: HashMap<u64, Digest>,
    incomplete: bool,
    dependencies: Option<HashSet<Digest>>,
    levels: HashMap<u64, Digest>,
}
impl<'a, 'e> Terms<'a, 'e> {
    fn new(
        r: &'a mut Resolver<'e>,
        params: Vec<u64>,
        relative: HashMap<Digest, u64>,
    ) -> Result<Self> {
        let params = params
            .into_iter()
            .map(|p| r.export.name(p))
            .collect::<Result<Vec<_>>>()?;
        ensure!(
            params.iter().collect::<HashSet<_>>().len() == params.len(),
            "duplicate universe parameter"
        );
        Ok(Self {
            resolver: r,
            params,
            relative,
            references: None,
            expressions: HashMap::new(),
            incomplete: false,
            dependencies: None,
            levels: HashMap::from([(0, h::level_zero())]),
        })
    }
    fn reference(&mut self, name: Digest) -> Result<Digest> {
        if let Some(&digest) = self.references.and_then(|refs| refs.get(&name)) {
            return Ok(digest);
        }
        if let Some(deps) = &mut self.dependencies {
            deps.insert(name);
            // Dependency collection discards the term digest. Continue checking siblings
            // when this constant's address is unavailable.
            match self.resolver.address(name) {
                Err(e) if e.is::<Missing>() => {
                    self.incomplete = true;
                    Ok(h::name_anon())
                }
                result => result,
            }
        } else {
            self.resolver.address(name)
        }
    }
    fn level(&mut self, id: u64) -> Result<Digest> {
        let mut stack = vec![(id, None)];
        while let Some((id, ready)) = stack.pop() {
            if self.levels.contains_key(&id) {
                continue;
            }
            let entering = ready.is_none();
            let row: Value = match ready {
                Some(row) => row,
                None => serde_json::from_str(
                    self.resolver
                        .export
                        .levels
                        .get(&id)
                        .ok_or_else(|| eyre!("unknown level {id}"))?,
                )?,
            };
            let (key, v) = variant(&row, &["param", "succ", "max", "imax"])?;
            if entering {
                let children = match key {
                    "param" => vec![],
                    "succ" => vec![num(v)?],
                    _ => numbers(v)?,
                };
                stack.push((id, Some(row)));
                for child in children.into_iter().rev() {
                    ensure!(child < id, "level order (cyclic or forward reference)");
                    stack.push((child, None));
                }
                continue;
            }
            let e = self.resolver.export;
            let child = |x: &Value| -> Result<Digest> { Ok(self.levels[&num(x)?]) };
            let value = match key {
                "param" => {
                    let p = e.name(num(v)?)?;
                    h::level_param(
                        self.params
                            .iter()
                            .position(|x| *x == p)
                            .ok_or_eyre("unbound universe")? as u64,
                    )?
                }
                "succ" => h::level_succ(&child(v)?),
                _ => {
                    ensure!(array(v)?.len() == 2, "binary level");
                    let a = child(&v[0])?;
                    let b = child(&v[1])?;
                    if key == "max" {
                        h::level_max(&a, &b)
                    } else {
                        h::level_imax(&a, &b)
                    }
                }
            };
            self.levels.insert(id, value);
        }
        Ok(self.levels[&id])
    }
    fn expr(&mut self, id: u64) -> Result<Digest> {
        let mut stack = vec![(id, None)];
        while let Some((id, ready)) = stack.pop() {
            if self.expressions.contains_key(&id) {
                continue;
            }
            let e = self.resolver.export;
            let entering = ready.is_none();
            let row: Value = match ready {
                Some(row) => row,
                None => serde_json::from_str(
                    e.expressions
                        .get(&id)
                        .ok_or_else(|| eyre!("unknown expression {id}"))?,
                )?,
            };
            let (key, v) = variant(
                &row,
                &[
                    "bvar", "sort", "app", "const", "lam", "forallE", "letE", "proj", "natVal",
                    "strVal", "mdata",
                ],
            )?;
            let fields: &[&str] = match key {
                "app" => &["fn", "arg"],
                "lam" | "forallE" => &["type", "body"],
                "letE" => &["type", "value", "body"],
                "mdata" => &["expr"],
                "proj" => &["struct"],
                _ => &[],
            };
            if entering && !fields.is_empty() {
                let children = fields
                    .iter()
                    .map(|k| num(&v[k]))
                    .collect::<Result<Vec<_>>>()?;
                stack.push((id, Some(row)));
                for child in children.into_iter().rev() {
                    ensure!(child < id, "expression order (cyclic or forward reference)");
                    stack.push((child, None));
                }
                continue;
            }
            let child = |k: &str| -> Result<Digest> { Ok(self.expressions[&num(&v[k])?]) };
            let value = match key {
                "bvar" => h::expr_bvar(num(v)?)?,
                "sort" => h::expr_sort(&self.level(num(v)?)?),
                "natVal" => h::expr_nat(string(v)?)?,
                "strVal" => h::expr_str(string(v)?)?,
                "app" => h::expr_app(&child("fn")?, &child("arg")?),
                "lam" => h::expr_lam(&child("type")?, &child("body")?),
                "forallE" => h::expr_pi(&child("type")?, &child("body")?),
                "letE" => h::expr_let(&child("type")?, &child("value")?, &child("body")?),
                "mdata" => child("expr")?,
                "proj" => {
                    let x = child("struct")?;
                    let n = e.name(num(&v["typeName"])?)?;
                    ensure!(
                        !self.relative.contains_key(&n),
                        "block-relative projection owner"
                    );
                    h::expr_proj(&self.reference(n)?, num(&v["idx"])?, &x)?
                }
                "const" => {
                    let us = numbers(&v["us"])?
                        .into_iter()
                        .map(|i| self.level(i))
                        .collect::<Result<Vec<_>>>()?;
                    let us = h::level_list(&us)?;
                    let n = e.name(num(&v["name"])?)?;
                    if let Some(&k) = self.relative.get(&n) {
                        h::expr_self(k, &us)?
                    } else {
                        h::expr_const(&self.reference(n)?, &us)
                    }
                }
                _ => unreachable!(),
            };
            self.expressions.insert(id, value);
        }
        Ok(self.expressions[&id])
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
            let Decl::Member(_, role, i, j) = decl else {
                continue;
            };
            if coordinates == [role, i, j]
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
            match self.preimages(name) {
                Ok(declaration) => {
                    ensure!(
                        interface(&declaration)? == (address, info),
                        "initial declaration interface mismatch for {spelling:?}"
                    );
                    return Ok(true);
                }
                Err(error) if error.is::<Missing>() => (),
                Err(error) => return Err(error),
            }
        }
        if let Some(coordinates) = coordinates {
            // The member address commits to the relative interface. Check it
            // independently when the ordinary info claims an unknown name.
            for (&candidate, &decl) in &self.export.by_name {
                let Decl::Member(_, role, i, j) = decl else {
                    continue;
                };
                ensure!(
                    coordinates != [role, i, j]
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

        let i = match decl {
            Decl::Simple(i) | Decl::Member(i, ..) => i,
        };
        self.decl_preimages(name, decl)
            .wrap_err_with(|| format!("declaration on export line {}", export.declaration_lines[i]))
    }
    fn decl_preimages(&mut self, name: Digest, decl: Decl) -> Result<Declaration> {
        let export = self.export;
        let Decl::Member(i, role, pos, j) = decl else {
            let Decl::Simple(i) = decl else {
                unreachable!()
            };
            return self.simple_preimages(i);
        };
        let address = Preimage::new(54, &[role, pos, j], &[self.block(i)?]);
        let d = &export.declarations[i].1;
        let group = match role {
            h::role::INDUCTIVE => "types",
            h::role::CONSTRUCTOR => "ctors",
            _ => "recs",
        };
        let m = array(&d[group])?
            .iter()
            .find(|m| {
                num(&m["name"])
                    .and_then(|id| export.name(id))
                    .is_ok_and(|n| n == name)
            })
            .ok_or_eyre("missing assumed block member")?;
        let info = self.member_info(d, role, m, &HashMap::new())?;
        Ok([address, info])
    }

    fn member_info(
        &mut self,
        d: &Value,
        role: u64,
        m: &Value,
        references: &HashMap<Digest, Digest>,
    ) -> Result<Preimage> {
        let name = self.export.name(num(&m["name"])?)?;
        let params = if role == h::role::RECURSOR {
            &m["levelParams"]
        } else {
            &d["types"][0]["levelParams"]
        };
        let params = numbers(params)?;
        let u = params.len() as u64;
        let mut terms = Terms::new(self, params, HashMap::new())?;
        terms.references = Some(references);
        let ty = terms.expr(num(&m["type"])?)?;
        let np = num(&m["numParams"])?;
        let info = match role {
            h::role::INDUCTIVE => Preimage::new(
                68,
                &[
                    u,
                    np,
                    num(&m["numIndices"])?,
                    array(&m["ctors"])?.len() as u64,
                    m["isRec"].as_bool().ok_or_eyre("isRec")? as u64,
                ],
                &[name, ty],
            ),
            h::role::CONSTRUCTOR => Preimage::new(69, &[u, np, num(&m["numFields"])?], &[name, ty]),
            _ => {
                let mut rules = vec![];
                for rule in array(&m["rules"])? {
                    rules.push(h::RecRule {
                        ctor: terms.reference(terms.resolver.export.name(num(&rule["ctor"])?)?)?,
                        nfields: num(&rule["nfields"])?,
                        rhs: terms.expr(num(&rule["rhs"])?)?,
                    });
                }
                let mut payload = vec![name, ty];
                for r in &rules {
                    payload.push(h::rec_rule(r)?)
                }
                Preimage::new(
                    70,
                    &[
                        u,
                        np,
                        num(&m["numIndices"])?,
                        num(&m["numMotives"])?,
                        num(&m["numMinors"])?,
                        m["k"].as_bool().ok_or_eyre("recursor flag")? as u64,
                        rules.len() as u64,
                    ],
                    &payload,
                )
            }
        };
        Ok(info)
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
            resolver.addresses.insert(name, actual.address);
        }
        Ok(())
    }
}
