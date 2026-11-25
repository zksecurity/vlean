//! Address calculation from the user's kernel export. Only the selected statement's
//! address closure is visited, so theorem proof terms need no declarations.
use eyre::{bail, ensure, eyre, OptionExt, Result};
use serde_json::Value;
use std::{
    collections::{HashMap, HashSet},
    io::BufRead,
};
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
fn variant<'a>(v: &'a Value, names: &[&'static str]) -> Result<(&'static str, &'a Value)> {
    let mut present = names.iter().filter_map(|&n| v.get(n).map(|x| (n, x)));
    let first = present.next().ok_or_eyre("unknown export record")?;
    ensure!(present.next().is_none(), "ambiguous export record");
    Ok(first)
}

// Check declaration and term objects. Exporter metadata, mdata payloads and
// reducibility hints do not enter the kernel statement encoding.
fn fields(kind: &str, obj: &Value) -> Result<()> {
    let allowed = match kind {
        "str" => "pre str",
        "num" => "pre i",
        "app" => "fn arg",
        "const" => "name us",
        "lam" | "forallE" => "name binderInfo type body",
        "letE" => "name type value body nondep",
        "proj" => "typeName idx struct",
        "axiom" => "name type levelParams isUnsafe",
        "thm" => "name type levelParams value all",
        "def" => "name type levelParams value all hints safety",
        "opaque" => "name type levelParams value all isUnsafe",
        "quot" => "name type levelParams kind",
        "inductive" => "types ctors recs",
        "types" => "name type levelParams numParams numIndices all ctors numNested isRec isUnsafe isReflexive",
        "ctors" => "name type levelParams numParams numFields cidx induct isUnsafe",
        "recs" => "name type levelParams numParams numIndices numMotives numMinors rules k isUnsafe all",
        "rules" => "ctor nfields rhs",
        _ => return Ok(()),
    };
    let obj = obj.as_object().ok_or_eyre("expected export object")?;
    for key in obj.keys() {
        ensure!(
            allowed.split_ascii_whitespace().any(|f| key == f),
            "unexpected {kind} field {key}"
        );
    }
    if matches!(kind, "inductive" | "recs") {
        for field in ["types", "ctors", "recs", "rules"] {
            if let Some(rows) = obj.get(field) {
                for row in array(rows)? {
                    fields(field, row)?;
                }
            }
        }
    }
    Ok(())
}

// Every constructor record has one owner and one place in that owner's list.
fn constructor_records(block: &Value) -> Result<()> {
    let mut expected = HashMap::new();
    for t in array(&block["types"])? {
        for (i, n) in numbers(&t["ctors"])?.into_iter().enumerate() {
            ensure!(
                expected.insert(n, (t, i)).is_none(),
                "duplicate constructor membership"
            );
        }
    }
    let mut field_counts = HashMap::new();
    for c in array(&block["ctors"])? {
        let n = num(&c["name"])?;
        let (owner, i) = expected
            .remove(&n)
            .ok_or_eyre("duplicate or unlisted constructor")?;
        ensure!(
            c["induct"] == owner["name"] && num(&c["cidx"])? == i as u64,
            "constructor owner or index"
        );
        ensure!(
            c["numParams"] == owner["numParams"] && c["levelParams"] == owner["levelParams"],
            "constructor parameters"
        );
        field_counts.insert(n, num(&c["numFields"])?);
    }
    ensure!(expected.is_empty(), "missing constructor record");
    for rec in array(&block["recs"])? {
        for rule in array(&rec["rules"])? {
            if let Some(&count) = field_counts.get(&num(&rule["ctor"])?) {
                ensure!(
                    count == num(&rule["nfields"])?,
                    "constructor rule field count"
                );
            }
        }
    }
    Ok(())
}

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
    by_name: HashMap<Digest, Decl>,
    display_names: HashMap<String, Vec<Digest>>,
}

impl Export {
    pub fn read(reader: impl BufRead) -> Result<Self> {
        let mut s = Self::default();
        s.names.insert(0, h::name_anon());
        let mut display = HashMap::from([(0, String::new())]);
        let mut header = false;
        let mut has_metadata = false;
        for line in reader.lines() {
            let line = line?;
            if line.trim().is_empty() {
                continue;
            }
            serde_json::from_str::<crate::json::UniqueFields>(&line)?;
            let row: Value = serde_json::from_str(&line)?;
            let (key, v) = variant(
                &row,
                &[
                    "meta",
                    "in",
                    "il",
                    "ie",
                    "axiom",
                    "def",
                    "thm",
                    "opaque",
                    "quot",
                    "inductive",
                ],
            )?;
            ensure!(key == "meta" || header, "missing export header");
            let field_count = if matches!(key, "in" | "il" | "ie") {
                2
            } else {
                1
            };
            ensure!(
                row.as_object().is_some_and(|o| o.len() == field_count),
                "unexpected export row fields"
            );
            for (kind, obj) in row.as_object().unwrap() {
                fields(kind, obj)?;
            }
            match key {
                "meta" => {
                    ensure!(
                        !header && row["meta"]["format"]["version"] == "3.1.0",
                        "export format"
                    );
                    header = true;
                }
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
                    ensure!(
                        row.pointer("/letE/nondep") != Some(&Value::Bool(true)),
                        "noncanonical let nondep flag"
                    );
                    has_metadata |= key == "ie" && row.get("mdata").is_some();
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
                    let check_params = |v: &Value| -> Result<()> {
                        let params = numbers(&v["levelParams"])?;
                        let mut seen = HashSet::new();
                        for p in params {
                            ensure!(seen.insert(s.name(p)?), "duplicate universe parameter");
                        }
                        Ok(())
                    };
                    if key == "inductive" {
                        for group in ["types", "ctors", "recs"] {
                            for member in array(&v[group])? {
                                check_params(member)?;
                            }
                        }
                    } else {
                        check_params(v)?;
                        if key == "quot" {
                            let expected = vlean_import::quotient_parameters(string(&v["kind"])?);
                            let params = numbers(&v["levelParams"])?;
                            ensure!(
                                params.len() == expected.len(),
                                "quotient universe parameters"
                            );
                            for (p, part) in params.into_iter().zip(expected) {
                                ensure!(
                                    s.name(p)? == h::name_str(&h::name_anon(), part)?,
                                    "quotient universe parameters"
                                );
                            }
                        }
                    }
                    let index = s.declarations.len();
                    if key == "inductive" {
                        let types = array(&v["types"])?;
                        ensure!(!types.is_empty(), "empty block");
                        ensure!(
                            types
                                .iter()
                                .all(|t| t["levelParams"] == types[0]["levelParams"]
                                    && t["numParams"] == types[0]["numParams"]),
                            "inconsistent mutual block parameters"
                        );
                        constructor_records(v)?;
                        let block: vlean_import::InductiveDecl = serde_json::from_value(v.clone())?;
                        block.check_layout().map_err(|e| eyre!(e))?;
                        let mut expected = HashMap::new();
                        for (i, t) in types.iter().enumerate() {
                            let name = s.name(num(&t["name"])?)?;
                            s.bind(name, Decl::Member(index, h::role::INDUCTIVE, i as u64, 0))?;
                            for (j, c) in numbers(&t["ctors"])?.into_iter().enumerate() {
                                s.bind(
                                    s.name(c)?,
                                    Decl::Member(index, h::role::CONSTRUCTOR, i as u64, j as u64),
                                )?;
                            }
                            expected.insert(h::name_str(&name, "rec")?, i as u64);
                        }
                        let recs = array(&v["recs"])?;
                        let first = s.name(num(&types[0]["name"])?)?;
                        for i in types.len()..recs.len() {
                            expected.insert(
                                h::name_str(&first, &format!("rec_{}", 1 + i - types.len()))?,
                                i as u64,
                            );
                        }
                        for r in recs {
                            let name = s.name(num(&r["name"])?)?;
                            let i = expected
                                .remove(&name)
                                .ok_or_eyre("unexpected recursor name")?;
                            s.bind(name, Decl::Member(index, h::role::RECURSOR, i, 0))?;
                        }
                        ensure!(expected.is_empty(), "missing recursor");
                    } else {
                        s.bind(s.name(num(&v["name"])?)?, Decl::Simple(index))?;
                    }
                    s.declarations.push((key.into(), v.clone()));
                }
            }
        }
        ensure!(header, "missing export header");
        if has_metadata {
            // Rows are stored by ID and may occur out of order in the file.
            let mut terms: Vec<_> = s.expressions.iter().collect();
            terms.sort_unstable_by_key(|(id, _)| **id);
            let mut metadata = vlean_import::Metadata::default();
            for (_, row) in terms {
                metadata
                    .observe(&vlean_import::parse_line(row)?)
                    .map_err(|e| eyre!(e))?;
            }
            for (kind, value) in &s.declarations {
                let mut row = serde_json::json!({(kind): value});
                // Statement-only exports may omit the existential proof witness.
                if kind == "thm" && value.get("value").is_none() {
                    row[kind]["value"] = value["type"].clone();
                }
                metadata
                    .observe(&serde_json::from_value(row)?)
                    .map_err(|e| eyre!(e))?;
            }
        }
        for (id, spelling) in display {
            let digest = s.name(id)?;
            if s.by_name.contains_key(&digest) {
                s.display_names.entry(spelling).or_default().push(digest);
            }
        }
        Ok(s)
    }
    fn bind(&mut self, n: Digest, d: Decl) -> Result<()> {
        ensure!(
            self.by_name.insert(n, d).is_none(),
            "duplicate declaration name"
        );
        Ok(())
    }
    fn name(&self, n: u64) -> Result<Digest> {
        self.names.get(&n).copied().ok_or_eyre("unknown name")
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
    active: HashSet<usize>,
}
impl<'a> Resolver<'a> {
    pub(super) fn new(export: &'a Export) -> Self {
        Self {
            export,
            addresses: HashMap::new(),
            blocks: HashMap::new(),
            active: HashSet::new(),
        }
    }
    fn address(&mut self, name: Digest) -> Result<Digest> {
        if let Some(&a) = self.addresses.get(&name) {
            return Ok(a);
        }
        let decl = *self
            .export
            .by_name
            .get(&name)
            .ok_or_eyre("missing declaration in statement closure")?;
        let i = match decl {
            Decl::Simple(i) | Decl::Member(i, ..) => i,
        };
        ensure!(self.active.insert(i), "cyclic declaration address");
        let addr = match decl {
            Decl::Simple(i) => self.simple(i)?.address,
            Decl::Member(i, r, k, j) => h::member_address(&self.block(i)?, r, k, j)?,
        };
        self.active.remove(&i);
        self.addresses.insert(name, addr);
        Ok(addr)
    }
    fn simple(&mut self, i: usize) -> Result<h::AddrInfo> {
        let (kind, d) = &self.export.declarations[i];
        let name = self.export.name(num(&d["name"])?)?;
        let params = numbers(&d["levelParams"])?;
        let u = params.len() as u64;
        let mut terms = Terms::new(self, params, HashMap::new())?;
        let ty = terms.expr(num(&d["type"])?)?;
        Ok(match kind.as_str() {
            "thm" => h::theorem(u, &name, &ty)?,
            "axiom" => {
                ensure!(d["isUnsafe"] == false, "unsafe axiom");
                h::axiom(u, &name, &ty)?
            }
            "def" => {
                ensure!(d["safety"] == "safe", "unsafe or partial definition");
                h::definition(u, &name, &ty, &terms.expr(num(&d["value"])?)?)?
            }
            "opaque" => {
                ensure!(d["isUnsafe"] == false, "unsafe opaque");
                h::opaque(u, &name, &ty, &terms.expr(num(&d["value"])?)?)?
            }
            "quot" => {
                let pkg = h::quotient::package();
                ensure!(
                    self.address(h::name_str(&h::name_anon(), "Eq")?)? == pkg.eq,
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
                    name == m.name && u == m.universes && ty == m.ty,
                    "quotient signature"
                );
                m.hashes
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
        let a = h::block_address(u, num(&types[0]["numParams"])?, &specs)?;
        self.blocks.insert(i, a);
        Ok(a)
    }
}

struct Terms<'a, 'e> {
    resolver: &'a mut Resolver<'e>,
    params: Vec<Digest>,
    relative: HashMap<Digest, u64>,
    expressions: HashMap<u64, Digest>,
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
            expressions: HashMap::new(),
            levels: HashMap::from([(0, h::level_zero())]),
        })
    }
    fn level(&mut self, id: u64) -> Result<Digest> {
        if let Some(&h) = self.levels.get(&id) {
            return Ok(h);
        }
        let e = self.resolver.export;
        let row = serde_json::from_str(e.levels.get(&id).ok_or_eyre("unknown level")?)?;
        let (key, v) = variant(&row, &["param", "succ", "max", "imax"])?;
        let mut child = |x: &Value| {
            let n = num(x)?;
            ensure!(n < id, "level order");
            self.level(n)
        };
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
        Ok(value)
    }
    fn expr(&mut self, id: u64) -> Result<Digest> {
        if let Some(&h) = self.expressions.get(&id) {
            return Ok(h);
        }
        let e = self.resolver.export;
        let row = serde_json::from_str(
            e.expressions
                .get(&id)
                .ok_or_else(|| eyre!("unknown expression {id}"))?,
        )?;
        let (key, v) = variant(
            &row,
            &[
                "bvar", "sort", "app", "const", "lam", "forallE", "letE", "proj", "natVal",
                "strVal", "mdata",
            ],
        )?;
        let mut child = |k: &str| {
            let n = num(&v[k])?;
            ensure!(n < id, "expression order");
            self.expr(n)
        };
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
                h::expr_proj(&self.resolver.address(n)?, num(&v["idx"])?, &x)?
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
                    h::expr_const(&self.resolver.address(n)?, &us)
                }
            }
            _ => unreachable!(),
        };
        self.expressions.insert(id, value);
        Ok(value)
    }
}

impl Resolver<'_> {
    pub(super) fn check_interface(
        &mut self,
        spelling: &str,
        address: Digest,
        info: Digest,
    ) -> Result<()> {
        let names = self
            .export
            .display_names
            .get(spelling)
            .ok_or_eyre("missing publication declaration")?;
        for name in names {
            let result = self.interpreted(*name);
            self.active.clear();
            if result.is_ok_and(|ai| ai.address == address && ai.info == info) {
                return Ok(());
            }
        }
        bail!("publication declaration interface mismatch for {spelling}")
    }
}
impl Export {
    pub(super) fn interpreted(&self, name: Digest) -> Result<h::AddrInfo> {
        Resolver::new(self).interpreted(name)
    }
}
impl Resolver<'_> {
    fn interpreted(&mut self, name: Digest) -> Result<h::AddrInfo> {
        let export = self.export;
        let decl = *export
            .by_name
            .get(&name)
            .ok_or_eyre("unknown assumed declaration")?;

        let Decl::Member(i, role, _, _) = decl else {
            let Decl::Simple(i) = decl else {
                unreachable!()
            };
            return self.simple(i);
        };
        let address = self.address(name)?;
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
        let params = if role == h::role::RECURSOR {
            &m["levelParams"]
        } else {
            &d["types"][0]["levelParams"]
        };
        let params = numbers(params)?;
        let u = params.len() as u64;
        let mut terms = Terms::new(self, params, HashMap::new())?;
        let ty = terms.expr(num(&m["type"])?)?;
        let np = num(&m["numParams"])?;
        let info = match role {
            h::role::INDUCTIVE => h::inductive_info(
                u,
                np,
                num(&m["numIndices"])?,
                array(&m["ctors"])?.len() as u64,
                m["isRec"].as_bool().ok_or_eyre("isRec")?,
                &ty,
            )?,
            h::role::CONSTRUCTOR => h::constructor_info(u, np, num(&m["numFields"])?, &ty)?,
            _ => {
                let mut rules = vec![];
                for rule in array(&m["rules"])? {
                    rules.push(h::RecRule {
                        ctor: terms.resolver.address(export.name(num(&rule["ctor"])?)?)?,
                        nfields: num(&rule["nfields"])?,
                        rhs: terms.expr(num(&rule["rhs"])?)?,
                    });
                }
                h::recursor_info(&h::RecursorInfo {
                    u,
                    num_params: np,
                    num_indices: num(&m["numIndices"])?,
                    num_motives: num(&m["numMotives"])?,
                    num_minors: num(&m["numMinors"])?,
                    k: m["k"].as_bool().ok_or_eyre("recursor flag")?,
                    ty,
                    rules,
                })?
            }
        };
        Ok(h::AddrInfo { address, info })
    }
}

#[cfg(test)]
mod comparison {
    use super::*;
    use std::{fs::File, io::BufReader, path::Path};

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
