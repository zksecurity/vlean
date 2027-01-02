//! Consumer-side interpretation of a named declaration, including its proof dependencies.
use super::*;

#[derive(Clone, Debug)]
pub struct ExportName {
    digest: Digest,
    spelling: String,
    input: String,
}

impl std::str::FromStr for ExportName {
    type Err = eyre::Report;
    fn from_str(input: &str) -> Result<Self> {
        let parts = consumer::parse_name(input)?;
        let spelling = parts.iter().map(|part| match part {
            h::NamePart::Str(text) => format!("«{text}»"),
            h::NamePart::Num(digits) => digits.clone(),
        });
        Ok(Self {
            digest: h::name_digest(&parts)?,
            spelling: spelling.collect::<Vec<_>>().join("."),
            input: input.to_owned(),
        })
    }
}

impl ExportName {
    /// Name as supplied by the caller, for diagnostics.
    pub fn input(&self) -> &str {
        &self.input
    }
    /// Lean name literal for the bundled exporter's command line.
    pub fn spelling(&self) -> &str {
        &self.spelling
    }
}

#[derive(serde::Serialize)]
pub struct DeclarationHash {
    pub kind: &'static str,
    #[serde(serialize_with = "crate::wire::address::serialize")]
    pub address: Hex,
    pub info: Hex,
    #[serde(serialize_with = "crate::wire::address::serialize_optional_list")]
    pub axioms: Option<Vec<Hex>>,
    pub core: Option<Hex>,
}

impl DeclarationIndex<'_> {
    pub fn challenge_theorem(&mut self, name: &ExportName) -> Result<(Hex, Hex)> {
        let ai = self.0.theorem(name.digest)?;
        Ok((ai.address.into(), ai.info.into()))
    }
    pub fn permitted_axiom(&mut self, name: &ExportName) -> Result<Hex> {
        Ok(self.0.axiom(name.digest)?.into())
    }
    pub fn hash(&mut self, name: &ExportName) -> Result<DeclarationHash> {
        let resolver = &mut self.0;
        let Some(id) = resolver.export.lookup(&name.digest) else {
            bail!("unknown declaration name {:?}", name.input());
        };
        let preimages = resolver.preimages(id)?;
        let (address, info) = interface(&preimages)?;
        let kind = match preimages[1].0 {
            64 => "axiom",
            65 => "definition",
            66 => "theorem",
            67 => "opaque",
            68 => "inductive",
            69 => "constructor",
            70 => "recursor",
            72 => "quotient",
            _ => bail!("unknown declaration tag"),
        };
        let axioms = resolver.axioms(id)?;
        let core = axioms
            .as_ref()
            .map(|set| {
                Ok::<_, eyre::Report>(Hex::from(h::core(
                    &address.digest(),
                    &info.digest(),
                    &h::axiom_set(set)?,
                )))
            })
            .transpose()?;
        Ok(DeclarationHash {
            kind,
            address,
            info,
            axioms: axioms.map(|v| v.into_iter().map(Hex::from).collect()),
            core,
        })
    }
}

/// The address of a statement dependency. Only absent proof data can produce a partial
/// result: malformed terms, cycles, unsafe declarations and address or interface failures
/// remain errors.
fn unless_missing(address: Result<Digest, consumer::Error>) -> Result<Option<Digest>> {
    match address {
        Ok(address) => Ok(Some(address)),
        Err(e) if e.kind() == ErrorKind::Missing => Ok(None),
        Err(e) => Err(report(e)),
    }
}

impl Resolver<'_> {
    fn line(&self, i: usize) -> String {
        format!("declaration on export line {}", self.export.row(i).line())
    }

    fn axioms(&mut self, name: NameId) -> Result<Option<Vec<Digest>>> {
        let e = self.export;
        let mut stack = vec![(name, false)];
        let mut active = HashSet::new();
        let mut done = HashSet::new();
        let mut axioms = HashSet::new();
        let mut complete = true;
        let root = e.row_index(name).ok_or_eyre("unknown declaration")?;
        if let Some(set) = self.axiom_sets.get(&root) {
            return Ok(set.clone());
        }
        while let Some((name, finish)) = stack.pop() {
            let Some(i) = e.row_index(name) else {
                complete = false;
                continue;
            };
            if finish {
                active.remove(&i);
                done.insert(i);
                continue;
            }
            if done.contains(&i) {
                continue;
            }
            ensure!(
                active.insert(i),
                "cyclic proof dependency at {:?}",
                e.hint(name)
            );
            if let Some(set) = self.axiom_sets.get(&i) {
                match set {
                    Some(set) => axioms.extend(set),
                    None => complete = false,
                }
                active.remove(&i);
                done.insert(i);
                continue;
            }
            let (deps, known) = self.proof_dependencies(i).wrap_err_with(|| self.line(i))?;
            complete &= known;
            if e.kind(name) == Some(Kind::Axiom) {
                match unless_missing(self.statements.address(name))? {
                    Some(a) => {
                        axioms.insert(a);
                    }
                    None => complete = false,
                }
            }
            stack.push((name, true));
            stack.extend(deps.into_iter().map(|n| (n, false)));
        }
        let set = complete.then(|| h::canonical_axioms(&axioms.into_iter().collect::<Vec<_>>()));
        self.axiom_sets.insert(root, set.clone());
        Ok(set)
    }

    /// The constants a declaration rests on, and whether the export has all of them.
    fn proof_dependencies(&mut self, i: usize) -> Result<(Vec<NameId>, bool)> {
        let e = self.export;
        let row = e.row(i);
        let dependencies = match row.record() {
            DeclRecord::Axiom(d) => e.constants([d.ty], &d.level_params),
            DeclRecord::Quot(d) => e.constants([d.ty], &d.level_params),
            DeclRecord::Def(d) => e.constants([d.ty, d.value], &d.level_params),
            DeclRecord::Thm(d) => e.constants([d.ty, d.value], &d.level_params),
            DeclRecord::Opaque(d) => e.constants([d.ty, d.value], &d.level_params),
            DeclRecord::Inductive(block) => e.block_constants(block),
        }
        .map_err(report)?;
        let mut complete = !row.proof_omitted();
        for &name in &dependencies {
            // Continue checking siblings when this constant's address is unavailable.
            complete &= unless_missing(self.statements.address(name))?.is_some();
        }
        Ok((dependencies, complete))
    }
}

impl Export {
    pub fn contains_declaration(&self, name: &ExportName) -> bool {
        self.0.lookup(&name.digest).is_some()
    }
    pub fn axiom_label(&self, address: Hex) -> Option<String> {
        let mut resolver = consumer::Resolver::new(&self.0);
        self.0
            .declared()
            .filter(|&n| {
                self.0.kind(n) == Some(Kind::Axiom)
                    && resolver.address(n).ok() == Some(address.digest())
            })
            .map(|n| self.0.hint(n))
            .min()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use eyre::WrapErr;
    use std::{fs, path::Path};

    #[test]
    fn every_small_export_matches_importer() -> Result<()> {
        let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/lean");
        for entry in fs::read_dir(dir)? {
            let path = entry?.path();
            if path.extension().is_none_or(|s| s != "ndjson") {
                continue;
            }
            let data = fs::read(&path)?;
            let mut importer = vlean_import::Import::new();
            importer.read(data.as_slice())?;
            let export = Export::read(data.as_slice())?;
            let ids: Vec<_> = importer.decls.iter().map(|d| d.name).collect();
            let addressed: HashSet<_> =
                ids.into_iter().map(|id| importer.name_digest(id)).collect();
            let mut skipped = export
                .0
                .declared()
                .filter(|&n| !addressed.contains(&export.0.name(n).unwrap()))
                .map(|n| export.0.hint(n))
                .collect::<Vec<_>>();
            skipped.sort();
            assert!(skipped.is_empty(), "{} skipped {skipped:?}", path.display());
            let mut index = DeclarationIndex::new(&export);
            for decl in &importer.decls {
                let spelling = importer
                    .name_parts(decl.name)
                    .into_iter()
                    .map(|p| match p {
                        h::NamePart::Str(s) => format!("«{s}»"),
                        h::NamePart::Num(n) => n,
                    })
                    .collect::<Vec<_>>()
                    .join(".");
                let found = index
                    .hash(&spelling.parse()?)
                    .wrap_err_with(|| format!("{} {spelling}", path.display()))?;
                let axioms = importer.axiom_sets[decl.axioms as usize]
                    .iter()
                    .map(|&i| importer.decls[i as usize].address)
                    .collect::<Vec<_>>();
                let expected = h::canonical_axioms(&axioms)
                    .into_iter()
                    .map(Hex::from)
                    .collect();
                assert_eq!(
                    (found.address, found.info, found.axioms),
                    (decl.address.into(), decl.info.into(), Some(expected)),
                    "{} {spelling}",
                    path.display()
                );
                assert_eq!(found.kind, format!("{:?}", decl.kind).to_lowercase());
                assert_eq!(
                    found.core,
                    Some(h::core(&decl.address, &decl.info, &h::axiom_set(&axioms)?).into())
                );
            }
        }
        Ok(())
    }

    #[test]
    fn deep_export_walks_and_cycles() -> Result<()> {
        use std::fmt::Write;
        const N: u64 = 200_000;
        for mode in ["level", "binder", "dependency"] {
            let mut data = String::from(
                r#"{"meta":{"format":{"version":"3.1.0"},"lean":{"version":"4.36.0","githash":"611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"}}}
{"ie":0,"sort":0}
"#,
            );
            for id in 1..=N {
                let prev = id - 1;
                match mode {
                    "level" => writeln!(data, r#"{{"il":{id},"succ":{prev}}}"#)?,
                    "binder" => writeln!(
                        data,
                        r#"{{"ie":{id},"forallE":{{"type":0,"body":{prev}}}}}"#
                    )?,
                    _ => {
                        writeln!(data, r#"{{"in":{id},"str":{{"pre":0,"str":"d{id}"}}}}"#)?;
                        if id > 1 {
                            writeln!(data, r#"{{"ie":{id},"const":{{"name":{prev},"us":[]}}}}"#)?;
                        }
                        let ty = if id == 1 { 0 } else { id };
                        writeln!(
                            data,
                            r#"{{"thm":{{"name":{id},"type":{ty},"value":{ty},"levelParams":[]}}}}"#
                        )?;
                    }
                }
            }
            if mode != "dependency" {
                if mode == "level" {
                    writeln!(data, r#"{{"ie":{N},"sort":{N}}}"#)?;
                }
                writeln!(data, r#"{{"in":{N},"str":{{"pre":0,"str":"d{N}"}}}}"#)?;
                writeln!(
                    data,
                    r#"{{"thm":{{"name":{N},"type":{N},"value":0,"levelParams":[]}}}}"#
                )?;
            }
            let export = Export::read(data.as_bytes())?;
            assert_eq!(
                DeclarationIndex::new(&export)
                    .hash(&format!("d{N}").parse()?)?
                    .axioms,
                Some(vec![])
            );
        }
        let cyclic = |expression: &str| {
            format!(
                r#"{{"meta":{{"format":{{"version":"3.1.0"}},"lean":{{"version":"4.36.0","githash":"611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"}}}}}}
{{"in":1,"str":{{"pre":0,"str":"test"}}}}
{expression}
{{"thm":{{"name":1,"type":1,"value":1,"levelParams":[]}}}}"#
            )
        };
        let e = Export::read(cyclic(r#"{"ie":1,"const":{"name":1,"us":[]}}"#).as_bytes())?;
        assert!(DeclarationIndex::new(&e)
            .hash(&"test".parse()?)
            .err()
            .unwrap()
            .chain()
            .any(|error| error.to_string().contains("cyclic")));
        // Intake requires every child expression to precede its parent.
        let e = Export::read(cyclic(r#"{"ie":1,"app":{"fn":1,"arg":0}}"#).as_bytes());
        assert_eq!(e.err().unwrap().to_string(), "line 3: expression order");
        Ok(())
    }

    #[test]
    fn mutually_dependent_statements_and_proofs_are_rejected() -> Result<()> {
        for (ty_a, ty_b, expected) in [
            (1, 2, r#"cyclic declaration address at "A""#),
            (0, 0, r#"cyclic proof dependency at "A""#),
        ] {
            let text = format!(
                r#"{{"meta":{{"format":{{"version":"3.1.0"}},"lean":{{"version":"4.36.0","githash":"611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"}}}}}}
{{"in":1,"str":{{"pre":0,"str":"A"}}}}
{{"in":2,"str":{{"pre":0,"str":"B"}}}}
{{"ie":0,"sort":0}}
{{"ie":1,"const":{{"name":2,"us":[]}}}}
{{"ie":2,"const":{{"name":1,"us":[]}}}}
{{"thm":{{"name":1,"type":{ty_a},"value":1,"levelParams":[]}}}}
{{"thm":{{"name":2,"type":{ty_b},"value":2,"levelParams":[]}}}}"#
            );
            let export = Export::read(text.as_bytes())?;
            assert!(DeclarationIndex::new(&export)
                .hash(&"A".parse()?)
                .err()
                .unwrap()
                .chain()
                .any(|error| error.to_string().contains(expected)));
        }
        Ok(())
    }
    #[test]
    fn a_constructor_that_mentions_itself_is_cyclic() -> Result<()> {
        let export = Export::read(
            r#"{"meta":{"format":{"version":"3.1.0"},"lean":{"version":"4.36.0","githash":"611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"}}}
{"in":1,"str":{"pre":0,"str":"T"}}
{"in":2,"str":{"pre":1,"str":"mk"}}
{"in":3,"str":{"pre":1,"str":"rec"}}
{"ie":0,"sort":0}
{"ie":1,"const":{"name":2,"us":[]}}
{"inductive":{"types":[{"name":1,"levelParams":[],"type":0,"numParams":0,"numIndices":0,"all":[1],"ctors":[2],"numNested":0,"isRec":false,"isUnsafe":false}],"ctors":[{"name":2,"levelParams":[],"type":1,"induct":1,"cidx":0,"numParams":0,"numFields":0,"isUnsafe":false}],"recs":[{"name":3,"levelParams":[],"type":0,"numParams":0,"numIndices":0,"numMotives":1,"numMinors":1,"rules":[{"ctor":2,"nfields":0,"rhs":0}],"k":false,"all":[1],"isUnsafe":false}]}}"#
                .as_bytes(),
        )?;
        for name in ["T", "T.mk", "T.rec"] {
            let err = DeclarationIndex::new(&export)
                .hash(&name.parse()?)
                .err()
                .unwrap();
            assert!(
                format!("{err:#}").contains("cyclic declaration address"),
                "{err:#}"
            );
        }
        Ok(())
    }

    #[test]
    fn opaque_value_contributes_to_address_and_axioms() -> Result<()> {
        let data = include_str!("../../../../tests/lean/PhaseA.ndjson").replace(
            r#""thm":{"all":[11]"#,
            r#""opaque":{"isUnsafe":false,"all":[11]"#,
        );
        let mut importer = vlean_import::Import::new();
        importer.read(data.as_bytes())?;
        let decl = importer
            .decls
            .iter()
            .find(|d| importer.name_string(d.name) == "useAxiom")
            .unwrap();
        let export = Export::read(data.as_bytes())?;
        let found = DeclarationIndex::new(&export).hash(&"useAxiom".parse()?)?;
        assert_eq!(found.kind, "opaque");
        assert_eq!(
            (found.address, found.info),
            (decl.address.into(), decl.info.into())
        );
        let expected = importer.axiom_sets[decl.axioms as usize]
            .iter()
            .map(|&i| importer.decls[i as usize].address)
            .collect::<Vec<_>>();
        assert_eq!(
            found.axioms,
            Some(
                h::canonical_axioms(&expected)
                    .into_iter()
                    .map(Hex::from)
                    .collect()
            )
        );
        Ok(())
    }

    #[test]
    fn structural_names_distinguish_display_collisions() -> Result<()> {
        let data = r#"{"meta":{"format":{"version":"3.1.0"},"lean":{"version":"4.36.0","githash":"611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"}}}
{"in":1,"str":{"pre":0,"str":"A"}}
{"in":2,"num":{"pre":1,"i":18446744073709551617}}
{"in":3,"str":{"pre":1,"str":"18446744073709551617"}}
{"in":4,"str":{"pre":0,"str":"A.18446744073709551617"}}
{"ie":0,"sort":0}
{"axiom":{"name":2,"type":0,"levelParams":[],"isUnsafe":false}}
{"axiom":{"name":3,"type":0,"levelParams":[],"isUnsafe":false}}
{"axiom":{"name":4,"type":0,"levelParams":[],"isUnsafe":false}}"#;
        let export = Export::read(data.as_bytes())?;
        let mut index = DeclarationIndex::new(&export);
        let mut seen = HashSet::new();
        for n in [
            "A.18446744073709551617",
            "A.«18446744073709551617»",
            "«A.18446744073709551617»",
        ] {
            assert!(seen.insert(index.hash(&n.parse()?)?.address));
        }
        for n in ["A.", "", "A..x", "«A", "«a»b", "x.00.y"] {
            assert!(n.parse::<ExportName>().is_err());
        }
        Ok(())
    }

    #[test]
    fn an_omitted_body_does_not_mask_an_invalid_sibling_proof() -> Result<()> {
        let fixture = include_str!("../../../../tests/lean/PhaseA.ndjson");
        let data = fixture
            .replace(r#","value":19"#, "")
            // Intake accepts this proof; its universe is bound only by the declaration.
            .replace(r#""type":9,"value":18"#, r#""type":9,"value":2"#)
            + r#"{"in":16,"str":{"pre":0,"str":"test"}}
{"ie":23,"const":{"name":10,"us":[]}}
{"ie":24,"const":{"name":11,"us":[]}}
{"ie":25,"app":{"fn":23,"arg":24}}
{"thm":{"levelParams":[],"name":16,"type":1,"value":25}}"#;
        let export = Export::read(data.as_bytes())?;
        let err = DeclarationIndex::new(&export)
            .hash(&"test".parse()?)
            .err()
            .unwrap();
        assert!(
            format!("{err:#}").contains("unbound universe")
                && err.to_string().contains("export line"),
            "{err}"
        );
        Ok(())
    }

    #[test]
    fn missing_proof_data_is_distinct_from_invalid_or_missing_statement() -> Result<()> {
        let data = include_str!("../../../../tests/lean/PhaseA.ndjson");
        let hash = |text: String| -> Result<DeclarationHash> {
            DeclarationIndex::new(&Export::read(text.as_bytes())?).hash(&"useAxiom".parse()?)
        };
        for text in [
            data.replace(",\"value\":19", ""),
            data.lines()
                .filter(|s| !s.contains("\"name\":2,\"type\":1"))
                .collect::<Vec<_>>()
                .join("\n"),
        ] {
            let found = hash(text)?;
            assert!(found.axioms.is_none() && found.core.is_none());
        }
        for text in [
            data.replace("\"value\":19", "\"value\":false"),
            data.replace("\"value\":19", "\"value\":9999"),
            data.replace("\"name\":1,\"type\":0", "\"name\":4,\"type\":0"),
            data.replace("\"isUnsafe\":false", "\"isUnsafe\":true"),
        ] {
            assert!(hash(text).is_err());
        }
        Ok(())
    }
}
