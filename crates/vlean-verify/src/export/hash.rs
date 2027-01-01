//! Consumer-side interpretation of a named declaration, including its proof dependencies.
use super::*;

#[derive(Clone, Debug)]
pub struct ExportName {
    digest: Digest,
    spelling: String,
    shortest: Option<String>,
    input: String,
}

/// What hashing a component costs the search for a name, besides its bytes.
const COMPONENT: usize = 16;

/// A string component in the spelling of openings, quoted only if it has to be. They have none for
/// a component with guillemets.
fn shortest_component(part: &str) -> Option<String> {
    let quoted = part.contains('.') || part.bytes().all(|c| c.is_ascii_digit());
    (!part.contains(['«', '»'])).then(|| {
        if quoted {
            format!("«{part}»")
        } else {
            part.to_owned()
        }
    })
}

impl std::str::FromStr for ExportName {
    type Err = eyre::Report;
    fn from_str(input: &str) -> Result<Self> {
        let mut rest = input;
        let mut digest = h::name_anon();
        let mut components = Vec::new();
        let mut shortest = Some(Vec::new());
        loop {
            if let Some(quoted) = rest.strip_prefix('«') {
                let (part, tail) = quoted.split_once('»').ok_or_eyre("unclosed « in name")?;
                digest = h::name_str(&digest, part)?;
                components.push(format!("«{part}»"));
                shortest = shortest
                    .zip(shortest_component(part))
                    .map(|(mut before, part)| {
                        before.push(part);
                        before
                    });
                rest = tail;
            } else {
                let end = rest.find('.').unwrap_or(rest.len());
                let part = &rest[..end];
                ensure!(
                    !part.is_empty() && !part.contains(['«', '»']),
                    "invalid name component"
                );
                if part.bytes().all(|c| c.is_ascii_digit()) {
                    ensure!(
                        part == "0" || !part.starts_with('0'),
                        "leading zero in numeric name component {part:?}"
                    );
                    digest = numeral::name_num(&digest, part)?;
                    components.push(part.to_owned());
                    shortest.iter_mut().for_each(|s| s.push(part.to_owned()));
                } else {
                    digest = h::name_str(&digest, part)?;
                    components.push(format!("«{part}»"));
                    shortest.iter_mut().for_each(|s| s.push(part.to_owned()));
                }
                rest = &rest[end..];
            }
            if rest.is_empty() {
                break;
            }
            rest = rest
                .strip_prefix('.')
                .ok_or_eyre("expected dot after name component")?;
        }
        Ok(Self {
            digest,
            spelling: components.join("."),
            shortest: shortest.map(|parts| parts.join(".")),
            input: input.to_owned(),
        })
    }
}

impl ExportName {
    /// The name with this digest among those that the importer displays as `display`. It joins the
    /// components with dots, so `a.1` can be `a.1`, `a.«1»` or `«a.1»`, and it leaves out empty
    /// components at the start.
    ///
    /// Only trying tells them apart, and there are exponentially many. The search tries the name
    /// with the shortest components first, and gives up once it has hashed some multiple of the
    /// display.
    pub(crate) fn from_display(display: &str, digest: Digest) -> Option<Self> {
        let mut budget = (1 << 14) + 32 * display.len();
        let (mut start, mut empties) = (h::name_anon(), Vec::new());
        loop {
            let parts = if display.is_empty() {
                (start == digest).then(Vec::new)
            } else {
                Self::partition(display, start, digest, &mut budget)
            };
            if let Some(parts) = parts {
                return [empties, parts].concat().join(".").parse().ok();
            }
            budget = budget.checked_sub(COMPONENT)?;
            start = h::name_str(&start, "").ok()?;
            empties.push("«»".to_owned());
        }
    }

    /// The components that `display` joins, the first of them not empty, which lead from `start` to
    /// `digest`.
    fn partition(
        display: &str,
        start: Digest,
        digest: Digest,
        budget: &mut usize,
    ) -> Option<Vec<String>> {
        /// Where a component starts, the digest before it, and what is tried next: the first end
        /// from `from` on, or the same end again for a string that could be a number.
        struct Component {
            start: usize,
            before: Digest,
            from: usize,
            as_string: bool,
        }
        let component = |start, before| Component {
            start,
            before,
            from: start,
            as_string: false,
        };
        let numeric = |part: &str| {
            part == "0" || (!part.starts_with('0') && part.bytes().all(|c| c.is_ascii_digit()))
        };
        let mut stack = vec![component(0, start)];
        let mut parts = Vec::new();
        loop {
            // The parts of all components but the one that is tried.
            parts.truncate(stack.len().checked_sub(1)?);
            let top = stack.last_mut()?;
            if top.from > display.len() {
                stack.pop();
                continue;
            }
            let rest = &display[top.from..];
            let end = rest.find('.').map_or(display.len(), |i| top.from + i);
            let part = &display[top.start..end];
            let is_number = !part.is_empty() && !top.as_string && numeric(part);
            if is_number {
                top.as_string = true;
            } else {
                (top.from, top.as_string) = (end + 1, false);
            }
            if end == 0 {
                continue;
            }
            *budget = budget.checked_sub(COMPONENT + part.len())?;
            let (name, spelled) = if is_number {
                (numeral::name_num(&top.before, part), Some(part.to_owned()))
            } else {
                (h::name_str(&top.before, part), shortest_component(part))
            };
            let (Ok(name), Some(spelled)) = (name, spelled) else {
                continue;
            };
            if end < display.len() {
                parts.push(spelled);
                stack.push(component(end + 1, name));
            } else if name == digest {
                parts.push(spelled);
                return Some(parts);
            }
        }
    }
    /// The spelling of openings: quotes only where a string component would read as something else.
    /// None for a name with guillemets, which openings cannot have.
    pub(crate) fn shortest(&self) -> Option<&str> {
        self.shortest.as_deref()
    }
    pub(crate) fn digest(&self) -> Digest {
        self.digest
    }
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
    pub address: Hex,
    pub info: Hex,
    pub axioms: Option<Vec<Hex>>,
    pub core: Option<Hex>,
}

// Only absent proof data can produce a partial result. Malformed terms, cycles,
// unsafe declarations and address/interface failures remain errors.
#[derive(Debug)]
pub(super) struct Missing(pub &'static str);
impl std::fmt::Display for Missing {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(self.0)
    }
}
impl std::error::Error for Missing {}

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
        ensure!(
            resolver.export.by_name.contains_key(&name.digest),
            "unknown declaration name {:?}",
            name.input()
        );
        let preimages = resolver.preimages(name.digest)?;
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
        let axioms = resolver.axioms(name.digest)?;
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

impl Resolver<'_> {
    fn axioms(&mut self, name: Digest) -> Result<Option<Vec<Digest>>> {
        let e = self.export;
        let mut stack = vec![(name, false)];
        let mut active = HashSet::new();
        let mut done = HashSet::new();
        let mut axioms = HashSet::new();
        let mut complete = true;
        let index = |decl: &Decl| decl.index();
        let root = index(e.by_name.get(&name).ok_or_eyre("unknown declaration")?);
        if let Some(set) = self.axiom_sets.get(&root) {
            return Ok(set.clone());
        }
        while let Some((name, finish)) = stack.pop() {
            let Some(i) = e.by_name.get(&name).map(index) else {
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
                e.declaration_name(&name)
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
            let (deps, known) = self.proof_dependencies(i).wrap_err_with(|| e.line(i))?;
            complete &= known;
            if e.is_axiom(name) {
                match self.address(name) {
                    Ok(a) => {
                        axioms.insert(a);
                    }
                    Err(e) if e.is::<Missing>() => complete = false,
                    Err(e) => return Err(e),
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
    fn proof_dependencies(&mut self, i: usize) -> Result<(Vec<Digest>, bool)> {
        let e = self.export;
        let row = &e.declarations[i];
        let dependencies = match &row.record {
            DeclRecord::Axiom(d) => e.constants([d.ty], &d.level_params),
            DeclRecord::Quot(d) => e.constants([d.ty], &d.level_params),
            DeclRecord::Def(d) => e.constants([d.ty, d.value], &d.level_params),
            DeclRecord::Thm(d) => {
                e.constants(std::iter::once(d.ty).chain(d.value), &d.level_params)
            }
            DeclRecord::Opaque(d) => e.constants([d.ty, d.value], &d.level_params),
            DeclRecord::Inductive(block) => e.block_constants(block),
        }?;
        // The axioms of an omitted proof are unknown.
        let mut complete = !matches!(&row.record, DeclRecord::Thm(d) if d.value.is_none());
        for &name in &dependencies {
            // Continue checking siblings when this constant's address is unavailable.
            match self.address(name) {
                Err(e) if e.is::<Missing>() => complete = false,
                result => {
                    let _ = result?;
                }
            }
        }
        Ok((dependencies, complete))
    }
}

impl Export {
    pub fn contains_declaration(&self, name: &ExportName) -> bool {
        self.by_name.contains_key(&name.digest)
    }
    pub fn axiom_label(&self, address: Hex) -> Option<String> {
        let mut resolver = Resolver::new(self);
        self.display_names
            .iter()
            .filter(|(_, names)| {
                names.iter().any(|&n| {
                    self.is_axiom(n) && resolver.address(n).ok() == Some(address.digest())
                })
            })
            .map(|(label, _)| label)
            .min()
            .cloned()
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
                .by_name
                .keys()
                .filter(|n| !addressed.contains(*n))
                .map(|n| {
                    export
                        .display_names
                        .iter()
                        .find(|(_, ns)| ns.contains(n))
                        .unwrap()
                        .0
                        .clone()
                })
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
                r#"{"meta":{"format":{"version":"3.1.0"}}}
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
                r#"{{"meta":{{"format":{{"version":"3.1.0"}}}}}}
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
                r#"{{"meta":{{"format":{{"version":"3.1.0"}}}}}}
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
            r#"{"meta":{"format":{"version":"3.1.0"}}}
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
        let data = r#"{"meta":{"format":{"version":"3.1.0"}}}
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
        for shortest in ["A.1", "A.«1»", "«A.1»", "_private.M.0.f", "7", "«007».é x"] {
            let name: ExportName = shortest.parse()?;
            assert_eq!(name.shortest(), Some(shortest));
            let again: ExportName = name.spelling().parse()?;
            assert_eq!(again.shortest(), Some(shortest));
        }
        // Guillemets are fine in a name, but not in an opening.
        let nested: ExportName = "«A«B»".parse()?;
        assert_eq!(nested.digest, h::name_str(&h::name_anon(), "A«B")?);
        assert_eq!(nested.shortest(), None);
        for n in ["A.", "", "A..x", "«A", "«a»b", "x.00.y"] {
            assert!(n.parse::<ExportName>().is_err());
        }
        Ok(())
    }

    /// The name as the importer displays it.
    fn displayed(name: &str) -> Result<(String, Digest)> {
        use vlean_import::NameNode;
        let mut nodes = vec![NameNode::Anon];
        let mut rest = name;
        while !rest.is_empty() {
            let before = nodes.len() as u32 - 1;
            let (node, tail) = match rest.strip_prefix('«') {
                Some(quoted) => {
                    let (part, tail) = quoted.split_once('»').ok_or_eyre("unclosed")?;
                    (NameNode::Str(before, part.into()), tail)
                }
                None => {
                    let (part, tail) = rest.split_at(rest.find('.').unwrap_or(rest.len()));
                    let digits = part.bytes().all(|c| c.is_ascii_digit());
                    let make = if digits { NameNode::Num } else { NameNode::Str };
                    (make(before, part.into()), tail)
                }
            };
            nodes.push(node);
            rest = tail.strip_prefix('.').unwrap_or(tail);
        }
        let last = nodes.len() as u32 - 1;
        let digest = name.parse::<ExportName>()?.digest;
        Ok((vlean_import::name_string(&nodes, last), digest))
    }

    #[test]
    fn names_are_recovered_from_what_the_importer_displays() -> Result<()> {
        for name in [
            "A.1",
            "A.«1»",
            "«A.1»",
            "_private.M.0.f",
            "7",
            "«007».é x",
            "«».X",
            "«».«».X.1",
            "«»",
            "«».«»",
            "A.«».B",
            "«.X»",
            "«».«.X»",
            "«a.b».«c.d».e",
        ] {
            let (display, digest) = displayed(name)?;
            let found = ExportName::from_display(&display, digest);
            assert_eq!(
                found.as_ref().and_then(ExportName::shortest),
                Some(name),
                "{display}"
            );
        }
        // Another display than the importer's, and another name.
        let (_, digest) = displayed("«».X")?;
        assert!(ExportName::from_display(".X", digest).is_none());
        assert!(ExportName::from_display("A.2", displayed("A.1")?.1).is_none());
        Ok(())
    }

    #[test]
    fn the_search_for_a_name_ends() -> Result<()> {
        // Components of any length are found at once when they are what the dots say.
        let long = vec!["component"; 20_000].join(".");
        let (display, digest) = displayed(&long)?;
        assert!(ExportName::from_display(&display, digest).is_some());
        // With 10,000 dots, all ways to read them would take forever.
        let dots = vec!["1"; 10_000].join(".");
        assert!(ExportName::from_display(&dots, h::name_anon()).is_none());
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
