//! Theorems whose proofs an export leaves out, because a claim or publication proves them.
use super::*;
use crate::wire::{Document, Record as Wire};
use std::collections::BTreeSet;

pub struct OmittedTheorem {
    pub spelling: String,
    pub address: Hex,
    pub info: Hex,
    /// The line of its record.
    pub line: usize,
}

impl Export {
    pub fn omitted_theorems(&self) -> Result<Vec<OmittedTheorem>> {
        let mut resolver = Resolver::new(self);
        let mut spellings: HashMap<_, _> = self
            .display_names
            .iter()
            .flat_map(|(spelling, names)| names.iter().map(move |name| (*name, spelling)))
            .collect();
        self.declarations
            .iter()
            .filter_map(|row| match &row.record {
                DeclRecord::Thm(d) if d.value.is_none() => Some((row.line, d.name)),
                _ => None,
            })
            .map(|(line, name)| {
                let name = self.name(name)?;
                let hashes = resolver.theorem(name)?;
                Ok(OmittedTheorem {
                    spelling: spellings.remove(&name).cloned().unwrap_or_default(),
                    address: hashes.address.into(),
                    info: hashes.info.into(),
                    line,
                })
            })
            .collect()
    }

    /// The axioms that `initial` records for each omitted theorem, by line, as name indices of
    /// this export.
    pub fn omitted_axioms(&self, initial: &Document) -> Result<HashMap<usize, Vec<u32>>> {
        let omitted = self.omitted_theorems()?;
        if omitted.is_empty() {
            return Ok(HashMap::new());
        }
        let mut bounds: HashMap<_, _> = omitted
            .iter()
            .map(|t| ((t.address, t.info), BTreeSet::new()))
            .collect();
        let spellings: HashSet<_> = omitted.iter().map(|t| t.spelling.as_str()).collect();
        let statements: HashSet<_> = omitted.iter().map(|t| t.info).collect();
        let mut other_statements = HashSet::new();
        // Theorems with an omitted statement and another name. The info leaves the name out.
        let mut other_names = HashMap::new();
        for record in initial.records() {
            let Wire::Leaf {
                name,
                address,
                info,
                decl,
                set,
            } = record
            else {
                continue;
            };
            if let Some(sets) = bounds.get_mut(&(*address, *info)) {
                sets.insert(initial.axioms(*set).to_vec());
            } else if spellings.contains(name.as_str()) {
                other_statements.insert(name.as_str());
            } else if decl[0].0 == h::tag::ADDR_THM && statements.contains(info) {
                other_names.insert(*info, name.as_str());
            }
        }
        let axioms = self.axioms_by_address()?;
        omitted
            .iter()
            .map(|t| {
                let sets = &bounds[&(t.address, t.info)];
                let least = least(sets).ok_or_else(|| {
                    let reason = if !sets.is_empty() {
                        "has it with several sets of axioms, none of which is contained in all others"
                    } else if let Some(name) = other_names.get(&t.info) {
                        return eyre!(
                            "the initial tree does not contain {:?}, whose proof the export leaves out, but it proves the same statement as {name:?}. If the theorem was renamed, export {name:?} without a proof and prove {:?} from it",
                            t.spelling,
                            t.spelling
                        );
                    } else if other_statements.contains(t.spelling.as_str()) {
                        "proves another statement under this name"
                    } else {
                        "does not contain it"
                    };
                    eyre!(
                        "the export leaves out the proof of {:?} ({}), and the initial tree {reason}",
                        t.spelling,
                        t.address
                    )
                })?;
                let names = least
                    .iter()
                    .map(|axiom| match axioms.get(axiom) {
                        Some(&(name, line)) if line < t.line => Ok(name),
                        _ => Err(eyre!(
                            "{:?} rests on the axiom {axiom}, which the export does not declare before it",
                            t.spelling
                        )),
                    })
                    .collect::<Result<_>>()?;
                Ok((t.line, names))
            })
            .collect()
    }

    /// The name index and line of every safe axiom that has an address.
    fn axioms_by_address(&self) -> Result<HashMap<Hex, (u32, usize)>> {
        let mut resolver = Resolver::new(self);
        let mut found = HashMap::new();
        for row in &self.declarations {
            if let DeclRecord::Axiom(d) = &row.record {
                if !d.is_unsafe {
                    if let Ok(address) = resolver.axiom(self.name(d.name)?) {
                        found.insert(address.into(), (d.name, row.line));
                    }
                }
            }
        }
        Ok(found)
    }
}

/// The set contained in all others. Sets are sorted.
fn least(sets: &BTreeSet<Vec<Hex>>) -> Option<&Vec<Hex>> {
    let smallest = sets.iter().min_by_key(|set| set.len())?;
    sets.iter()
        .all(|set| smallest.iter().all(|axiom| set.contains(axiom)))
        .then_some(smallest)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::wire::{Kind, Sets};

    const PHASE_A: &str = include_str!("../../../../tests/lean/PhaseA.ndjson");

    /// `useAxiom` with its proof left out.
    fn omitted() -> String {
        PHASE_A
            .replace(r#","value":19"#, "")
            .replace(r#""value":19,"#, "")
    }

    fn address(export: &Export, name: &str) -> Hex {
        let index = DeclarationIndex::new(export).hash(&name.parse().unwrap());
        index.unwrap().address
    }

    /// A list with one leaf of `useAxiom` for each set of axioms.
    fn initial(export: &Export, name: &str, sets: &[Vec<Hex>]) -> Result<Document> {
        let theorem = DeclarationIndex::new(export).hash(&name.parse()?)?;
        let decl = DeclarationIndex::new(export).opening(name, theorem.address, theorem.info)?;
        let mut records = vec![];
        let mut interned = Sets::default();
        let mut leaves = vec![];
        for axioms in sets {
            let set = interned.intern(axioms, &mut records);
            let digests: Vec<_> = axioms.iter().map(|axiom| axiom.digest()).collect();
            leaves.push(h::leaf(&h::core(
                &theorem.address.digest(),
                &theorem.info.digest(),
                &h::axiom_set(&digests)?,
            )));
            records.push(Wire::Leaf {
                name: "useAxiom".into(),
                address: theorem.address,
                info: theorem.info,
                decl: decl.clone(),
                set,
            });
        }
        let root = h::leaf_tree(&leaves).into();
        records.insert(0, Wire::header(Kind::List, Hex::empty(), root));
        Document::from_records(records)
    }

    #[test]
    fn an_omitted_proof_takes_the_least_axioms_of_the_initial_tree() -> Result<()> {
        let full = Export::read(PHASE_A.as_bytes())?;
        let export = Export::read(omitted().as_bytes())?;
        let (p, proof) = (address(&full, "baseP"), address(&full, "baseProof"));
        let mut both = vec![p, proof];
        both.sort();

        assert!(full.omitted_theorems()?.is_empty());
        let theorem = &export.omitted_theorems()?[0];
        assert_eq!(theorem.spelling, "useAxiom");
        assert_eq!(theorem.address, address(&full, "useAxiom"));

        let axioms = |sets: &[Vec<Hex>]| -> Result<usize> {
            let found = export.omitted_axioms(&initial(&full, "useAxiom", sets)?)?;
            Ok(found[&theorem.line].len())
        };
        assert_eq!(axioms(std::slice::from_ref(&both))?, 2);
        assert_eq!(axioms(&[both.clone(), vec![p]])?, 1);
        assert_eq!(axioms(&[both, vec![]])?, 0);
        let err = axioms(&[vec![p], vec![proof]]).unwrap_err().to_string();
        assert!(err.contains("none of which is contained"), "{err}");
        let err = axioms(&[vec![theorem.address]]).unwrap_err().to_string();
        assert!(err.contains("does not declare before it"), "{err}");
        Ok(())
    }

    #[test]
    fn an_omitted_proof_needs_its_exact_statement_in_the_initial_tree() -> Result<()> {
        let full = Export::read(PHASE_A.as_bytes())?;
        let export = Export::read(omitted().as_bytes())?;
        let empty = Document::from_records(vec![
            Wire::header(Kind::List, Hex::empty(), Hex::empty()),
            Wire::Empty {},
        ])?;
        let err = export.omitted_axioms(&empty).unwrap_err().to_string();
        assert!(err.contains("does not contain it"), "{err}");
        // The theorem under another name.
        let renamed = PHASE_A.replace(r#""str":"useAxiom""#, r#""str":"moved""#);
        assert_ne!(renamed, PHASE_A);
        let renamed = Export::read(renamed.replace(r#","value":19"#, "").as_bytes())?;
        let tree = initial(&full, "useAxiom", &[vec![]])?;
        let err = renamed.omitted_axioms(&tree).unwrap_err().to_string();
        assert!(
            err.contains(r#"proves the same statement as "useAxiom""#),
            "{err}"
        );
        // Another theorem under the same display name.
        let other = initial(&full, "idProof", &[vec![]])?;
        let err = export.omitted_axioms(&other).unwrap_err().to_string();
        assert!(err.contains("proves another statement"), "{err}");
        Ok(())
    }

    #[test]
    fn only_an_absent_proof_is_omitted() {
        for (value, message) in [
            (r#","value":null"#, "null export field"),
            (r#","axioms":[]"#, "unexpected thm field axioms"),
            (r#","axioms":null"#, "null export field"),
            (
                r#","value":19,"axioms":[]"#,
                "axioms of a theorem with a proof",
            ),
        ] {
            let text = PHASE_A.replace(r#","value":19"#, value);
            assert_ne!(text, PHASE_A);
            let err = Export::read(text.as_bytes()).err().unwrap();
            assert!(format!("{err:#}").contains(message), "{value}: {err:#}");
        }
    }
}
