//! Prove a theorem that uses two others of which only the claims are left.
mod support;
use eyre::{ensure, Result};
use std::{fs, path::Path, process::Command};
use vlean_verify::wire::{expanded_list, Document, Hex, Kind, Record, Sets};

fn vlean(dir: &Path, args: &[&str], code: i32) -> Result<String> {
    let out = Command::new(env!("CARGO_BIN_EXE_vlean"))
        .current_dir(dir)
        .args(args)
        .output()?;
    let stderr = String::from_utf8_lossy(&out.stderr);
    ensure!(
        out.status.code() == Some(code),
        "{args:?}: {}\n{stderr}",
        out.status
    );
    Ok(String::from_utf8(out.stdout)? + &stderr)
}

/// `source.ndjson` is PhaseA with two more theorems. `full.ndjson` adds `final`, which uses two
/// theorems of the source, and `renamed`, whose proof is another one. `omitted.ndjson` leaves out
/// the proofs of the source.
fn exports(dir: &Path) -> Result<()> {
    let phase = include_str!("../../../tests/lean/PhaseA.ndjson");
    let base = include_str!("../../../tests/lean/PhaseBase.ndjson");
    let theorem = |name: u32, spelling: &str, value: u32| {
        format!(
            r#"{{"in":{name},"str":{{"pre":0,"str":"{spelling}"}}}}
{{"thm":{{"levelParams":[],"name":{name},"type":1,"value":{value}}}}}
"#
        )
    };
    let source = format!(
        r#"{phase}{{"ie":23,"const":{{"name":10,"us":[]}}}}
{{"ie":24,"app":{{"fn":23,"arg":1}}}}
{{"ie":25,"const":{{"name":11,"us":[]}}}}
{{"ie":26,"app":{{"fn":24,"arg":25}}}}
{}{}"#,
        theorem(16, "again", 25),
        theorem(17, "more", 19)
    );
    let new = theorem(18, "final", 26) + &theorem(19, "renamed", 25);
    let mut omitted = source.clone();
    for proof in [
        r#""type":9,"value":18"#,
        r#""type":1,"value":19"#,
        r#""type":1,"value":25"#,
    ] {
        ensure!(omitted.contains(proof), "fixture proof {proof}");
        omitted = omitted.replace(proof, proof.split_once(',').unwrap().0);
    }
    fs::write(dir.join("PhaseBase.ndjson"), base)?;
    fs::write(dir.join("full.ndjson"), format!("{source}{new}"))?;
    fs::write(dir.join("omitted.ndjson"), format!("{omitted}{new}"))?;
    Ok(fs::write(dir.join("source.ndjson"), source)?)
}

/// The names and axiom counts of the entries that a publication or list adds.
fn leaves(path: &Path) -> Result<Vec<(String, usize)>> {
    let doc = Document::load(path)?;
    let mut sets = vec![];
    let mut found = vec![];
    for record in doc.records() {
        match record {
            Record::Set { axioms, .. } => sets.push(axioms.len()),
            Record::Leaf { name, set, .. } => found.push((name.clone(), sets[*set])),
            _ => {}
        }
    }
    Ok(found)
}

#[test]
fn a_theorem_is_proved_from_the_claims_of_others() -> Result<()> {
    support::in_scratch(|dir| {
        exports(&dir)?;
        let run = |args: &str, code| vlean(&dir, &args.split(' ').collect::<Vec<_>>(), code);
        // A single batch, whose proof is a join of the first layer.
        run("prove PhaseBase.ndjson -o base.vlean", 0)?;
        run("prove source.ndjson -o all.vlean", 0)?;
        // The first claim also opens a definition.
        run(
            "open all.vlean idProof polyId useAxiom again -o three.vclaim",
            0,
        )?;
        run("open all.vlean more -o more.vclaim", 0)?;
        fs::remove_file(dir.join("all.vlean"))?;

        let refused = run(
            "prove omitted.ndjson --initial base.vlean --partial -o no.vlean",
            1,
        )?;
        assert!(refused.contains("does not contain it"), "{refused}");

        run(
            "attach base.vlean --take three.vclaim 0,2,3 --take more.vclaim 0 --export omitted.ndjson -o library.vlean",
            0,
        )?;
        // A replaced theorem that was renamed since, without the theorem it was proved as.
        let moved = include_str!("../../../tests/lean/PhaseA.ndjson")
            .replace(r#""str":"useAxiom""#, r#""str":"moved""#)
            .replace(r#","value":19"#, "");
        fs::write(dir.join("moved.ndjson"), moved)?;
        let refused = run(
            "attach base.vlean --take more.vclaim 0 --export moved.ndjson -o no.vlean",
            1,
        )?;
        assert!(
            refused.contains("the statement of \"moved\" under another name"),
            "{refused}"
        );
        let library = Document::load(&dir.join("library.vlean"))?;
        assert_eq!(
            (library.kind, library.before),
            (Kind::Publication, Hex::empty())
        );
        let attached = leaves(&dir.join("library.vlean"))?;
        let expected = [("idProof", 0), ("useAxiom", 2), ("again", 2), ("more", 2)];
        assert_eq!(
            attached,
            expected.map(|(name, axioms)| (name.into(), axioms))
        );

        run(
            "prove omitted.ndjson --initial library.vlean -o extension.vlean",
            0,
        )?;
        let added = leaves(&dir.join("extension.vlean"))?;
        assert!(added.contains(&("final".into(), 2)), "{added:?}");
        assert!(added.contains(&("renamed".into(), 2)), "{added:?}");
        assert!(
            !added.iter().any(|(name, _)| name == "useAxiom"),
            "{added:?}"
        );
        run("aggregate library.vlean extension.vlean -o closed.vlean", 0)?;
        run("open closed.vlean final -o final.vclaim", 0)?;

        // The statement and the axioms come from an export with every proof.
        let hash = |name: &str| run(&format!("hash {name} --export full.ndjson"), 0);
        let (p, proof) = (hash("baseP")?, hash("baseProof")?);
        let verify = format!(
            "verify final.vclaim --address {} --allow-axiom {}",
            hash("final")?.trim(),
            p.trim()
        );
        run(&verify, 1)?;
        run(&format!("{verify} --allow-axiom {}", proof.trim()), 0)?;
        Ok(())
    })
}

#[test]
fn another_axiom_bound_in_the_initial_tree_replans_the_same_export() -> Result<()> {
    support::in_scratch(|dir| {
        exports(&dir)?;
        let run = |args: &str, code| vlean(&dir, &args.split(' ').collect::<Vec<_>>(), code);
        run("plan source.ndjson --work-dir all.work", 0)?;
        let all = expanded_list(&dir.join("all.work/after.vlist"), &[])?;
        let base_p = all.records().iter().find_map(|record| match record {
            Record::Leaf { name, address, .. } if name == "baseP" => Some(*address),
            _ => None,
        });
        // The planned tree, with `useAxiom` resting on both axioms or on `baseP` alone.
        let initial = |name: &str, both: bool| -> Result<()> {
            use vlean_hash as h;
            let (mut records, mut sets) = (vec![], Sets::default());
            let (mut axioms, mut roots) = (vec![], vec![]);
            for record in all.records() {
                match record {
                    Record::Set { axioms: set, .. } => axioms.push(set.clone()),
                    Record::Leaf {
                        name,
                        address,
                        info,
                        decl,
                        set,
                    } => {
                        let mut bound = axioms[*set].clone();
                        if ["useAxiom", "again"].contains(&name.as_str()) && !both {
                            bound = base_p.into_iter().collect();
                        }
                        let digests: Vec<_> = bound.iter().map(|a| a.digest()).collect();
                        roots.push(h::leaf(&h::core(
                            &address.digest(),
                            &info.digest(),
                            &h::axiom_set(&digests)?,
                        )));
                        let set = sets.intern(&bound, &mut records);
                        records.push(Record::Leaf {
                            name: name.clone(),
                            address: *address,
                            info: *info,
                            decl: decl.clone(),
                            set,
                        });
                    }
                    _ => {}
                }
            }
            let root = h::leaf_tree(&roots).into();
            records.insert(0, Record::header(Kind::List, Hex::empty(), root));
            Document::from_records(records)?.save(&dir.join(name))
        };
        for (name, both) in [
            ("two.vlist", true),
            ("one.vlist", false),
            ("two.vlist", true),
        ] {
            initial(name, both)?;
            run(
                &format!("plan omitted.ndjson --initial {name} --work-dir final.work"),
                0,
            )?;
            // The plan refers to its base.
            let plan = dir.join("final.work/after.vlist");
            assert!(!leaves(&plan)?.iter().any(|(name, _)| name == "useAxiom"));
            expanded_list(&plan, &[dir.join(name)])?.save(&dir.join("planned.vlist"))?;
            let planned = leaves(&dir.join("planned.vlist"))?;
            let bound = planned.iter().find(|(name, _)| name == "final").unwrap().1;
            assert_eq!(bound, if both { 2 } else { 1 }, "{name}: {planned:?}");
            assert_eq!(
                planned
                    .iter()
                    .filter(|(name, _)| name == "useAxiom")
                    .count(),
                1
            );
        }
        Ok(())
    })
}
