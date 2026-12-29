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

/// PhaseA with `final : baseP := idProof baseP useAxiom` and `useAxiom` under another name.
fn exports(dir: &Path) -> Result<()> {
    let phase = include_str!("../../../tests/lean/PhaseA.ndjson");
    let full = format!(
        r#"{phase}{{"in":16,"str":{{"pre":0,"str":"final"}}}}
{{"ie":23,"const":{{"name":10,"us":[]}}}}
{{"ie":24,"app":{{"fn":23,"arg":1}}}}
{{"ie":25,"const":{{"name":11,"us":[]}}}}
{{"ie":26,"app":{{"fn":24,"arg":25}}}}
{{"thm":{{"levelParams":[],"name":16,"type":1,"value":26}}}}
{{"in":17,"str":{{"pre":0,"str":"renamed"}}}}
{{"thm":{{"levelParams":[],"name":17,"type":1,"value":25}}}}
"#
    );
    let mut omitted = full.clone();
    for proof in [r#""type":9,"value":18"#, r#""type":1,"value":19"#] {
        ensure!(omitted.contains(proof), "fixture proof {proof}");
        let kept = proof.split_once(',').unwrap().0;
        omitted = omitted.replace(proof, kept);
    }
    fs::write(dir.join("PhaseA.ndjson"), phase)?;
    fs::write(
        dir.join("PhaseBase.ndjson"),
        include_str!("../../../tests/lean/PhaseBase.ndjson"),
    )?;
    fs::write(dir.join("full.ndjson"), full)?;
    Ok(fs::write(dir.join("omitted.ndjson"), omitted)?)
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
        run("prove PhaseA.ndjson -o all.vlean", 0)?;
        // The first claim also opens a definition.
        run("open all.vlean idProof polyId -o id.vclaim", 0)?;
        run("open all.vlean useAxiom -o axiom.vclaim", 0)?;
        fs::remove_file(dir.join("all.vlean"))?;

        let refused = run(
            "prove omitted.ndjson --initial base.vlean --partial -o no.vlean",
            1,
        )?;
        assert!(refused.contains("does not contain it"), "{refused}");

        run(
            "attach base.vlean id.vclaim axiom.vclaim --export omitted.ndjson -o library.vlean",
            0,
        )?;
        // A replaced theorem that was renamed since, without the theorem it was proved as.
        let moved = include_str!("../../../tests/lean/PhaseA.ndjson")
            .replace(r#""str":"useAxiom""#, r#""str":"moved""#)
            .replace(r#","value":19"#, "");
        fs::write(dir.join("moved.ndjson"), moved)?;
        let refused = run(
            "attach base.vlean axiom.vclaim --export moved.ndjson -o no.vlean",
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
        assert_eq!(attached, [("idProof".into(), 0), ("useAxiom".into(), 2)]);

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
        run("plan PhaseA.ndjson --work-dir all.work", 0)?;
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
                        if name == "useAxiom" && !both {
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
            let planned = leaves(&dir.join("final.work/after.vlist"))?;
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
