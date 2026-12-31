//! Seal claims and prove theorems that rest on them, with either release for tests.
#![cfg(any(feature = "clear-release", feature = "draft-release"))]
mod support;
use eyre::{ensure, OptionExt, Result};
use std::{fs, path::Path, process::Command};
use vlean_verify::{
    bundle::Bundle,
    wire::{Document, Hex},
};
#[cfg(not(feature = "draft-release"))]
use vlean_verify::{
    bundle::{AxiomSet, Node, Statement},
    release::clear,
    Verifier,
};

fn vlean(dir: &Path, args: &str, code: i32) -> Result<String> {
    let out = Command::new(env!("CARGO_BIN_EXE_vlean"))
        .current_dir(dir)
        .args(args.split(' '))
        .output()?;
    let stderr = String::from_utf8_lossy(&out.stderr);
    ensure!(
        out.status.code() == Some(code),
        "{args}: {}\n{stderr}",
        out.status
    );
    Ok(String::from_utf8(out.stdout)? + &stderr)
}

/// The fixture without the proofs of the theorems `omit`, and without the theorems `drop`.
fn export(omit: &[&str], drop: &[&str]) -> Result<String> {
    let source = include_str!("../../../tests/lean/StandardAxioms.ndjson");
    let mut names = std::collections::HashMap::new();
    let mut out = String::new();
    for line in source.lines() {
        let mut row: serde_json::Value = serde_json::from_str(line)?;
        if let (Some(id), Some(name)) = (row["in"].as_u64(), row["str"]["str"].as_str()) {
            if row["str"]["pre"] == 0 {
                names.insert(id, name.to_owned());
            }
        }
        let name = row["thm"]["name"].as_u64().and_then(|id| names.get(&id));
        let name = name.map(String::as_str).unwrap_or_default();
        if drop.contains(&name) {
            continue;
        }
        if omit.contains(&name) {
            let theorem = row["thm"].as_object_mut().ok_or_eyre("a theorem")?;
            theorem.remove("value").ok_or_eyre("a proof")?;
            out += &format!("{row}\n");
            continue;
        }
        out += &format!("{line}\n");
    }
    Ok(out)
}

fn names(bundle: &Bundle) -> Vec<Vec<&str>> {
    bundle
        .nodes()
        .iter()
        .map(|node| node.statements().iter().map(|s| s.name.as_str()).collect())
        .collect()
}

#[test]
fn sealed_claims_carry_the_claims_they_rest_on() -> Result<()> {
    support::in_scratch(|dir| {
        let run = |args: &str| vlean(&dir, args, 0);
        let refuse = |args: &str, why: &str| -> Result<()> {
            let said = vlean(&dir, args, 1)?;
            ensure!(said.contains(why), "{args}: {said}");
            Ok(())
        };
        let others = ["chosen", "quotient", "plain"];
        let without = |more: &[&'static str]| [&others[..], more].concat();
        for (file, text) in [
            (
                "PhaseBase",
                include_str!("../../../tests/lean/PhaseBase.ndjson").to_owned(),
            ),
            ("full", export(&[], &[])?),
            ("left", export(&["shared"], &without(&["right", "top"]))?),
            ("right", export(&["shared"], &without(&["left", "top"]))?),
            ("top", export(&["shared", "left", "right"], &others)?),
        ] {
            fs::write(dir.join(file).with_extension("ndjson"), text)?;
        }
        run("prove PhaseBase.ndjson -o base.vlean")?;
        run("prove full.ndjson -o full.vlean")?;

        // A claim from the empty tree.
        let said = run("seal full.vlean plain shared --axioms propext -o shared.vclaim")?;
        assert!(
            said.contains(&format!("warning: {}", vlean_plan::seal::NOTICE)),
            "{said}"
        );
        assert!(run("seal --help")?.contains(vlean_plan::seal::NOTICE));
        refuse(
            "seal full.vlean shared --axioms Quot.sound -o no.vclaim",
            "shared uses the axioms propext",
        )?;
        refuse(
            "seal full.vlean twice --axioms propext -o no.vclaim",
            "twice is not a theorem",
        )?;
        refuse(
            "seal full.vlean shared shared --axioms propext -o no.vclaim",
            "selected twice",
        )?;

        // Two theorems rest on it.
        for name in ["left", "right"] {
            run(&format!(
                "attach base.vlean --take shared.vclaim 1 --export {name}.ndjson -o {name}-base.vlean"
            ))?;
            run(&format!(
                "prove {name}.ndjson --initial {name}-base.vlean -o {name}-new.vlean"
            ))?;
            run(&format!(
                "aggregate {name}-base.vlean {name}-new.vlean -o {name}.vlean"
            ))?;
            refuse(
                &format!("seal {name}.vlean {name} --axioms propext -o no.vclaim"),
                "no given claim states the assumption",
            )?;
            run(&format!(
                "seal {name}.vlean {name} --axioms Quot.sound,propext --with shared.vclaim -o {name}.vclaim"
            ))?;
        }
        // The publication finds this base without being told, and it stays as it is.
        let base = fs::read(dir.join("left-base.vlean"))?;
        let said = vlean(
            &dir,
            "seal left.vlean left --axioms Quot.sound,propext --with shared.vclaim -o left-base.vlean",
            2,
        )?;
        assert!(said.contains("is input"), "{said}");
        assert!(fs::read(dir.join("left-base.vlean"))? == base);
        let assumed = Document::load(&dir.join("left.vlean"))?.before;
        assert_ne!(assumed, Hex::empty());
        refuse(
            "attach base.vlean --take shared.vclaim 0 --export left.ndjson -o no.vlean",
            "is no theorem whose proof the export leaves out",
        )?;
        refuse(
            "attach base.vlean --take shared.vclaim 1,1 --export left.ndjson -o no.vlean",
            "is taken twice",
        )?;

        // One rests on both. Their common claim is there once.
        let top = |takes: &str, with: &str, output: &str| -> Result<Bundle> {
            run(&format!(
                "attach base.vlean {takes} --export top.ndjson -o top-base.vlean"
            ))?;
            run(&format!(
                "prove top.ndjson --initial top-base.vlean --work-dir {output}.plan -o top-new.vlean"
            ))?;
            run("aggregate top-base.vlean top-new.vlean -o top.vlean")?;
            run(&format!(
                "seal top.vlean top --axioms Classical.choice,Quot.sound,propext {with} -o {output}"
            ))?;
            Bundle::load(&dir.join(output))
        };
        let shared = "--take shared.vclaim 1";
        let bundle = top(
            &format!("{shared} --take left.vclaim 0 --take right.vclaim 0"),
            "--with shared.vclaim --with right.vclaim --with left.vclaim",
            "top.vclaim",
        )?;
        let expected = [
            vec!["plain", "shared"],
            vec!["right"],
            vec!["left"],
            vec!["top"],
        ];
        // A recursive proof hides the claims below.
        let shown = if cfg!(feature = "draft-release") {
            3
        } else {
            0
        };
        assert_eq!(names(&bundle), expected[shown..]);
        // A theorem from a claim with a join proof is no assumption.
        run("open full.vlean top left -o opened.vclaim")?;
        let bundle = top(
            &format!("--take opened.vclaim 1 {shared} --take right.vclaim 0"),
            "--with shared.vclaim --with right.vclaim",
            "mixed.vclaim",
        )?;
        let expected = [vec!["plain", "shared"], vec!["right"], vec!["top"]];
        let shown = if cfg!(feature = "draft-release") {
            2
        } else {
            0
        };
        assert_eq!(names(&bundle), expected[shown..]);
        #[cfg(feature = "draft-release")]
        for claim in ["shared", "left", "top"] {
            let claim = Bundle::load(&dir.join(claim).with_extension("vclaim"))?;
            assert_eq!(claim.nodes().len(), 1);
            assert_eq!(claim.claim().release(), vlean_verify::release::z::NUMBER);
            assert!(claim.claim().assumptions().is_empty());
            assert_eq!(claim.claim().proof().len(), bundle.claim().proof().len());
        }

        let address = run("hash top --export full.ndjson")?;
        let verify = format!("verify top.vclaim --address {}", address.trim());
        let said = run(&format!("{verify} --allow-any-axioms"))?;
        assert!(said.contains("Result: accepted\n"), "{said}");
        refuse(&format!("{verify} --no-axioms"), "Result: rejected")?;
        let other = run("hash left --export full.ndjson")?;
        refuse(
            &format!(
                "verify top.vclaim --address {} --allow-any-axioms",
                other.trim()
            ),
            "Result: rejected",
        )?;
        #[cfg(not(feature = "draft-release"))]
        tampered(&Bundle::load(&dir.join("shared.vclaim"))?)?;
        Ok(())
    })
}

/// Changes of a node that its proof does not cover.
#[cfg(not(feature = "draft-release"))]
fn tampered(bundle: &Bundle) -> Result<()> {
    let verifier = Verifier::local()?;
    let node = bundle.claim();
    let check = |statements: &[Statement], proof: &[u8]| -> Result<()> {
        let node = Node::new(clear::NUMBER, clear::CODEC, &[], statements, proof)?;
        verifier.verify_bundle(&Bundle::new(vec![node])?).map(drop)
    };
    let (statements, proof) = (node.statements(), node.proof());
    check(statements, proof)?;
    let with = |change: fn(&mut Vec<Statement>)| {
        let mut statements = statements.to_vec();
        change(&mut statements);
        statements
    };
    // More axioms can be permitted, and no fewer than are used.
    check(&with(|s| s[0].entry.axioms = AxiomSet::ALL), proof)?;
    assert!(check(&with(|s| s[1].entry.axioms = AxiomSet::NONE), proof).is_err());
    assert!(check(&with(|s| s.swap(0, 1)), proof).is_err());
    assert!(check(&with(|s| s.truncate(1)), proof).is_err());
    // `shared` uses propext, the third axiom, and `plain` none.
    assert_eq!(proof[..2], [0, 4]);
    for (i, bits) in [(0, 4), (1, 0), (1, 8)] {
        let mut proof = proof.to_vec();
        proof[i] = bits;
        assert!(check(statements, &proof).is_err(), "{i} {bits}");
    }
    assert!(check(statements, &proof[..1]).is_err());
    let node = Node::new(1, clear::CODEC, &[], statements, proof)?;
    let error = verifier
        .verify_bundle(&Bundle::new(vec![node])?)
        .unwrap_err();
    assert!(format!("{error:#}").contains("release 1"), "{error:#}");
    Ok(())
}
