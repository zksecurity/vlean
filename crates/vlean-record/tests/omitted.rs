//! A theorem without its proof is an import with the axioms its record names, or nothing at all.
use eyre::Result;
use vlean_record::{members, Recorder};

/// `useAxiom` is a theorem without its proof, and `user` rests on it.
fn export(axioms: &str) -> String {
    let phase = include_str!("../../../tests/lean/PhaseA.ndjson");
    let omitted = phase.replace(r#","value":19"#, axioms);
    assert_ne!(omitted, phase);
    omitted
        + r#"{"in":16,"str":{"pre":0,"str":"user"}}
{"ie":23,"const":{"name":11,"us":[]}}
{"thm":{"levelParams":[],"name":16,"type":1,"value":23}}"#
}

#[test]
fn dependents_take_the_axioms_of_the_record() -> Result<()> {
    let (mut recorder, metadata) = Recorder::load(export(r#","axioms":[1]"#).as_bytes())?;
    let import = &metadata.import;
    let axioms = |name: &str| -> Vec<String> {
        let found = import
            .decls
            .iter()
            .find(|d| import.name_string(d.name) == name);
        let set = &import.axiom_sets[found.unwrap().axioms as usize];
        let names = set.iter().map(|&i| import.decls[i as usize].name);
        names.map(|name| import.name_string(name)).collect()
    };
    assert_eq!(axioms("useAxiom"), ["baseP"]);
    assert_eq!(axioms("user"), ["baseP"]);
    let index = |name: &str| {
        let mut names = recorder.declarations().iter().map(|d| members(d)[0]);
        names.position(|c| recorder.name(c) == name).unwrap()
    };
    let (theorem, user) = (index("useAxiom"), index("user"));
    let error = recorder.native(theorem, false).unwrap_err().to_string();
    assert!(
        error.contains("without a proof cannot be admitted"),
        "{error}"
    );
    recorder.native(user, false)
}

#[test]
fn a_theorem_with_unknown_axioms_supports_nothing() -> Result<()> {
    let (mut recorder, metadata) = Recorder::load(export("").as_bytes())?;
    let (names, reason) = &metadata.import.skipped.units[0];
    assert_eq!(metadata.import.name_string(names[0]), "useAxiom");
    assert_eq!(reason, "the export leaves out the proof");
    let user = recorder.declarations().len() - 1;
    assert_eq!(
        recorder.name(members(&recorder.declarations()[user])[0]),
        "user"
    );
    let error = recorder.native(user, false).unwrap_err().to_string();
    assert!(error.contains("unknown constant"), "{error}");
    Ok(())
}
