//! Parity with the proof producer on the repository's exports. The producer resolves
//! declarations with its own code, so agreement here checks the resolver behind this crate
//! against an independent implementation. These tests need the workspace and are not packaged.
use std::{collections::HashMap, fs, path::PathBuf};
use vlean_address::{Address, Component, Digest, ErrorKind, Export, Kind, Name};
use vlean_hash::{self as h, NamePart};

fn workspace(path: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .join(path)
}

fn name(parts: Vec<NamePart>) -> Name {
    let components = parts.into_iter().map(|part| match part {
        NamePart::Str(text) => Component::Str(text),
        NamePart::Num(digits) => Component::Num(digits.parse().unwrap()),
    });
    Name::from_components(components).unwrap()
}

fn digest(digest: h::Digest) -> Digest {
    h::to_u32s(&digest).try_into().unwrap()
}

/// The producer's kind, address and info digest of every declaration it addresses.
fn produced(data: &[u8]) -> Vec<(Name, String, Digest, Digest)> {
    let mut importer = vlean_import::Import::new();
    importer.read(data).unwrap();
    let decls = importer.decls.clone();
    decls
        .iter()
        .map(|decl| {
            let kind = format!("{:?}", decl.kind);
            let name = name(importer.name_parts(decl.name));
            assert_eq!(name.digest(), digest(importer.name_digest(decl.name)));
            (name, kind, digest(decl.address), digest(decl.info))
        })
        .collect()
}

/// Compare every declaration of one export, in the given order, and count them.
fn compare(path: &std::path::Path, data: &[u8], reverse: bool) -> (usize, usize) {
    let mut expected = produced(data);
    let export = Export::read(data).unwrap();
    let listed: HashMap<Name, Kind> = export
        .declarations()
        .map(|d| (d.name().clone(), d.kind()))
        .collect();
    assert_eq!(listed.len(), export.declarations().count());
    // The producer addresses every declaration of these exports.
    assert_eq!(listed.len(), expected.len(), "{}", path.display());
    if reverse {
        expected.reverse();
    }
    let mut resolver = export.resolver();
    let mut members = 0;
    for (name, kind, address, info) in &expected {
        let context = format!("{} {name}", path.display());
        let declaration = export.get(name).expect(&context);
        members += usize::from(declaration.member().is_some());
        assert_eq!(&format!("{:?}", listed[name]), kind, "{context}");
        let resolved = resolver.resolve(name).expect(&context);
        assert_eq!(&format!("{:?}", resolved.kind()), kind, "{context}");
        assert_eq!(resolved.address().digest(), *address, "{context}");
        assert_eq!(resolved.info_digest().digest(), *info, "{context}");
        assert_eq!(resolver.address(name).unwrap(), resolved.address());
        for preimage in [resolved.address_preimage(), resolved.info_preimage()] {
            let payload: Vec<_> = preimage
                .payload()
                .iter()
                .map(|d| h::from_u32s(d.to_words()))
                .collect();
            let replayed = h::hash_tagged(preimage.tag(), preimage.fields(), &payload).unwrap();
            assert_eq!(digest(replayed), preimage.digest(), "{context}");
        }
        let input = resolved.address_preimage();
        assert_eq!(&input.fields()[..4], h::ADDRESS_FIELDS);
        assert_eq!(
            Address::from_preimage(input.tag(), input.fields(), input.payload()).unwrap(),
            resolved.address(),
            "{context}"
        );
    }
    (expected.len(), members)
}

#[test]
fn every_fixture_declaration_matches_the_producer() {
    let mut exports = 0;
    let mut declarations = 0;
    let mut members = 0;
    let mut paths: Vec<_> = fs::read_dir(workspace("tests/lean"))
        .unwrap()
        .map(|entry| entry.unwrap().path())
        .filter(|path| path.extension().is_some_and(|e| e == "ndjson"))
        .collect();
    paths.sort();
    for path in paths {
        let data = fs::read(&path).unwrap();
        let forward = compare(&path, &data, false);
        assert_eq!(compare(&path, &data, true), forward);
        exports += 1;
        declarations += forward.0;
        members += forward.1;
    }
    assert!(exports >= 38, "{exports} exports");
    assert!(
        declarations >= 3683 && members >= 1541,
        "{declarations} {members}"
    );
}

#[test]
fn the_bundled_example_is_the_repository_fixture() {
    assert_eq!(
        fs::read(workspace("tests/lean/PhaseA.ndjson")).unwrap(),
        include_bytes!("../examples/PhaseA.ndjson")
    );
}

#[test]
fn the_producer_does_not_import_the_consumer_resolver() {
    // The producer shares parsing and primitive hashing with this crate. If it also used
    // the consumer module, the parity above would compare the resolver with itself. Look
    // for a path into that module in code, not for the word.
    let mut pending = vec![workspace("crates/vlean-import/src")];
    let mut files = 0;
    while let Some(path) = pending.pop() {
        if path.is_dir() {
            pending.extend(fs::read_dir(&path).unwrap().map(|e| e.unwrap().path()));
        } else if path.extension().is_some_and(|e| e == "rs") {
            let source = fs::read_to_string(&path).unwrap();
            for (number, line) in source.lines().enumerate() {
                let code = line.split("//").next().unwrap();
                assert!(
                    !code.contains("consumer::") && !code.contains("::consumer"),
                    "{}:{}: {line}",
                    path.display(),
                    number + 1
                );
            }
            files += 1;
        }
    }
    assert!(files > 0);
}

#[test]
fn quotients_need_the_pinned_equality() {
    let data = fs::read_to_string(workspace("tests/lean/QuotBase.ndjson")).unwrap();
    let quotients = ["Quot", "Quot.mk", "Quot.lift", "Quot.ind"];
    let parse = |text: &str| -> Name { text.parse().unwrap() };
    let export = Export::read(data.as_bytes()).unwrap();
    let mut resolver = export.resolver();
    for text in quotients {
        let resolved = resolver.resolve(&parse(text)).unwrap();
        assert_eq!(resolved.kind(), Kind::Quotient);
        assert_eq!(resolved.address_preimage().tag(), 56);
    }

    // Rename the constructor of Eq. Its address is then not the pinned one.
    let row = r#"{"in":9,"str":{"pre":1,"str":"refl"}}"#;
    assert!(data.contains(row));
    let changed = data.replace(row, r#"{"in":9,"str":{"pre":1,"str":"rfl"}}"#);
    let quot_line = 1 + changed
        .lines()
        .position(|l| l.contains(r#""kind":"type""#))
        .unwrap();
    let quot_line = quot_line as u64;
    let export = Export::read(changed.as_bytes()).unwrap();
    let mut resolver = export.resolver();
    for _ in 0..2 {
        for text in quotients {
            let error = resolver.resolve(&parse(text)).unwrap_err();
            assert_eq!(
                error.kind(),
                ErrorKind::QuotientPinMismatch,
                "{text}: {error}"
            );
            // The other three mention Quot, so resolution reaches it first and fails there.
            assert_eq!(error.name(), Some(&parse("Quot")), "{text}");
            assert_eq!(error.line(), Some(quot_line), "{text}");
            let kind = resolver.address(&parse(text)).unwrap_err().kind();
            assert_eq!(kind, ErrorKind::QuotientPinMismatch);
        }
        // Declarations that reach no quotient stay available.
        assert_eq!(
            resolver.resolve(&parse("Eq")).unwrap().kind(),
            Kind::Inductive
        );
        assert!(resolver.address(&parse("Eq.rfl")).is_ok());
    }
}

#[test]
#[ignore = "requires the pinned Init export"]
fn pinned_init_matches_the_producer() {
    let path = std::env::var_os("VLEAN_INIT_EXPORT")
        .map(PathBuf::from)
        .unwrap_or_else(|| workspace("target/c3-native-init.ndjson"));
    let data = fs::read(&path).unwrap_or_else(|e| {
        panic!(
            "missing pinned Init export {} ({e}); set VLEAN_INIT_EXPORT",
            path.display()
        )
    });
    let (declarations, _) = compare(&path, &data, false);
    assert_eq!(declarations, 59979);
}
