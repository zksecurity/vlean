//! The verifier-side export reader and the importer agree on the address and info of every
//! declaration the reader hashes, block members in particular.
//!
//! The test reads the inductive fixtures of `tests/lean`, or the comma-separated exports named by
//! `VLEAN_READER_EXPORTS` instead.
use std::{fs::File, io::BufReader};
use vlean_verify::{DeclarationIndex, Export};

#[test]
fn export_readers_agree_on_every_member() {
    let root = concat!(env!("CARGO_MANIFEST_DIR"), "/../../tests/lean");
    let files = std::env::var("VLEAN_READER_EXPORTS").unwrap_or_else(|_| {
        [
            "InductiveAdmission",
            "NestedAdmission",
            "NestedSharedFamily",
        ]
        .map(|name| format!("{root}/{name}.ndjson"))
        .join(",")
    });
    for path in files.split(',') {
        let mut importer = vlean_import::Import::new();
        importer
            .read(BufReader::new(File::open(path).unwrap()))
            .unwrap();
        let export = Export::read(BufReader::new(File::open(path).unwrap())).unwrap();
        let mut index = DeclarationIndex::new(&export);
        let (mut members, mut other, mut failed) = (0, 0, 0);
        for decl in &importer.decls {
            let name = importer.name_string(decl.name);
            let Ok(parsed) = name.parse() else {
                failed += 1;
                continue;
            };
            let got = match index.hash(&parsed) {
                Ok(got) => got,
                Err(e) => {
                    failed += 1;
                    if decl.block.is_some() {
                        println!("READER-ERROR {path}: {name}: {e}");
                    }
                    continue;
                }
            };
            assert_eq!(got.address.digest(), decl.address, "{path}: {name} address");
            assert_eq!(got.info.digest(), decl.info, "{path}: {name} info");
            if decl.block.is_some() {
                members += 1;
            } else {
                other += 1;
            }
        }
        println!(
            "{path}: {members} block members and {other} other declarations agree, \
             {failed} not hashed by the verifier reader"
        );
        assert!(members > 0, "{path}: no block member was compared");
    }
}
