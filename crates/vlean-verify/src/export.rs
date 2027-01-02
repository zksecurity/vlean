//! Consumer-side interpretation of kernel exports. The tables and the statement resolver are
//! the ones `vlean-address` uses, so both give a declaration the same address. Statement
//! addresses are independent of proof terms. Only the axiom-bound calculation here follows
//! proof dependencies.
mod hash;
use crate::wire::{interface, Declaration, Hex, Preimage};
use eyre::{bail, ensure, eyre, OptionExt, Result, WrapErr};
pub use hash::{DeclarationHash, ExportName};
use std::{
    collections::{HashMap, HashSet},
    io::BufRead,
};
use vlean_export::consumer::{self, ErrorKind, Kind, NameId};
use vlean_export::DeclRecord;
use vlean_hash::{self as h, Digest};

/// The validated rows of an export. Every reference points to an earlier row.
pub struct Export(consumer::Export);

/// A shared error as this crate reports it: the cause under the line of its declaration.
fn report(error: consumer::Error) -> eyre::Report {
    if let (Some(line), true) = (error.line(), error.in_resolution()) {
        return eyre!("{}", error.message()).wrap_err(format!("declaration on export line {line}"));
    }
    if error.kind() == ErrorKind::Io {
        if let Some(io) = error.into_io_error() {
            return io.into();
        }
        return eyre!("export read failed");
    }
    eyre!("{error}")
}

impl Export {
    pub fn read(reader: impl BufRead) -> Result<Self> {
        consumer::Export::read(reader).map(Self).map_err(report)
    }
    fn kind(&self, name: Digest) -> Option<Kind> {
        self.0.kind(self.0.lookup(&name)?)
    }
    pub(super) fn is_axiom(&self, n: Digest) -> bool {
        self.kind(n) == Some(Kind::Axiom)
    }
    pub(super) fn axiom(&self, name: Digest) -> Result<Digest> {
        Resolver::new(self).axiom(name)
    }
    pub(super) fn theorem(&self, name: Digest) -> Result<h::AddrInfo> {
        Resolver::new(self).theorem(name)
    }
    pub(super) fn interpreted(&self, name: Digest) -> Result<h::AddrInfo> {
        Resolver::new(self).interpreted(name)
    }
}

/// Statement addresses from the shared resolver, and the axiom sets of proofs.
pub(super) struct Resolver<'a> {
    export: &'a consumer::Export,
    statements: consumer::Resolver<'a>,
    axiom_sets: HashMap<usize, Option<Vec<Digest>>>,
}
impl<'a> Resolver<'a> {
    pub(super) fn new(export: &'a Export) -> Self {
        Self {
            export: &export.0,
            statements: consumer::Resolver::new(&export.0),
            axiom_sets: HashMap::new(),
        }
    }
    /// The declaration outside inductive blocks that binds `name`.
    fn simple(&self, name: Digest) -> Option<(NameId, Kind)> {
        let id = self.export.lookup(&name)?;
        let kind = self.export.kind(id)?;
        self.export.member(id).is_none().then_some((id, kind))
    }
    pub(super) fn axiom(&mut self, name: Digest) -> Result<Digest> {
        match self.simple(name) {
            Some((id, Kind::Axiom)) => self.statements.address(id).map_err(report),
            Some(_) => bail!("allowlist declaration is not an axiom"),
            None => bail!("unknown accepted axiom"),
        }
    }
    pub(super) fn theorem(&mut self, name: Digest) -> Result<h::AddrInfo> {
        ensure!(self.export.lookup(&name).is_some(), "unknown theorem");
        ensure!(
            matches!(self.simple(name), Some((_, Kind::Theorem))),
            "expected theorem"
        );
        self.interpreted(name)
    }

    pub(super) fn check_member_interface(
        &mut self,
        address: Hex,
        info: Hex,
        coordinates: &[u64],
    ) -> Result<()> {
        let export = self.export;
        for name in export.declared() {
            let Some(member) = export.member(name) else {
                continue;
            };
            if coordinates == member.fields()
                && self
                    .statements
                    .address(name)
                    .is_ok_and(|candidate| Hex::from(candidate) == address)
            {
                let expected = as_info(&self.preimages(name)?)?;
                if Hex::from(expected.info) == info {
                    return Ok(());
                }
                break;
            }
        }
        bail!(
            "requested inductive member interface mismatch: {}",
            address.to_address_string()
        )
    }

    pub(super) fn check_interface(
        &mut self,
        spelling: &str,
        address: Digest,
        info: Digest,
    ) -> Result<()> {
        self.match_preimages(spelling, address.into(), info.into())
            .map(|_| ())
    }
    pub(super) fn check_initial_interface(
        &mut self,
        spelling: &str,
        name: Digest,
        address: Hex,
        info: Hex,
        coordinates: Option<&[u64]>,
    ) -> Result<bool> {
        let export = self.export;
        let declared = export.lookup(&name);
        ensure!(
            export
                .hinted(spelling)
                .is_none_or(|names| declared.is_some_and(|name| names.contains(&name))),
            "initial declaration interface mismatch for {spelling:?}"
        );
        if let Some(name) = declared {
            let declaration = self.preimages(name).wrap_err_with(|| {
                format!("cannot derive initial declaration interface for {spelling:?}")
            })?;
            ensure!(
                interface(&declaration)? == (address, info),
                "initial declaration interface mismatch for {spelling:?}"
            );
            return Ok(true);
        }
        if let Some(coordinates) = coordinates {
            // The member address commits to the relative interface. Check it
            // independently when the ordinary info claims an unknown name.
            for candidate in export.declared() {
                let Some(member) = export.member(candidate) else {
                    continue;
                };
                ensure!(
                    coordinates != member.fields()
                        || !self
                            .statements
                            .address(candidate)
                            .is_ok_and(|d| d == address.digest()),
                    "initial declaration interface mismatch for {spelling:?}"
                );
            }
        }
        Ok(false)
    }

    fn match_preimages(&mut self, spelling: &str, address: Hex, info: Hex) -> Result<Declaration> {
        let names = self
            .export
            .hinted(spelling)
            .ok_or_else(|| eyre!("missing publication declaration {spelling:?}"))?;
        for &name in names {
            let result = self.preimages(name);
            if let Ok(decl) = result {
                if interface(&decl)? == (address, info) {
                    return Ok(decl);
                }
            }
        }
        bail!("publication declaration interface mismatch for {spelling:?}")
    }

    fn interpreted(&mut self, name: Digest) -> Result<h::AddrInfo> {
        let name = self.export.lookup(&name);
        as_info(&self.preimages(name.ok_or_eyre("unknown declaration name")?)?)
    }
    /// The preimages of both hashes of a declared name.
    fn preimages(&mut self, name: NameId) -> Result<Declaration> {
        let preimages = self.statements.preimages(name).map_err(report)?;
        Ok(preimages.map(|p| Preimage::new(p.tag, &p.fields, &p.payload)))
    }
}

fn as_info(decl: &Declaration) -> Result<h::AddrInfo> {
    let (a, i) = interface(decl)?;
    Ok(h::AddrInfo {
        address: a.digest(),
        info: i.digest(),
    })
}

/// Resolves display hints against both digests, sharing dependency hashes across a publication.
pub struct DeclarationIndex<'a>(Resolver<'a>);
impl<'a> DeclarationIndex<'a> {
    pub fn new(export: &'a Export) -> Self {
        Self(Resolver::new(export))
    }
    pub fn opening(&mut self, spelling: &str, address: Hex, info: Hex) -> Result<Declaration> {
        self.0.match_preimages(spelling, address, info)
    }
}

#[cfg(test)]
mod comparison {
    use super::*;
    use std::{fs::File, io::BufReader, path::Path};

    #[test]
    fn consumer_matches_plain_mutual_and_nested_interfaces() -> Result<()> {
        let inductives = include_bytes!("../../../tests/lean/InductiveAdmission.ndjson");
        let nested = include_bytes!("../../../tests/lean/NestedAdmission.ndjson");
        for (fixture, names) in [
            (
                inductives.as_slice(),
                &[
                    "Nat",
                    "Nat.succ",
                    "Nat.rec",
                    "LeftTree.rec",
                    "RightTree.branch",
                    "RightTree.rec",
                ][..],
            ),
            (
                nested.as_slice(),
                &[
                    "Rose",
                    "Rose.node",
                    "Rose.rec",
                    "Rose.rec_1",
                    "Layers.rec_2",
                    "LeftNested.rec",
                    "RightNested.rec",
                    "LeftNested.rec_2",
                ][..],
            ),
        ] {
            let mut importer = vlean_import::Import::new();
            importer.read(fixture)?;
            let export = Export::read(fixture)?;
            let mut index = DeclarationIndex::new(&export);
            for name in names {
                let expected = importer
                    .decls
                    .iter()
                    .find(|d| importer.name_string(d.name) == *name)
                    .unwrap();
                let got = index.hash(&name.parse()?)?;
                assert_eq!(got.address.digest(), expected.address, "{name}");
                assert_eq!(got.info.digest(), expected.info, "{name}");
            }
        }
        Ok(())
    }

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
        }
        Ok(())
    }
}
