use rustc_hash::{FxHashMap, FxHashSet};
use vlean_cert::{
    Certificate, ExportEntry, Id, Import, ImportEntry, Judgment, JudgmentKind, Slot, SlotKind,
    SlotRole,
};
use vlean_hash as hash;

use crate::digest::{declaration_hash, Digests};
use crate::ranked::Facts;
use crate::{
    canonical, catalog, digest_field, number, require, CheckedBatch, CheckedOpening, Core, Error,
    Result, Stores,
};

pub(crate) struct Boundary {
    pub addresses: FxHashMap<Id, hash::Digest>,
}

impl Boundary {
    pub fn new(cert: &Certificate, stores: &Stores<'_>) -> Result<Self> {
        if let Some(boundary) = &cert.boundary {
            let has_judgment = boundary
                .imports
                .iter()
                .any(|e| matches!(e, ImportEntry::Judgment { .. }))
                || boundary
                    .exports
                    .iter()
                    .any(|e| matches!(e, ExportEntry::Judgment { .. }));
            let admits_block_member = || {
                stores.slots.iter().any(|(_, slot)| {
                    slot.role.admission_rank().is_some()
                        && matches!(
                            slot.kind,
                            SlotKind::Inductive | SlotKind::Constructor | SlotKind::Recursor
                        )
                })
            };
            require(
                !(has_judgment
                    && (admits_block_member()
                        || cert.rules.iter().any(|r| {
                            matches!(r.rule.as_str(), "adm-family-block" | "adm-nested-block")
                        }))),
                "judgment boundary in an inductive block admission",
            )?;
        }
        let mut addresses = FxHashMap::default();
        for import in cert.declaration_imports() {
            require(
                stores.slots.get(import.slot)?.role == SlotRole::Imported,
                "import row names a non-imported slot",
            )?;
            require(
                addresses
                    .insert(import.slot, canonical(import.address)?)
                    .is_none(),
                "duplicate import opening for slot",
            )?;
        }
        let mut public_names = FxHashSet::default();
        for (id, slot) in stores.slots.iter() {
            require(
                slot.role.is_private() || public_names.insert(canonical(slot.name)?),
                "duplicate public slot name",
            )?;
            if slot.role == SlotRole::Imported {
                require(
                    addresses.contains_key(&id),
                    "imported slot lacks a boundary opening",
                )?;
            }
        }
        let mut exports = FxHashSet::default();
        for id in cert.declaration_exports() {
            require(
                matches!(stores.slots.get(id)?.role, SlotRole::Admitted { .. }),
                "export row names a non-admitted slot",
            )?;
            require(exports.insert(id), "duplicate export slot")?;
        }
        Ok(Self { addresses })
    }

    pub fn bind_imports(
        &self,
        cert: &Certificate,
        stores: &Stores<'_>,
        hashes: &mut Digests<'_>,
        facts: &mut Facts,
    ) -> Result<Vec<(Core, CheckedOpening)>> {
        for import in cert.declaration_imports() {
            let slot = stores.slots.get(import.slot)?;
            check_import(import, slot, stores, hashes, facts)
                .map_err(|error| Error(format!("import slot {}: {error}", import.slot)))?;
        }
        let mut judgment_imports = Vec::new();
        if let Some(boundary) = &cert.boundary {
            for entry in &boundary.imports {
                if let ImportEntry::Judgment { opening, core } = entry {
                    let computed = judgment_core(opening, 0, stores, hashes, facts)?;
                    require(
                        computed.0.digest() == canonical(*core)?,
                        "judgment import core mismatch",
                    )?;
                    facts.import_judgment(opening);
                    judgment_imports.push(computed);
                }
            }
        }
        Ok(judgment_imports)
    }

    pub fn finish(
        &self,
        cert: &Certificate,
        stores: &Stores<'_>,
        hashes: &mut Digests<'_>,
        facts: &Facts,
        judgment_imports: Vec<(Core, CheckedOpening)>,
    ) -> Result<CheckedBatch> {
        for (id, slot) in stores.slots.iter() {
            if let Some(rank) = slot.role.admission_rank() {
                if slot.role.is_private() {
                    require(
                        hash::reserved::nat_primitive_class(&hashes.address(stores, id)?) == 0,
                        "Nat primitive slots must be public",
                    )?;
                }
                if let Some(expected) = hash::reserved::reserved_address(&canonical(slot.name)?) {
                    require(
                        !slot.role.is_private(),
                        "reserved kernel slot must be public",
                    )?;
                    require(
                        hashes.address(stores, id)? == expected,
                        "reserved kernel name at another address",
                    )?;
                }
                require(
                    slot.kind != vlean_cert::SlotKind::Inductive
                        || !slot.name_components.is_empty(),
                    "anonymous inductive name",
                )?;
                require(
                    slot.kind != vlean_cert::SlotKind::Inductive
                        || !vlean_cert::name_has_macro_scopes(&slot.name_components)
                        || matches!(
                            stores.expressions.get(slot.ty)?.node,
                            vlean_cert::ExprNode::Sort { .. }
                        ),
                    "macro-scoped inductive name",
                )?;
                let mut name = hash::name_anon();
                for part in &slot.name_components {
                    name = match part {
                        vlean_cert::NameComponent::Str(s) => hash::name_str(&name, s)?,
                        vlean_cert::NameComponent::Num(n) => hash::name_num(&name, n)?,
                    };
                }
                require(
                    hash::to_u32s(&name) == slot.name,
                    "invalid admitted name opening",
                )?;
                require(
                    !matches!(slot.name_components.first(), Some(vlean_cert::NameComponent::Str(s)) if s == "_nested"),
                    "admitted declaration uses the reserved _nested prefix",
                )?;
                require(
                    facts.admitted(id, rank),
                    "admitted slot lacks a valid admission row",
                )?;
            }
        }
        let imported = |i: &Import| {
            (
                Core {
                    address: i.address,
                    info: i.info,
                    axioms: i.axioms,
                },
                CheckedOpening::Declaration { slot: i.slot },
            )
        };
        let declaration_export = |hashes: &mut Digests<'_>, id| -> Result<_> {
            Ok((
                declaration_core(stores, hashes, id)?,
                CheckedOpening::Declaration { slot: id },
            ))
        };
        let (imports, import_openings): (Vec<_>, Vec<_>);
        let mut export_entries = Vec::new();
        if let Some(boundary) = &cert.boundary {
            let mut judgments = judgment_imports.into_iter();
            (imports, import_openings) = boundary
                .imports
                .iter()
                .map(|entry| match entry {
                    ImportEntry::Declaration(i) => imported(i),
                    ImportEntry::Judgment { .. } => {
                        judgments.next().expect("bound import occurrence")
                    }
                })
                .unzip();
            for entry in &boundary.exports {
                export_entries.push(match entry {
                    ExportEntry::Declaration(id) => declaration_export(hashes, *id)?,
                    ExportEntry::Judgment {
                        opening,
                        provider_rank,
                    } => {
                        let computed =
                            judgment_core(opening, *provider_rank, stores, hashes, facts)?;
                        facts.derived_judgment(opening, *provider_rank)?;
                        computed
                    }
                });
            }
        } else {
            (imports, import_openings) = cert.imports.iter().map(imported).unzip();
            for &id in &cert.exports {
                export_entries.push(declaration_export(hashes, id)?);
            }
        }
        let (exports, export_openings): (Vec<_>, Vec<_>) = export_entries.into_iter().unzip();
        let import_cores: Vec<_> = imports.iter().map(Core::digest).collect();
        let cores: Vec<_> = exports.iter().map(Core::digest).collect();
        Ok(CheckedBatch {
            imports,
            import_openings,
            import_chain: hash::to_u32s(&hash::import_fold(&import_cores)?),
            exports,
            export_openings,
            export_root: hash::to_u32s(&hash::export_tree(&cores)),
        })
    }
}

impl Core {
    pub fn digest(&self) -> hash::Digest {
        hash::core(
            &hash::from_u32s(self.address),
            &hash::from_u32s(self.info),
            &hash::from_u32s(self.axioms),
        )
    }
}
fn declaration_core(stores: &Stores<'_>, hashes: &mut Digests<'_>, id: Id) -> Result<Core> {
    let declaration = hashes.declaration(stores, id)?;
    Ok(Core {
        address: hash::to_u32s(&declaration.address),
        info: hash::to_u32s(&declaration.info),
        axioms: stores.axioms.get(stores.slots.get(id)?.ax)?.digest,
    })
}

fn judgment_core(
    j: &Judgment,
    rank: u64,
    stores: &Stores<'_>,
    hashes: &mut Digests<'_>,
    facts: &Facts,
) -> Result<(Core, CheckedOpening)> {
    let (left, right) = if j.kind == JudgmentKind::LvlLeq {
        (
            hashes.level(stores, j.left)?,
            hashes.level(stores, j.right)?,
        )
    } else {
        require(
            j.kl == 0 && j.kr == 0,
            "expression judgment has nonzero offsets",
        )?;
        let left = hashes.judgment_operand(stores, j.left, rank, facts)?;
        let right = hashes.judgment_operand(stores, j.right, rank, facts)?;
        (left, right)
    };
    let ai = hash::judgment(j.kind as u64, j.kl, j.kr, &left, &right)?;
    Ok((
        Core {
            address: hash::to_u32s(&ai.address),
            info: hash::to_u32s(&ai.info),
            axioms: hash::to_u32s(&hash::axiom_set(&[])?),
        },
        CheckedOpening::Judgment {
            opening: *j,
            left_digest: hash::to_u32s(&left),
            right_digest: hash::to_u32s(&right),
        },
    ))
}

fn check_import(
    import: &Import,
    slot: &Slot,
    stores: &Stores<'_>,
    hashes: &mut Digests<'_>,
    facts: &mut Facts,
) -> Result<()> {
    catalog().validate_import_shape(&slot.kind, import)?;
    let info = canonical(import.info)?;
    let axioms = canonical(import.axioms)?;
    require(
        axioms == canonical(stores.axioms.get(slot.ax)?.digest)?,
        "import axiom-set digest mismatch",
    )?;
    let n = |name| number(&import.info_fields, name);
    require(n("u") == slot.u, "import universe count mismatch")?;
    let ty = digest_field(&import.info_fields, "type")?;
    let value = if slot.kind == SlotKind::Definition {
        Some(digest_field(&import.info_fields, "value")?)
    } else {
        None
    };
    let name = canonical(slot.name)?;
    if let Some(expected) = hash::reserved::reserved_address(&name) {
        require(
            canonical(import.address)? == expected,
            "reserved kernel name at another address",
        )?;
    }
    let computed = match slot.kind {
        SlotKind::Axiom | SlotKind::Definition | SlotKind::Theorem => {
            let computed = declaration_hash(&slot.kind, slot.u, name, ty, value)?;
            require(
                computed.address == canonical(import.address)?,
                "import address mismatch",
            )?;
            computed.info
        }
        SlotKind::Opaque => hash::hash_tagged(hash::tag::INFO_OPAQUE, &[slot.u], &[name, ty])?,
        SlotKind::Inductive => hash::inductive_info(
            &name,
            slot.u,
            n("num_params"),
            n("num_indices"),
            n("num_ctors"),
            n("is_rec") != 0,
            &ty,
        )?,
        SlotKind::Constructor => {
            hash::constructor_info(&name, slot.u, n("num_params"), n("num_fields"), &ty)?
        }
        ref kind @ (SlotKind::Quot | SlotKind::QuotMk | SlotKind::QuotLift | SlotKind::QuotInd) => {
            let member = &hash::quotient::package().members[kind.quotient_index().unwrap()];
            require(
                canonical(import.address)? == member.hashes.address
                    && slot.u == member.universes
                    && ty == member.ty
                    && canonical(slot.name)? == member.name
                    && axioms == hash::axiom_set(&[])?,
                "quotient import template mismatch",
            )?;
            member.hashes.info
        }
        SlotKind::Recursor => {
            let mut payload = vec![name, ty];
            for &rule in &import.recursor_rules {
                payload.push(canonical(rule)?);
            }
            hash::hash_tagged(
                hash::tag::INFO_REC,
                &[
                    slot.u,
                    n("num_params"),
                    n("num_indices"),
                    n("num_motives"),
                    n("num_minors"),
                    n("k"),
                    n("num_rules"),
                ],
                &payload,
            )?
        }
    };
    require(computed == info, "import info digest mismatch")?;
    match slot.kind {
        SlotKind::Inductive => facts.inductive(
            import.slot,
            [
                n("num_params"),
                n("num_indices"),
                n("num_ctors"),
                n("is_rec"),
            ],
            0,
        ),
        SlotKind::Constructor => {
            facts.constructor(import.slot, n("num_params"), n("num_fields"), 0)
        }
        _ => (),
    }
    if slot.kind == SlotKind::Recursor {
        facts.recursor(
            import.slot,
            n("num_params") + n("num_motives") + n("num_minors"),
            n("num_indices"),
            0,
        );
        if n("k") == 1 {
            facts.rec_k(import.slot, n("num_params"), 0);
        }
        for (j, &item) in import.recursor_rules.iter().enumerate() {
            facts.rec_item(import.slot, j as u64, canonical(item)?);
        }
    }
    if import.bind_type {
        require(
            hashes.expr(stores, slot.ty)? == ty,
            "import type digest mismatch",
        )?;
        facts.import_type(import.slot, slot.u, slot.ty);
    }
    if import.bind_value {
        let id = slot
            .value
            .ok_or_else(|| Error("import value binding lacks an expression".into()))?;
        require(
            Some(hashes.expr(stores, id)?) == value,
            "import value digest mismatch",
        )?;
        facts.import_value(import.slot, id);
    }
    Ok(())
}
