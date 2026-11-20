use rustc_hash::{FxHashMap, FxHashSet};
use vlean_cert::{Certificate, Id, Import, Slot, SlotKind, SlotRole};
use vlean_hash as hash;

use crate::digest::{declaration_hash, Digests};
use crate::ranked::Facts;
use crate::{
    canonical, catalog, digest_field, number, require, CheckedBatch, Core, Error, Result, Stores,
};

pub(crate) struct Boundary {
    pub addresses: FxHashMap<Id, hash::Digest>,
}

impl Boundary {
    pub fn new(cert: &Certificate, stores: &Stores<'_>) -> Result<Self> {
        let mut addresses = FxHashMap::default();
        for import in &cert.imports {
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
        for (id, slot) in stores.slots.iter() {
            if slot.role == SlotRole::Imported {
                require(
                    addresses.contains_key(&id),
                    "imported slot lacks a boundary opening",
                )?;
            }
        }
        let mut exports = FxHashSet::default();
        for &id in &cert.exports {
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
    ) -> Result<()> {
        for import in &cert.imports {
            let slot = stores.slots.get(import.slot)?;
            check_import(import, slot, stores, hashes, facts)
                .map_err(|error| Error(format!("import slot {}: {error}", import.slot)))?;
        }
        Ok(())
    }

    pub fn finish(
        &self,
        cert: &Certificate,
        stores: &Stores<'_>,
        hashes: &mut Digests<'_>,
        facts: &Facts,
    ) -> Result<CheckedBatch> {
        for (id, slot) in stores.slots.iter() {
            if let SlotRole::Admitted { rank } = slot.role {
                require(
                    facts.admitted(id, rank),
                    "admitted slot lacks a valid admission row",
                )?;
            }
        }
        let mut import_cores = Vec::with_capacity(cert.imports.len());
        let mut imports = Vec::new();
        for import in &cert.imports {
            let core = hash::core(
                &self.addresses[&import.slot],
                &canonical(import.info)?,
                &canonical(import.axioms)?,
            );
            import_cores.push(core);
            imports.push(Core {
                address: import.address,
                info: import.info,
                axioms: import.axioms,
            });
        }
        let mut exports = Vec::new();
        let mut cores = Vec::new();
        for &id in &cert.exports {
            let declaration = hashes.declaration(stores, id)?;
            let axioms = canonical(stores.axioms.get(stores.slots.get(id)?.ax)?.digest)?;
            cores.push(hash::core(&declaration.address, &declaration.info, &axioms));
            exports.push(Core {
                address: hash::to_u32s(&declaration.address),
                info: hash::to_u32s(&declaration.info),
                axioms: hash::to_u32s(&axioms),
            });
        }
        Ok(CheckedBatch {
            imports,
            import_chain: hash::to_u32s(&hash::import_fold(&import_cores)?),
            exports,
            export_root: hash::to_u32s(&hash::export_tree(&cores)),
        })
    }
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
    let computed = match slot.kind {
        SlotKind::Axiom | SlotKind::Definition | SlotKind::Theorem => {
            let computed = declaration_hash(&slot.kind, slot.u, canonical(slot.name)?, ty, value)?;
            require(
                computed.address == canonical(import.address)?,
                "import address mismatch",
            )?;
            computed.info
        }
        SlotKind::Opaque => hash::hash_tagged(hash::tag::INFO_OPAQUE, &[slot.u], &[ty])?,
        SlotKind::Inductive => hash::inductive_info(
            slot.u,
            n("num_params"),
            n("num_indices"),
            n("num_ctors"),
            n("is_rec") != 0,
            &ty,
        )?,
        SlotKind::Constructor => {
            hash::constructor_info(slot.u, n("num_params"), n("num_fields"), &ty)?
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
            let mut payload = vec![ty];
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
