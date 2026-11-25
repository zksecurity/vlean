//! Certificate intake limits, before K repacks store identifiers.
use crate::{
    schema::{catalog, FieldType, SchemaError},
    ArrayNode, Certificate, ExprNode, Field, LevelNode, SlotRole, Store,
};

/// Sparse input identifiers can exceed the range of a dense circuit index.
pub const ID_LIMIT: u64 = 1 << 30;
/// Ranks and numeric payloads retain their values in the 28-bit K profile.
pub const INTEGER_LIMIT: u32 = 1 << 28;

fn bounded(value: u64, limit: u64, reason: &str) -> Result<(), SchemaError> {
    if value >= limit {
        return Err(SchemaError(reason.into()));
    }
    Ok(())
}

fn id(value: u64) -> Result<(), SchemaError> {
    bounded(value, ID_LIMIT, "certificate identifier exceeds 30 bits")
}

fn natural(value: u64) -> Result<(), SchemaError> {
    bounded(
        value,
        INTEGER_LIMIT.into(),
        "certificate natural exceeds 28 bits",
    )
}

fn store<T>(rows: &Store<T>) -> Result<(), SchemaError> {
    for row in &rows.rows {
        id(row
            .id(rows.providers)
            .ok_or_else(|| SchemaError("invalid certificate row identifier".into()))?)?;
    }
    Ok(())
}

fn array(node: &ArrayNode) -> Result<(), SchemaError> {
    if let ArrayNode::Snoc { prefix, entry } = *node {
        id(prefix)?;
        id(entry)?;
    }
    Ok(())
}

impl Certificate {
    /// Shared by the public replay and trace entry points, including for in-memory certificates.
    pub fn validate_widths(&self) -> Result<(), SchemaError> {
        let s = &self.stores;
        store(&s.expressions)?;
        store(&s.levels)?;
        store(&s.expression_arrays)?;
        store(&s.level_arrays)?;
        store(&self.slots)?;
        for set in &s.axiom_sets {
            id(set.id)?;
        }
        for row in &s.expressions.rows {
            let e = &row.node;
            id(e.ax)?;
            for bound in [e.lbr, e.fvb, e.lpb] {
                natural(bound)?;
            }
            match &e.node {
                ExprNode::Bvar { index } => natural(*index)?,
                ExprNode::Fvar { level, ty } => {
                    natural(*level)?;
                    id(*ty)?;
                }
                ExprNode::Sort { level } => id(*level)?,
                ExprNode::Const { slot, levels } => {
                    id(*slot)?;
                    id(*levels)?;
                }
                ExprNode::App { function, argument } => {
                    id(*function)?;
                    id(*argument)?;
                }
                ExprNode::Lam { domain, body } | ExprNode::Pi { domain, body } => {
                    id(*domain)?;
                    id(*body)?;
                }
                ExprNode::Let { ty, value, body } => {
                    id(*ty)?;
                    id(*value)?;
                    id(*body)?;
                }
                ExprNode::Proj {
                    structure,
                    index,
                    target,
                } => {
                    id(*structure)?;
                    natural(*index)?;
                    id(*target)?;
                }
                ExprNode::Nat { digits } => natural(digits.len() as u64)?,
                ExprNode::Str { value } => natural(value.chars().count() as u64)?,
            }
        }
        for row in &s.levels.rows {
            natural(row.node.lpb)?;
            match row.node.node {
                LevelNode::Zero => (),
                LevelNode::Param { index } => natural(index)?,
                LevelNode::Succ { level } => id(level)?,
                LevelNode::Max { left, right } | LevelNode::Imax { left, right } => {
                    id(left)?;
                    id(right)?;
                }
            }
        }
        for row in &s.expression_arrays.rows {
            array(&row.node.node)?;
            for bound in [row.node.len, row.node.lbr, row.node.fvb] {
                natural(bound)?;
            }
        }
        for row in &s.level_arrays.rows {
            array(&row.node.node)?;
            natural(row.node.len)?;
            natural(row.node.lpb)?;
        }
        for row in &self.slots.rows {
            let slot = &row.node;
            natural(slot.name_components.len() as u64)?;
            for part in &slot.name_components {
                let length = match part {
                    crate::NameComponent::Str(s) => s.chars().count(),
                    crate::NameComponent::Num(n) => n.len(),
                };
                natural(length as u64)?;
            }
            natural(slot.u)?;
            id(slot.ty)?;
            if let Some(value) = slot.value {
                id(value)?;
            }
            id(slot.ax)?;
            if let SlotRole::Admitted { rank } = slot.role {
                bounded(rank, INTEGER_LIMIT.into(), "admission rank out of range")?;
            }
        }
        self.check_boundary_format()
            .map_err(|err| SchemaError(err.to_string()))?;
        if let Some(boundary) = &self.boundary {
            let mut openings = Vec::new();
            for entry in &boundary.imports {
                if let crate::ImportEntry::Judgment { opening, .. } = entry {
                    openings.push(opening);
                }
            }
            for entry in &boundary.exports {
                if let crate::ExportEntry::Judgment {
                    opening,
                    provider_rank,
                } = entry
                {
                    natural(*provider_rank)?;
                    openings.push(opening);
                }
            }
            for opening in openings {
                id(opening.left)?;
                id(opening.right)?;
                natural(opening.kl)?;
                natural(opening.kr)?;
            }
        }
        for import in self.declaration_imports() {
            id(import.slot)?;
            for value in import.info_fields.values() {
                if let Field::Integer(n) = value {
                    natural(*n)?;
                }
            }
        }
        for export in self.declaration_exports() {
            id(export)?;
        }
        for rule in &self.rules {
            if let Some(rank) = rule.rank {
                bounded(rank, INTEGER_LIMIT.into(), "conclusion rank out of range")?;
            }
            for (key, value) in &rule.fields {
                let Field::Integer(n) = *value else { continue };
                if n < INTEGER_LIMIT.into() {
                    continue;
                }
                // Only sparse references can exceed the narrower payload limit.
                let kind = catalog().rule(&rule.rule).and_then(|s| s.fields.get(key));
                if matches!(
                    kind,
                    Some(
                        FieldType::Expression
                            | FieldType::Level
                            | FieldType::ExpressionArray
                            | FieldType::LevelArray
                            | FieldType::Slot
                            | FieldType::AxiomSet
                    )
                ) {
                    id(n)?;
                } else {
                    natural(n)?;
                }
            }
        }
        Ok(())
    }
}
