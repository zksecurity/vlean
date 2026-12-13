//! Shared field schemas from `docs/rule-fields.json`.
//!
//! Shape validation is opt-in, separate from the codecs. It checks field names,
//! wire types, and which ranks must be present. It does not check store references,
//! premise derivations, rank bounds/order, or the truth of any rule.
use crate::{Field, Fields, RuleInstance, SlotKind};
use serde::Deserialize;
use std::{collections::BTreeMap, fmt, sync::OnceLock};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum FieldType {
    Expression,
    Level,
    ExpressionArray,
    LevelArray,
    Slot,
    AxiomSet,
    Natural,
    Digest,
    Digests,
}
impl FieldType {
    fn accepts(self, field: &Field) -> bool {
        match self {
            Self::Digest => matches!(field, Field::Digest(_)),
            Self::Digests => matches!(field, Field::Digests(_)),
            _ => matches!(field, Field::Integer(_)),
        }
    }
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Premise {
    /// Display notation only, not a rule language or an executable expression.
    pub fact: String,
    /// Omit this premise exactly when these two base fields have equal ids.
    pub optional_equal: Option<[String; 2]>,
    /// Select this fact when the Boolean base field is 1.
    #[serde(default)]
    pub present_if: Option<String>,
    /// Alternative fact at the same rank when the flag is 0. Absent means skip.
    pub otherwise: Option<String>,
}
impl Premise {
    /// Select the ranked fact read by a row, or skip the lookup.
    pub fn selected_fact(&self, fields: &Fields) -> Result<Option<&str>, SchemaError> {
        if let Some([a, b]) = &self.optional_equal {
            let value = |key: &str| {
                fields
                    .get(key)
                    .ok_or_else(|| SchemaError(format!("missing schema guard field {key}")))
            };
            return Ok((value(a)? != value(b)?).then_some(self.fact.as_str()));
        }
        match &self.present_if {
            None => Ok(Some(&self.fact)),
            Some(flag) => match fields.get(flag) {
                Some(Field::Integer(1)) => Ok(Some(&self.fact)),
                Some(Field::Integer(0)) => Ok(self.otherwise.as_deref()),
                _ => Err(SchemaError(format!("invalid schema flag field {flag}"))),
            },
        }
    }
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RuleSchema {
    pub rule: String,
    pub fields: BTreeMap<String, FieldType>,
    pub ranked: bool,
    /// The reference checker can replay this rule before a circuit implementation exists.
    #[serde(default)]
    pub reference_only: bool,
    pub conclusion: String,
    /// Only rank-bearing premises; index fixes the `premise_{index}_rank` key.
    pub premises: Vec<Premise>,
    /// The nested public certificate family whose fragment declares this rule, if any.
    #[serde(skip)]
    pub family: Option<&'static str>,
}
#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ImportSchema {
    pub kind: SlotKind,
    pub fields: BTreeMap<String, FieldType>,
}
#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Catalog {
    pub rules: Vec<RuleSchema>,
    pub imports: Vec<ImportSchema>,
    pub judgments: Vec<JudgmentSchema>,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct JudgmentSchema {
    pub kind: crate::JudgmentKind,
    pub code: u64,
    pub operand: FieldType,
    pub offsets: bool,
}

/// The rule families of the nested public certificate, in group and catalog order. Each family
/// declares its rules in its own fragment, `docs/nested-public/<family>.json`, so that families
/// are added to without editing a shared file. Every rule name in a fragment starts with `np-`.
pub const NESTED_PUBLIC_FAMILIES: &[&str] = &[
    "shift",
    "apps",
    "occur",
    "tele",
    "level",
    "header",
    "view",
    "infer",
    "compare",
    "walk",
    "classes",
    "generator",
    "select",
    "apart",
    "recursor",
    "iota",
    "tables",
    "seal",
];

macro_rules! nested_public_fragments {
    ($($family:literal),* $(,)?) => {
        &[$(($family, include_str!(concat!("../../../docs/nested-public/", $family, ".json")))),*]
    };
}

/// The catalog fragment of each nested public family, in `NESTED_PUBLIC_FAMILIES` order.
const NESTED_PUBLIC_FRAGMENTS: &[(&str, &str)] = nested_public_fragments!(
    "shift",
    "apps",
    "occur",
    "tele",
    "level",
    "header",
    "view",
    "infer",
    "compare",
    "walk",
    "classes",
    "generator",
    "select",
    "apart",
    "recursor",
    "iota",
    "tables",
    "seal",
);

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Fragment {
    rules: Vec<RuleSchema>,
}

static CATALOG: OnceLock<Catalog> = OnceLock::new();

pub fn catalog() -> &'static Catalog {
    CATALOG.get_or_init(|| {
        let mut catalog: Catalog =
            serde_json::from_str(include_str!("../../../docs/rule-fields.json"))
                .expect("built-in certificate schema must parse");
        assert!(
            NESTED_PUBLIC_FRAGMENTS
                .iter()
                .map(|(family, _)| family)
                .eq(NESTED_PUBLIC_FAMILIES),
            "nested public fragments must follow the family list"
        );
        for &(family, text) in NESTED_PUBLIC_FRAGMENTS {
            let fragment: Fragment = serde_json::from_str(text)
                .unwrap_or_else(|e| panic!("nested public fragment {family} must parse: {e}"));
            for mut schema in fragment.rules {
                assert!(
                    schema.rule.starts_with("np-"),
                    "nested public rule {} must start with np-",
                    schema.rule
                );
                schema.family = Some(family);
                catalog.rules.push(schema);
            }
        }
        let mut names: Vec<_> = catalog.rules.iter().map(|s| s.rule.as_str()).collect();
        names.sort_unstable();
        if let Some(pair) = names.windows(2).find(|pair| pair[0] == pair[1]) {
            panic!("duplicate catalog rule {}", pair[0]);
        }
        catalog
    })
}

/// The rules of one nested public family, in fragment order.
pub fn nested_public_rules(family: &str) -> impl Iterator<Item = &'static RuleSchema> + '_ {
    catalog()
        .rules
        .iter()
        .filter(move |schema| schema.family == Some(family))
}

/// Admissions whose members all become available at a single rank.
pub fn is_point_admission(rule: &str) -> bool {
    matches!(
        rule,
        "adm-axiom"
            | "adm-def"
            | "adm-thm"
            | "adm-opaque"
            | "adm-quot-type"
            | "adm-quot-mk"
            | "adm-quot-lift"
            | "adm-quot-ind"
    )
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SchemaError(pub String);
impl fmt::Display for SchemaError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}
impl std::error::Error for SchemaError {}

fn check_base(fields: &Fields, schema: &BTreeMap<String, FieldType>) -> Result<(), SchemaError> {
    for (key, ty) in schema {
        match fields.get(key) {
            None => return Err(SchemaError(format!("missing field {key}"))),
            Some(value) if !ty.accepts(value) => {
                return Err(SchemaError(format!("wrong wire type for field {key}")))
            }
            Some(_) => (),
        }
    }
    Ok(())
}

impl Catalog {
    pub fn rule(&self, name: &str) -> Option<&RuleSchema> {
        // The built-in catalog is immutable and checks name uniqueness on load.
        // Deserialized catalogs may be edited and keep first-match semantics.
        if let Some(builtin) = CATALOG.get().filter(|c| std::ptr::eq(*c, self)) {
            static RULES: OnceLock<std::collections::HashMap<&str, &RuleSchema>> = OnceLock::new();
            return RULES
                .get_or_init(|| builtin.rules.iter().map(|r| (r.rule.as_str(), r)).collect())
                .get(name)
                .copied();
        }
        self.rules.iter().find(|s| s.rule == name)
    }
    pub fn import(&self, kind: &SlotKind) -> Option<&ImportSchema> {
        self.imports.iter().find(|s| &s.kind == kind)
    }
    /// Check the field contract only. Success is not kernel acceptance.
    pub fn validate_rule_shape(&self, instance: &RuleInstance) -> Result<(), SchemaError> {
        let schema = self
            .rule(&instance.rule)
            .ok_or_else(|| SchemaError(format!("unknown rule {}", instance.rule)))?;
        if schema.ranked != instance.rank.is_some() {
            return Err(SchemaError(format!(
                "wrong conclusion rank presence for {}",
                instance.rule
            )));
        }
        check_base(&instance.fields, &schema.fields)?;
        let mut expected = schema.fields.len();
        for (index, premise) in schema.premises.iter().enumerate() {
            let key = format!("premise_{index}_rank");
            let required = premise.selected_fact(&instance.fields)?.is_some();
            match (required, instance.fields.get(&key)) {
                (true, Some(Field::Integer(_))) => expected += 1,
                (true, Some(_)) => {
                    return Err(SchemaError(format!("wrong wire type for field {key}")))
                }
                (true, None) => return Err(SchemaError(format!("missing field {key}"))),
                (false, Some(_)) => {
                    return Err(SchemaError(format!(
                        "unexpected skipped-premise field {key}"
                    )))
                }
                (false, None) => (),
            }
        }
        if instance.fields.len() != expected {
            return Err(SchemaError(format!("extra fields for {}", instance.rule)));
        }
        Ok(())
    }
    /// Opening shape only, including the ordered recursor payload.
    pub fn validate_import_shape(
        &self,
        kind: &SlotKind,
        import: &crate::Import,
    ) -> Result<(), SchemaError> {
        self.validate_import_fields(kind, &import.info_fields)?;
        if *kind == SlotKind::Recursor {
            if import.info_fields.get("num_rules")
                != Some(&Field::Integer(import.recursor_rules.len() as u64))
            {
                return Err(SchemaError("recursor rule count mismatch".into()));
            }
        } else if !import.recursor_rules.is_empty() {
            return Err(SchemaError("unexpected recursor rule payload".into()));
        }
        for flag in ["is_rec", "k"] {
            if matches!(import.info_fields.get(flag), Some(Field::Integer(n)) if *n > 1) {
                return Err(SchemaError(format!("non-Boolean {flag}")));
            }
        }
        if *kind != SlotKind::Definition && import.bind_value {
            return Err(SchemaError(
                "only definitions provide imported values".into(),
            ));
        }
        Ok(())
    }
    /// Check only the opened info's fields. Binding flags, hash equality, and `u`
    /// agreement with the slot are obligations of the reference checker/circuit.
    pub fn validate_import_fields(
        &self,
        kind: &SlotKind,
        fields: &Fields,
    ) -> Result<(), SchemaError> {
        let schema = self
            .import(kind)
            .ok_or_else(|| SchemaError(format!("unknown import kind {kind:?}")))?;
        check_base(fields, &schema.fields)?;
        if fields.len() != schema.fields.len() {
            return Err(SchemaError(format!("extra info fields for {kind:?}")));
        }
        Ok(())
    }
}

#[cfg(test)]
mod rule_index_tests {
    use super::*;

    #[test]
    fn only_the_builtin_catalog_uses_the_index() {
        for rule in &catalog().rules {
            assert!(std::ptr::eq(catalog().rule(&rule.rule).unwrap(), rule));
        }
        let mut other: Catalog =
            serde_json::from_str(include_str!("../../../docs/rule-fields.json")).unwrap();
        let name = std::mem::take(&mut other.rules[0].rule);
        assert!(other.rule(&name).is_none());
        assert!(catalog().rule(&name).is_some());
        assert!(catalog().rule("").is_none());
    }
}
