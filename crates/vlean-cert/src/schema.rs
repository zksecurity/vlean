//! Shared field schemas from `docs/rule-fields.json`.
//!
//! Shape validation is opt-in, separate from the codecs. It checks field names,
//! wire types, and which ranks must be present. It does not check store references,
//! premise derivations, rank bounds/order, or the truth of any rule.
use crate::{
    fields::{known, Name},
    Field, Fields, RuleInstance, SlotKind,
};
use serde::Deserialize;
use std::{
    borrow::Cow,
    collections::{BTreeMap, HashMap},
    fmt,
    hash::{BuildHasherDefault, Hasher},
    sync::OnceLock,
};

/// A hasher for the fixed set of catalog names, not for untrusted keys in growing maps.
#[derive(Default)]
pub(crate) struct NameHasher(u64);
impl Hasher for NameHasher {
    #[inline]
    fn write(&mut self, bytes: &[u8]) {
        let mut mix = |word: u64| {
            self.0 = (self.0.rotate_left(5) ^ word).wrapping_mul(0x517c_c1b7_2722_0a95);
        };
        // Overlapping reads cover the tail without a variable-length copy.
        let n = bytes.len();
        if let Some(last) = bytes.last_chunk::<8>() {
            for chunk in bytes[..n - 1].as_chunks().0 {
                mix(u64::from_le_bytes(*chunk));
            }
            mix(u64::from_le_bytes(*last));
        } else if let (Some(first), Some(last)) = (bytes.first_chunk(), bytes.last_chunk()) {
            let [first, last] = [first, last].map(|half| u64::from(u32::from_le_bytes(*half)));
            mix(first << 32 | last);
        } else if n > 0 {
            let [first, middle, last] = [0, n / 2, n - 1].map(|i| u64::from(bytes[i]));
            mix(first << 16 | middle << 8 | last);
        }
        mix(n as u64);
    }
    #[inline]
    fn write_u8(&mut self, byte: u8) {
        self.0 ^= u64::from(byte);
    }
    #[inline]
    fn finish(&self) -> u64 {
        // Table indices use the low bits, which a multiplication mixes least.
        self.0 ^ (self.0 >> 32)
    }
}
pub(crate) type NameMap<V> = HashMap<&'static str, V, BuildHasherDefault<NameHasher>>;

pub(crate) const PREMISE_RANK_KEYS: [&str; 16] = [
    "premise_0_rank",
    "premise_1_rank",
    "premise_2_rank",
    "premise_3_rank",
    "premise_4_rank",
    "premise_5_rank",
    "premise_6_rank",
    "premise_7_rank",
    "premise_8_rank",
    "premise_9_rank",
    "premise_10_rank",
    "premise_11_rank",
    "premise_12_rank",
    "premise_13_rank",
    "premise_14_rank",
    "premise_15_rank",
];

/// The field holding the rank of the premise at this index.
pub fn premise_rank_key(index: usize) -> Cow<'static, str> {
    match PREMISE_RANK_KEYS.get(index) {
        Some(key) => Cow::Borrowed(key),
        None => Cow::Owned(format!("premise_{index}_rank")),
    }
}

/// Inverse of `premise_rank_key`; other spellings of an index are not rank fields.
pub fn premise_rank_index(key: &str) -> Option<usize> {
    let digits = key.strip_prefix("premise_")?.strip_suffix("_rank")?;
    let canonical =
        digits.bytes().all(|b| b.is_ascii_digit()) && (digits == "0" || !digits.starts_with('0'));
    canonical.then(|| digits.parse().ok()).flatten()
}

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
impl RuleSchema {
    /// The reference type to translate when renumbering a certificate. In a
    /// failed partial application the two output fields are literal zeros,
    /// even if slot zero and level array zero happen to exist.
    pub fn operand_type(&self, field: &str, fields: &Fields) -> Option<FieldType> {
        if self.rule == "np-apps-phapp-step" && fields.get("ok") == Some(&Field::Integer(1)) {
            match field {
                "c" => return Some(FieldType::Slot),
                "us" => return Some(FieldType::LevelArray),
                _ => {}
            }
        }
        self.fields.get(field).copied()
    }

    /// Natural fields that move with the unit's admission interval. The
    /// nested header has three prefixed forms. Elsewhere q can be a counter.
    /// The rule's own rank and premise ranks are separate from these fields.
    pub fn is_admission_rank(&self, field: &str) -> bool {
        self.fields.get(field) == Some(&FieldType::Natural)
            && (matches!(
                field,
                "first" | "last" | "ready" | "admission" | "hdr_q" | "h_q" | "hq"
            ) || (field == "q" && self.family.is_some() && self.fields.contains_key("nu")))
    }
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
        for schema in &catalog.rules {
            // `Shape` tells premise ranks from base fields by name.
            assert!(
                !schema.fields.keys().any(|key| key.starts_with("premise_")),
                "base field of {} is named like a premise rank",
                schema.rule
            );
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

/// When a row must carry the rank of a premise.
enum Presence {
    Always,
    Unequal(&'static Name, &'static Name),
    /// On flag 1, and also on 0 when there is an alternative fact.
    Flag(&'static Name, bool),
}

/// A built-in rule's field contract over shared names.
struct Shape {
    schema: &'static RuleSchema,
    /// In name order.
    base: Box<[(&'static Name, FieldType)]>,
    premises: Box<[Presence]>,
}

impl Shape {
    fn new(schema: &'static RuleSchema) -> Self {
        let name = |text: &str| known(text).expect("schema field has a shared name");
        assert!(schema.premises.len() <= PREMISE_RANK_KEYS.len());
        Self {
            schema,
            base: schema.fields.iter().map(|(k, ty)| (name(k), *ty)).collect(),
            premises: schema
                .premises
                .iter()
                .map(|p| match (&p.optional_equal, &p.present_if) {
                    (Some([a, b]), _) => Presence::Unequal(name(a), name(b)),
                    (None, Some(flag)) => Presence::Flag(name(flag), p.otherwise.is_some()),
                    (None, None) => Presence::Always,
                })
                .collect(),
        }
    }

    /// Whether the row meets the contract, by one walk over both ordered field lists.
    fn matches(&self, instance: &RuleInstance) -> bool {
        if self.schema.ranked != instance.rank.is_some() {
            return false;
        }
        let mut base = self.base.iter();
        let mut next = base.next();
        let mut present = 0u32;
        for (key, value) in instance.fields.names() {
            let Some(key) = key else { return false };
            match (next, key.premise) {
                (Some((name, ty)), _) if std::ptr::eq(*name, key) => {
                    if !ty.accepts(value) {
                        return false;
                    }
                    next = base.next();
                }
                (_, Some(i))
                    if (i as usize) < self.premises.len() && matches!(value, Field::Integer(_)) =>
                {
                    present |= 1 << i;
                }
                _ => return false,
            }
        }
        let fields = &instance.fields;
        next.is_none()
            && self.premises.iter().enumerate().all(|(i, presence)| {
                let required = match presence {
                    Presence::Always => true,
                    Presence::Unequal(a, b) => fields.known(a) != fields.known(b),
                    Presence::Flag(flag, alternative) => match fields.known(flag) {
                        Some(Field::Integer(1)) => true,
                        Some(Field::Integer(0)) => *alternative,
                        _ => return false,
                    },
                };
                required == (present >> i & 1 == 1)
            })
    }
}

/// The shape of a rule of the built-in catalog.
fn builtin_shape(rule: &str) -> Option<&'static Shape> {
    static SHAPES: OnceLock<NameMap<Shape>> = OnceLock::new();
    SHAPES
        .get_or_init(|| {
            let rules = &catalog().rules;
            rules
                .iter()
                .map(|schema| (schema.rule.as_str(), Shape::new(schema)))
                .collect()
        })
        .get(rule)
}

impl Catalog {
    fn is_builtin(&self) -> bool {
        CATALOG.get().is_some_and(|c| std::ptr::eq(c, self))
    }
    pub fn rule(&self, name: &str) -> Option<&RuleSchema> {
        // The built-in catalog is immutable and checks name uniqueness on load.
        // Deserialized catalogs may be edited and keep first-match semantics.
        if self.is_builtin() {
            return builtin_shape(name).map(|shape| shape.schema);
        }
        self.rules.iter().find(|s| s.rule == name)
    }
    pub fn import(&self, kind: &SlotKind) -> Option<&ImportSchema> {
        self.imports.iter().find(|s| &s.kind == kind)
    }
    /// Check the field contract only. Success is not kernel acceptance.
    pub fn validate_rule_shape(&self, instance: &RuleInstance) -> Result<(), SchemaError> {
        if self.is_builtin()
            && builtin_shape(&instance.rule).is_some_and(|shape| shape.matches(instance))
        {
            return Ok(());
        }
        let schema = self
            .rule(&instance.rule)
            .ok_or_else(|| SchemaError(format!("unknown rule {}", instance.rule)))?;
        Self::explain_rule_shape(instance, schema)
    }
    /// The same contract field by field, naming the first violation.
    fn explain_rule_shape(instance: &RuleInstance, schema: &RuleSchema) -> Result<(), SchemaError> {
        if schema.ranked != instance.rank.is_some() {
            return Err(SchemaError(format!(
                "wrong conclusion rank presence for {}",
                instance.rule
            )));
        }
        check_base(&instance.fields, &schema.fields)?;
        let mut expected = schema.fields.len();
        for (index, premise) in schema.premises.iter().enumerate() {
            let key = premise_rank_key(index);
            let required = premise.selected_fact(&instance.fields)?.is_some();
            match (required, instance.fields.get(key.as_ref())) {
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

#[cfg(test)]
mod shape_tests {
    use super::*;

    /// The walk decides every row; the explanation must agree on each of them.
    fn agree(row: &RuleInstance, schema: &RuleSchema) -> bool {
        let explained = Catalog::explain_rule_shape(row, schema);
        let shape = builtin_shape(&schema.rule).unwrap();
        assert_eq!(shape.matches(row), explained.is_ok(), "{row:?}");
        assert_eq!(catalog().validate_rule_shape(row), explained);
        explained.is_ok()
    }

    #[test]
    fn registry_distinguishes_local_references_from_literal_zeros_and_counters() {
        let c = catalog();
        let step = c.rule("np-apps-phapp-step").unwrap();
        for (field, kind) in [("c", FieldType::Slot), ("us", FieldType::LevelArray)] {
            let fields = |ok| Fields::from([("ok".into(), Field::Integer(ok))]);
            assert_eq!(
                step.operand_type(field, &fields(0)),
                Some(FieldType::Natural)
            );
            assert_eq!(step.operand_type(field, &fields(1)), Some(kind));
        }
        for (name, field) in [
            ("admission-span", "last"),
            ("adm-family", "ready"),
            ("inductive-interfaces", "admission"),
            ("np-view-all-nil", "first"),
            ("np-header-hdr", "q"),
            ("np-recursor-rule-eq", "h_q"),
            ("np-walk-holes-step", "hq"),
        ] {
            assert!(c.rule(name).unwrap().is_admission_rank(field));
        }
        for name in [
            "np-iota-minors-hit",
            "np-classes-crih-nil",
            "red-nat-shift-left",
        ] {
            assert!(!c.rule(name).unwrap().is_admission_rank("q"));
        }
    }

    #[test]
    fn premise_rank_keys_round_trip_and_reject_other_spellings() {
        for index in 0..200 {
            let key = premise_rank_key(index);
            assert_eq!(key, format!("premise_{index}_rank"));
            assert_eq!(premise_rank_index(&key), Some(index));
        }
        for key in [
            "premise__rank",
            "premise_rank",
            "premise_00_rank",
            "premise_01_rank",
            "premise_+1_rank",
            "premise_-1_rank",
            "premise_1_ranks",
            "premise_99999999999999999999999_rank",
            "xpremise_1_rank",
        ] {
            assert_eq!(premise_rank_index(key), None, "{key}");
        }
    }

    #[test]
    fn the_walk_agrees_with_the_explanation_on_mutated_rows() {
        let wrong = |field: &Field| match field {
            Field::Integer(_) => Field::Digest([0; 8]),
            _ => Field::Integer(0),
        };
        for schema in &catalog().rules {
            // Guards differ, coincide, or hold a value outside the Boolean range.
            for guard in 0..4u64 {
                let mut row = RuleInstance {
                    rule: schema.rule.clone(),
                    fields: Fields::new(),
                    rank: schema.ranked.then_some(1),
                };
                for (i, (name, ty)) in schema.fields.iter().enumerate() {
                    let value = match ty {
                        FieldType::Digest => Field::Digest([0; 8]),
                        FieldType::Digests => Field::Digests(vec![]),
                        _ if guard == 3 => Field::Integer(i as u64 + 2),
                        _ => Field::Integer(guard),
                    };
                    row.fields.insert(name.clone(), value);
                }
                for (i, premise) in schema.premises.iter().enumerate() {
                    if matches!(premise.selected_fact(&row.fields), Ok(Some(_))) {
                        row.fields
                            .insert(premise_rank_key(i).into_owned(), Field::Integer(0));
                    }
                }
                let flags = schema.premises.iter().any(|p| p.present_if.is_some());
                assert_eq!(agree(&row, schema), guard < 2 || !flags, "{}", schema.rule);

                let mut unranked = row.clone();
                unranked.rank = if schema.ranked { None } else { Some(1) };
                agree(&unranked, schema);
                let premises = (0..=schema.premises.len()).map(|i| premise_rank_key(i).into());
                let others = [
                    "",
                    "typo",
                    "premise_00_rank",
                    "premise_15_rank",
                    "premise_40_rank",
                    "zzz",
                ]
                .map(String::from);
                for key in schema.fields.keys().cloned().chain(premises).chain(others) {
                    let mut changed = row.clone();
                    match changed.fields.remove(&key) {
                        Some(value) => {
                            agree(&changed, schema);
                            changed.fields.insert(key, wrong(&value));
                        }
                        None => {
                            changed.fields.insert(key.clone(), Field::Digest([0; 8]));
                            agree(&changed, schema);
                            changed.fields.insert(key, Field::Integer(0));
                        }
                    }
                    agree(&changed, schema);
                }
            }
        }
    }
}
