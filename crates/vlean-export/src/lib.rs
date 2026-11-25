//! Shared lean4export record format and intake checks.
use serde::Deserialize;
mod json;
mod validation;
pub use validation::Validation;
#[derive(Clone, Deserialize, Default)]
#[serde(default)]
pub struct Line {
    #[serde(rename = "in")]
    pub in_: Option<u32>,
    pub str: Option<StrPart>,
    pub num: Option<NumPart>,
    pub il: Option<u32>,
    pub succ: Option<u32>,
    pub max: Option<[u32; 2]>,
    pub imax: Option<[u32; 2]>,
    pub param: Option<u32>,
    pub ie: Option<u32>,
    pub bvar: Option<u64>,
    pub sort: Option<u32>,
    #[serde(rename = "const")]
    pub const_: Option<ConstPart>,
    pub app: Option<AppPart>,
    pub lam: Option<BinderPart>,
    #[serde(rename = "forallE")]
    pub forall_e: Option<BinderPart>,
    #[serde(rename = "letE")]
    pub let_e: Option<LetPart>,
    pub proj: Option<ProjPart>,
    #[serde(rename = "natVal")]
    pub nat_val: Option<String>,
    #[serde(rename = "strVal")]
    pub str_val: Option<String>,
    pub mdata: Option<MDataPart>,
    pub axiom: Option<AxiomDecl>,
    pub def: Option<DefDecl>,
    pub thm: Option<ThmDecl>,
    pub opaque: Option<OpaqueDecl>,
    pub quot: Option<QuotDecl>,
    pub inductive: Option<InductiveDecl>,
    pub meta: Option<serde_json::Value>,
}

#[derive(Clone, Deserialize)]
pub struct StrPart {
    pub pre: u32,
    pub str: String,
}
#[derive(Clone, Deserialize)]
pub struct NumPart {
    pub pre: u32,
    pub i: serde_json::Number,
}
#[derive(Clone, Deserialize)]
pub struct ConstPart {
    pub name: u32,
    pub us: Vec<u32>,
}
#[derive(Clone, Deserialize)]
pub struct AppPart {
    #[serde(rename = "fn")]
    pub f: u32,
    pub arg: u32,
}
#[derive(Clone, Deserialize)]
pub struct BinderPart {
    #[serde(rename = "type")]
    pub ty: u32,
    pub body: u32,
}
#[derive(Clone, Deserialize)]
pub struct LetPart {
    #[serde(default)]
    pub nondep: bool,
    #[serde(rename = "type")]
    pub ty: u32,
    pub value: u32,
    pub body: u32,
}
#[derive(Clone, Deserialize)]
pub struct ProjPart {
    #[serde(rename = "typeName")]
    pub type_name: u32,
    pub idx: u64,
    #[serde(rename = "struct")]
    pub e: u32,
}
#[derive(Clone, Deserialize)]
pub struct MDataPart {
    pub expr: u32,
}
#[derive(Clone, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct AxiomDecl {
    pub name: u32,
    pub level_params: Vec<u32>,
    #[serde(rename = "type")]
    pub ty: u32,
    pub is_unsafe: bool,
}
/// `reducibility_hints`
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Hints {
    Opaque,
    Abbrev,
    Regular(u32),
}

fn parse_hints<'de, D: serde::Deserializer<'de>>(de: D) -> std::result::Result<Hints, D::Error> {
    let value = Value::deserialize(de)?;
    match &value {
        Value::String(s) if s == "opaque" => Ok(Hints::Opaque),
        Value::String(s) if s == "abbrev" => Ok(Hints::Abbrev),
        Value::Object(fields) if fields.len() == 1 => fields
            .get("regular")
            .and_then(Value::as_u64)
            .and_then(|n| u32::try_from(n).ok())
            .map(Hints::Regular)
            .ok_or_else(|| serde::de::Error::custom("invalid reducibility hint")),
        _ => Err(serde::de::Error::custom("invalid reducibility hint")),
    }
}

#[derive(Clone, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct DefDecl {
    pub name: u32,
    pub level_params: Vec<u32>,
    #[serde(rename = "type")]
    pub ty: u32,
    pub value: u32,
    pub safety: String,
    #[serde(deserialize_with = "parse_hints")]
    pub hints: Hints,
}
#[derive(Clone, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct ThmDecl {
    pub name: u32,
    pub level_params: Vec<u32>,
    #[serde(rename = "type")]
    pub ty: u32,
    pub value: u32,
}
#[derive(Clone, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct OpaqueDecl {
    pub name: u32,
    pub level_params: Vec<u32>,
    #[serde(rename = "type")]
    pub ty: u32,
    pub value: u32,
    pub is_unsafe: bool,
}
#[derive(Clone, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct QuotDecl {
    pub name: u32,
    pub level_params: Vec<u32>,
    #[serde(rename = "type")]
    pub ty: u32,
    pub kind: String,
}
#[derive(Clone, Deserialize)]
pub struct InductiveDecl {
    pub types: Vec<IndVal>,
    pub ctors: Vec<CtorVal>,
    pub recs: Vec<RecVal>,
}
#[derive(Clone, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct IndVal {
    pub name: u32,
    pub level_params: Vec<u32>,
    #[serde(rename = "type")]
    pub ty: u32,
    pub num_params: u64,
    pub num_indices: u64,
    pub all: Vec<u32>,
    pub ctors: Vec<u32>,
    pub num_nested: u64,
    pub is_rec: bool,
    pub is_unsafe: bool,
}
#[derive(Clone, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct CtorVal {
    pub level_params: Vec<u32>,
    pub is_unsafe: bool,
    pub name: u32,
    #[serde(rename = "type")]
    pub ty: u32,
    pub induct: u32,
    pub cidx: u64,
    pub num_params: u64,
    pub num_fields: u64,
}
#[derive(Clone, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct RecVal {
    pub is_unsafe: bool,
    pub name: u32,
    pub level_params: Vec<u32>,
    #[serde(rename = "type")]
    pub ty: u32,
    pub num_params: u64,
    pub num_indices: u64,
    pub num_motives: u64,
    pub num_minors: u64,
    pub rules: Vec<RuleVal>,
    pub k: bool,
    pub all: Vec<u32>,
}
#[derive(Clone, Deserialize)]
pub struct RuleVal {
    pub ctor: u32,
    pub nfields: u64,
    pub rhs: u32,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum NameNode {
    Anon,
    Str(u32, String),
    Num(u32, String),
}

use eyre::{ensure, OptionExt, Result};
use serde_json::Value;
pub fn variant<'a>(v: &'a Value, names: &[&'static str]) -> Result<(&'static str, &'a Value)> {
    let mut present = names.iter().filter_map(|&n| v.get(n).map(|x| (n, x)));
    let first = present.next().ok_or_eyre("unknown export record")?;
    ensure!(present.next().is_none(), "ambiguous export record");
    Ok(first)
}

// Check declaration and term objects. Exporter metadata, mdata payloads and
// reducibility hints do not enter the kernel statement encoding.
fn fields(kind: &str, obj: &Value) -> Result<()> {
    let allowed = match kind {
        "str" => "pre str",
        "num" => "pre i",
        "app" => "fn arg",
        "const" => "name us",
        "lam" | "forallE" => "name binderInfo type body",
        "letE" => "name type value body nondep",
        "proj" => "typeName idx struct",
        "axiom" => "name type levelParams isUnsafe",
        "thm" => "name type levelParams value all",
        "def" => "name type levelParams value all hints safety",
        "opaque" => "name type levelParams value all isUnsafe",
        "quot" => "name type levelParams kind",
        "inductive" => "types ctors recs",
        "types" => "name type levelParams numParams numIndices all ctors numNested isRec isUnsafe isReflexive",
        "ctors" => "name type levelParams numParams numFields cidx induct isUnsafe",
        "recs" => "name type levelParams numParams numIndices numMotives numMinors rules k isUnsafe all",
        "rules" => "ctor nfields rhs",
        _ => return Ok(()),
    };
    let obj = obj.as_object().ok_or_eyre("expected export object")?;
    for key in obj.keys() {
        ensure!(
            allowed.split_ascii_whitespace().any(|f| key == f),
            "unexpected {kind} field {key}"
        );
    }
    if matches!(kind, "inductive" | "recs") {
        for field in ["types", "ctors", "recs", "rules"] {
            if let Some(rows) = obj.get(field) {
                for row in rows.as_array().ok_or_eyre("expected array")? {
                    fields(field, row)?;
                }
            }
        }
    }
    Ok(())
}

fn canonical_nat(text: &str) -> bool {
    text == "0"
        || (!text.is_empty() && !text.starts_with('0') && text.bytes().all(|b| b.is_ascii_digit()))
}

// Check number tokens before typed deserialization can normalize their spelling.
// Every numeric token in the record schema denotes a natural.
fn check_numbers(value: &Value) -> Result<()> {
    match value {
        Value::Number(n) => ensure!(canonical_nat(n.as_str()), "invalid natural number"),
        Value::Array(items) => {
            for item in items {
                check_numbers(item)?;
            }
        }
        Value::Object(fields) => {
            for child in fields.values() {
                check_numbers(child)?;
            }
        }
        _ => {}
    }
    Ok(())
}

pub fn parse_record(text: &str) -> Result<(&'static str, Value)> {
    let row = json::parse(text)?;
    let (key, _) = variant(
        &row,
        &[
            "meta",
            "in",
            "il",
            "ie",
            "axiom",
            "def",
            "thm",
            "opaque",
            "quot",
            "inductive",
        ],
    )?;

    let field_count = if matches!(key, "in" | "il" | "ie") {
        2
    } else {
        1
    };
    ensure!(
        row.as_object().is_some_and(|o| o.len() == field_count),
        "unexpected export row fields"
    );
    for (kind, obj) in row.as_object().unwrap() {
        fields(kind, obj)?;
        match kind.as_str() {
            "meta" => continue,
            "mdata" => check_numbers(&obj["expr"])?,
            // Preserve the diagnostic for malformed hints.
            "def" => {
                for (field, value) in obj.as_object().unwrap() {
                    if field == "hints" {
                        check_numbers(value)
                            .map_err(|_| eyre::eyre!("invalid reducibility hint"))?;
                    } else {
                        check_numbers(value)?;
                    }
                }
            }
            _ => check_numbers(obj)?,
        }
        // These optional fields are erased by Line, but still have schema types.
        if matches!(kind.as_str(), "lam" | "forallE" | "letE") {
            if let Some(name) = obj.get("name") {
                ensure!(
                    name.as_u64()
                        .and_then(|id| u32::try_from(id).ok())
                        .is_some(),
                    "invalid binder name"
                );
            }
        }
        if matches!(kind.as_str(), "def" | "thm" | "opaque") {
            if let Some(all) = obj.get("all") {
                ensure!(
                    all.as_array().is_some_and(|ids| ids
                        .iter()
                        .all(|id| id.as_u64().and_then(|id| u32::try_from(id).ok()).is_some())),
                    "invalid declaration name array"
                );
            }
        }
        if kind == "num" {
            ensure!(obj["i"].is_number(), "invalid numeric name");
        }
    }

    match key {
        "in" => {
            variant(&row, &["str", "num"])?;
        }
        "il" => {
            variant(&row, &["param", "succ", "max", "imax"])?;
        }
        "ie" => {
            variant(
                &row,
                &[
                    "app", "bvar", "sort", "const", "lam", "forallE", "letE", "proj", "natVal",
                    "strVal", "mdata",
                ],
            )?;
        }
        _ => {}
    }
    ensure!(
        !row.as_object().unwrap().values().any(Value::is_null),
        "null export field"
    );
    Ok((key, row))
}

pub fn parse_line(text: &str) -> Result<Line> {
    Ok(serde_json::from_value(parse_record(text)?.1)?)
}
