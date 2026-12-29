//! Shared lean4export record format and intake checks.
use serde::Deserialize;
mod compact;
mod json;
mod stream;
mod validation;
pub use stream::{stream, Batch, Batches, RecordError};
pub use validation::Validation;

/// One export row. The verifier and the importer read the same rows.
#[derive(Clone, Debug, PartialEq)]
pub enum Record {
    Meta(Box<serde_json::Value>),
    Name(u32, NameNode),
    Level(u32, LevelRecord),
    Expr(u32, ExprRecord),
    Decl(Box<DeclRecord>),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LevelRecord {
    Succ(u32),
    Max(u32, u32),
    IMax(u32, u32),
    Param(u32),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ExprRecord {
    BVar(u64),
    Sort(u32),
    /// Name and universe arguments.
    Const(u32, Box<[u32]>),
    App(u32, u32),
    Lam(u32, u32),
    Pi(u32, u32),
    Let {
        ty: u32,
        value: u32,
        body: u32,
        nondep: bool,
    },
    /// Structure name, field index and term.
    Proj(u32, u64, u32),
    Nat(Box<str>),
    Str(Box<str>),
    MData(u32),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DeclRecord {
    Axiom(AxiomDecl),
    Def(DefDecl),
    Thm(ThmDecl),
    Opaque(OpaqueDecl),
    Quot(QuotDecl),
    Inductive(InductiveDecl),
}

const _: () = assert!(std::mem::size_of::<Record>() <= 40);

impl Record {
    /// Decode a row returned by `parse_record`.
    pub fn from_row(row: &serde_json::Value) -> Result<Self> {
        Line::deserialize(row)?.record()
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Deserialize)]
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

#[derive(Clone, Debug, PartialEq, Eq, Deserialize)]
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
#[derive(Clone, Debug, PartialEq, Eq, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct ThmDecl {
    pub name: u32,
    pub level_params: Vec<u32>,
    #[serde(rename = "type")]
    pub ty: u32,
    /// Absent if the export leaves the proof out.
    pub value: Option<u32>,
    /// The axioms of a theorem whose proof is left out. Only the prover's own copy of an export
    /// has this field, after it found the theorem in the initial tree.
    pub axioms: Option<Vec<u32>>,
}
#[derive(Clone, Debug, PartialEq, Eq, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct OpaqueDecl {
    pub name: u32,
    pub level_params: Vec<u32>,
    #[serde(rename = "type")]
    pub ty: u32,
    pub value: u32,
    pub is_unsafe: bool,
}
#[derive(Clone, Debug, PartialEq, Eq, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct QuotDecl {
    pub name: u32,
    pub level_params: Vec<u32>,
    #[serde(rename = "type")]
    pub ty: u32,
    pub kind: String,
}
#[derive(Clone, Debug, PartialEq, Eq, Deserialize)]
pub struct InductiveDecl {
    pub types: Vec<IndVal>,
    pub ctors: Vec<CtorVal>,
    pub recs: Vec<RecVal>,
}
#[derive(Clone, Debug, PartialEq, Eq, Deserialize)]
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
#[derive(Clone, Debug, PartialEq, Eq, Deserialize)]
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
#[derive(Clone, Debug, PartialEq, Eq, Deserialize)]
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
#[derive(Clone, Debug, PartialEq, Eq, Deserialize)]
pub struct RuleVal {
    pub ctor: u32,
    pub nfields: u64,
    pub rhs: u32,
}

#[derive(Deserialize, Default)]
#[serde(default)]
struct Line {
    #[serde(rename = "in")]
    in_: Option<u32>,
    str: Option<StrPart>,
    num: Option<NumPart>,
    il: Option<u32>,
    succ: Option<u32>,
    max: Option<[u32; 2]>,
    imax: Option<[u32; 2]>,
    param: Option<u32>,
    ie: Option<u32>,
    bvar: Option<u64>,
    sort: Option<u32>,
    #[serde(rename = "const")]
    const_: Option<ConstPart>,
    app: Option<AppPart>,
    lam: Option<BinderPart>,
    #[serde(rename = "forallE")]
    forall_e: Option<BinderPart>,
    #[serde(rename = "letE")]
    let_e: Option<LetPart>,
    proj: Option<ProjPart>,
    #[serde(rename = "natVal")]
    nat_val: Option<String>,
    #[serde(rename = "strVal")]
    str_val: Option<String>,
    mdata: Option<MDataPart>,
    axiom: Option<AxiomDecl>,
    def: Option<DefDecl>,
    thm: Option<ThmDecl>,
    opaque: Option<OpaqueDecl>,
    quot: Option<QuotDecl>,
    inductive: Option<InductiveDecl>,
    meta: Option<serde_json::Value>,
}

#[derive(Deserialize)]
struct StrPart {
    pre: u32,
    str: String,
}
#[derive(Deserialize)]
struct NumPart {
    pre: u32,
    i: serde_json::Number,
}
#[derive(Deserialize)]
struct ConstPart {
    name: u32,
    us: Vec<u32>,
}
#[derive(Deserialize)]
struct AppPart {
    #[serde(rename = "fn")]
    f: u32,
    arg: u32,
}
#[derive(Deserialize)]
struct BinderPart {
    #[serde(rename = "type")]
    ty: u32,
    body: u32,
}
#[derive(Deserialize)]
struct LetPart {
    #[serde(default)]
    nondep: bool,
    #[serde(rename = "type")]
    ty: u32,
    value: u32,
    body: u32,
}
#[derive(Deserialize)]
struct ProjPart {
    #[serde(rename = "typeName")]
    type_name: u32,
    idx: u64,
    #[serde(rename = "struct")]
    e: u32,
}
#[derive(Deserialize)]
struct MDataPart {
    expr: u32,
}

impl Line {
    fn record(self) -> Result<Record> {
        let l = self;
        Ok(if let Some(meta) = l.meta {
            Record::Meta(Box::new(meta))
        } else if let Some(id) = l.in_ {
            let node = if let Some(s) = l.str {
                NameNode::Str(s.pre, s.str)
            } else {
                let n = l.num.ok_or_eyre("bad name")?;
                NameNode::Num(n.pre, n.i.to_string())
            };
            Record::Name(id, node)
        } else if let Some(id) = l.il {
            let node = if let Some(x) = l.succ {
                LevelRecord::Succ(x)
            } else if let Some([a, b]) = l.max {
                LevelRecord::Max(a, b)
            } else if let Some([a, b]) = l.imax {
                LevelRecord::IMax(a, b)
            } else {
                LevelRecord::Param(l.param.ok_or_eyre("bad level")?)
            };
            Record::Level(id, node)
        } else if let Some(id) = l.ie {
            let node = if let Some(x) = l.bvar {
                ExprRecord::BVar(x)
            } else if let Some(x) = l.sort {
                ExprRecord::Sort(x)
            } else if let Some(c) = l.const_ {
                ExprRecord::Const(c.name, c.us.into())
            } else if let Some(a) = l.app {
                ExprRecord::App(a.f, a.arg)
            } else if let Some(b) = l.lam {
                ExprRecord::Lam(b.ty, b.body)
            } else if let Some(b) = l.forall_e {
                ExprRecord::Pi(b.ty, b.body)
            } else if let Some(b) = l.let_e {
                ExprRecord::Let {
                    ty: b.ty,
                    value: b.value,
                    body: b.body,
                    nondep: b.nondep,
                }
            } else if let Some(p) = l.proj {
                ExprRecord::Proj(p.type_name, p.idx, p.e)
            } else if let Some(n) = l.nat_val {
                ExprRecord::Nat(n.into())
            } else if let Some(s) = l.str_val {
                ExprRecord::Str(s.into())
            } else {
                ExprRecord::MData(l.mdata.ok_or_eyre("bad expression")?.expr)
            };
            Record::Expr(id, node)
        } else {
            Record::Decl(Box::new(if let Some(d) = l.axiom {
                DeclRecord::Axiom(d)
            } else if let Some(d) = l.def {
                DeclRecord::Def(d)
            } else if let Some(d) = l.thm {
                DeclRecord::Thm(d)
            } else if let Some(d) = l.opaque {
                DeclRecord::Opaque(d)
            } else if let Some(d) = l.quot {
                DeclRecord::Quot(d)
            } else {
                DeclRecord::Inductive(l.inductive.ok_or_eyre("unknown export record")?)
            }))
        })
    }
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
        "thm" => "name type levelParams value all axioms",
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
        if kind == "thm" {
            ensure!(
                !["value", "axioms"]
                    .iter()
                    .any(|&f| obj[f].is_null() && obj.get(f).is_some()),
                "null export field"
            );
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

/// Decode one row. The compact spelling lean4export prints is read directly. Every other
/// spelling, and every row with an error, goes through the JSON reader.
pub fn parse_line(text: &str) -> Result<Record> {
    match compact::parse(text) {
        Some(record) => Ok(record),
        None => parse_line_json(text),
    }
}

fn parse_line_json(text: &str) -> Result<Record> {
    Record::from_row(&parse_record(text)?.1)
}
