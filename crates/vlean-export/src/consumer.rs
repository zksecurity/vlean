//! Consumer-side reading of an export: the validated tables, structural names and the one
//! statement resolver. The verifier and `vlean-address` both work from this module, so a
//! declaration has the same address in both.
//!
//! Statement addresses are independent of proof terms. The tables keep theorem proofs for
//! the verifier, which follows them itself.
//!
//! This module is support code for those two crates. Its API can change in any release;
//! applications use `vlean-address`.
mod address;
mod error;
mod name;
mod resolver;
mod terms;

pub use crate::validation::EXPORT_FORMAT;
pub use address::address_parameters;
pub use error::{Error, ErrorKind};
pub use name::{dotted, parse_name, spell, NameError};
pub use resolver::{Preimage, Resolver};
pub use vlean_hash::inductive::Member;

use crate::{DeclRecord, ExprRecord, InductiveDecl, LevelRecord, NameNode, Record};
use error::Result;
use rustc_hash::FxHashMap;
use std::{collections::HashMap, io::BufRead};
use vlean_hash::{self as h, Digest, NamePart};

/// The row of a name in one export. Intake admits each structural name once, so within an
/// export this identifies the name.
pub type NameId = u32;

#[derive(Clone, Copy)]
enum Decl {
    Simple(usize),
    Member(usize, Member),
}
impl Decl {
    fn index(self) -> usize {
        match self {
            Decl::Simple(i) | Decl::Member(i, _) => i,
        }
    }
}

struct NameRow {
    digest: Digest,
    prefix: NameId,
    part: Option<NamePart>,
}

/// One declaration row: a declaration outside inductive blocks, or a whole block.
pub struct Row {
    record: DeclRecord,
    line: usize,
    proof_omitted: bool,
}
impl Row {
    pub fn record(&self) -> &DeclRecord {
        &self.record
    }
    /// One-based input line.
    pub fn line(&self) -> usize {
        self.line
    }
    /// A theorem without its proof. The record then repeats the type as the value.
    pub fn proof_omitted(&self) -> bool {
        self.proof_omitted
    }
}

/// What a name declares.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Kind {
    Axiom,
    Definition,
    Theorem,
    Opaque,
    Inductive,
    Constructor,
    Recursor,
    Quotient,
}

/// The validated rows of an export. Every reference points to an earlier row.
pub struct Export {
    names: FxHashMap<NameId, NameRow>,
    levels: FxHashMap<u32, LevelRecord>,
    expressions: FxHashMap<u32, ExprRecord>,
    rows: Vec<Row>,
    bound: FxHashMap<NameId, Decl>,
    declared: HashMap<Digest, NameId>,
    hints: HashMap<String, Vec<NameId>>,
}

/// Decode a row and tell whether it is a theorem without its proof.
fn parse_row(line: &str) -> eyre::Result<(Record, bool)> {
    let error = match crate::parse_line(line) {
        Ok(record) => return Ok((record, false)),
        Err(error) => error,
    };
    // A statement-only export can omit the existential theorem witness. Intake
    // checks the record with its type in that position; the resolver keeps the
    // witness absent, so the theorem's axioms stay unknown.
    match crate::parse_record(line) {
        Ok(("thm", mut row)) if row["thm"].get("value").is_none() => {
            row["thm"]["value"] = row["thm"]["type"].clone();
            Ok((Record::from_row(&row)?, true))
        }
        _ => Err(error),
    }
}

/// A row that does not decode.
fn syntax(error: eyre::Report) -> Error {
    let Some(json) = error.downcast_ref::<serde_json::Error>() else {
        return Error::new(ErrorKind::Syntax, format!("{error:#}"));
    };
    // Nested export objects are decoded from their own text, so a cause
    // can carry an inner position; the column is the one in this line.
    let detail = json.to_string();
    let cause = detail
        .split_once(" at line ")
        .map_or(detail.as_str(), |(s, _)| s);
    let error = Error::new(ErrorKind::Syntax, cause);
    if json.line() == 0 {
        error
    } else {
        error.at_column(json.column())
    }
}

/// A row that decodes but does not fit the rows before it.
fn rejected(cause: crate::validation::Rejection) -> Error {
    use crate::validation::Rejection;
    let kind = match cause {
        Rejection::Format(_) => ErrorKind::Format,
        Rejection::Lean => ErrorKind::Lean,
        Rejection::Invalid(_) => ErrorKind::Invalid,
    };
    Error::new(kind, cause.message())
}

impl Export {
    /// Read and validate a whole export. Nothing is hashed except names.
    pub fn read(reader: impl BufRead) -> Result<Self> {
        let mut s = Self {
            names: FxHashMap::default(),
            levels: FxHashMap::default(),
            expressions: FxHashMap::default(),
            rows: Vec::new(),
            bound: FxHashMap::default(),
            declared: HashMap::new(),
            hints: HashMap::new(),
        };
        s.names.insert(
            0,
            NameRow {
                digest: h::name_anon(),
                prefix: 0,
                part: None,
            },
        );
        let mut validation = crate::Validation::default();
        for (line_num, line) in reader.lines().enumerate() {
            let line = line.map_err(|e| Error::io(e).on_line(line_num + 1))?;
            if line.trim().is_empty() {
                continue;
            }
            s.intake(&mut validation, &line, line_num + 1)
                .map_err(|e| e.on_line(line_num + 1))?;
        }
        validation
            .finish()
            .map_err(|message| Error::new(ErrorKind::Format, message))?;
        let mut declared: Vec<_> = s.bound.keys().copied().collect();
        declared.sort_unstable();
        for id in declared {
            s.hints.entry(s.hint(id)).or_default().push(id);
        }
        Ok(s)
    }

    fn intake(
        &mut self,
        validation: &mut crate::Validation,
        text: &str,
        line: usize,
    ) -> Result<()> {
        let (record, proof_omitted) = parse_row(text).map_err(syntax)?;
        if let Record::Meta(meta) = &record {
            let version = &meta["format"]["version"];
            if version != EXPORT_FORMAT {
                return Err(Error::new(
                    ErrorKind::Format,
                    format!("expected export format {EXPORT_FORMAT}, found {version}"),
                ));
            }
        }
        let recursors = validation.observe_checked(&record).map_err(rejected)?;
        match record {
            Record::Meta(_) => {}
            Record::Name(id, node) => {
                let (prefix, digest, part) = match node {
                    NameNode::Str(prefix, part) => (
                        prefix,
                        h::name_str(&self.name(prefix)?, &part)?,
                        NamePart::Str(part),
                    ),
                    NameNode::Num(prefix, part) => (
                        prefix,
                        h::name_num(&self.name(prefix)?, &part)?,
                        NamePart::Num(part),
                    ),
                    NameNode::Anon => return Err(Error::invalid("bad name")),
                };
                let part = Some(part);
                self.names.insert(
                    id,
                    NameRow {
                        digest,
                        prefix,
                        part,
                    },
                );
            }
            Record::Level(id, level) => {
                self.levels.insert(id, level);
            }
            Record::Expr(id, expr) => {
                self.expressions.insert(id, expr);
            }
            Record::Decl(record) => {
                self.declare(&record, recursors)?;
                self.rows.push(Row {
                    record: *record,
                    line,
                    proof_omitted,
                });
            }
        }
        Ok(())
    }

    /// Bind the names of the next declaration.
    fn declare(&mut self, record: &DeclRecord, recursors: Vec<usize>) -> Result<()> {
        let index = self.rows.len();
        let name = match record {
            DeclRecord::Axiom(d) => d.name,
            DeclRecord::Def(d) => d.name,
            DeclRecord::Thm(d) => d.name,
            DeclRecord::Opaque(d) => d.name,
            DeclRecord::Quot(d) => d.name,
            DeclRecord::Inductive(block) => {
                let mut bind = |name, role, i, j| {
                    let (i, j) = (i as u64, j as u64);
                    self.bind(name, Decl::Member(index, Member { role, i, j }))
                };
                for (i, t) in block.types.iter().enumerate() {
                    bind(t.name, h::role::INDUCTIVE, i, 0)?;
                    for (j, &c) in t.ctors.iter().enumerate() {
                        bind(c, h::role::CONSTRUCTOR, i, j)?;
                    }
                }
                for (r, i) in block.recs.iter().zip(recursors) {
                    bind(r.name, h::role::RECURSOR, i, 0)?;
                }
                return Ok(());
            }
        };
        self.bind(name, Decl::Simple(index))
    }
    fn bind(&mut self, name: NameId, decl: Decl) -> Result<()> {
        let digest = self.name(name)?;
        if self.declared.insert(digest, name).is_some() || self.bound.insert(name, decl).is_some() {
            return Err(Error::invalid("duplicate declaration name"));
        }
        Ok(())
    }

    /// The Lean release of the export. Intake accepts exactly one.
    pub fn lean_version(&self) -> &'static str {
        h::LEAN_VERSION
    }

    /// The digest of a name row.
    pub fn name(&self, id: NameId) -> Result<Digest> {
        self.names
            .get(&id)
            .map(|row| row.digest)
            .ok_or_else(|| Error::invalid(format!("unknown name index {id}")))
    }
    /// The components of a name row, outermost first.
    pub fn parts(&self, mut id: NameId) -> Vec<NamePart> {
        let mut parts = Vec::new();
        while let Some(NameRow {
            prefix,
            part: Some(part),
            ..
        }) = self.names.get(&id)
        {
            parts.push(part.clone());
            id = *prefix;
        }
        parts.reverse();
        parts
    }
    /// The dotted spelling of a name row, which distinct names can share.
    pub fn hint(&self, id: NameId) -> String {
        dotted(&self.parts(id))
    }

    /// The row of a declared name.
    pub fn lookup(&self, name: &Digest) -> Option<NameId> {
        self.declared.get(name).copied()
    }
    /// The declared names with this dotted spelling, in row order.
    pub fn hinted(&self, hint: &str) -> Option<&[NameId]> {
        self.hints.get(hint).map(Vec::as_slice)
    }
    pub fn is_declared(&self, id: NameId) -> bool {
        self.bound.contains_key(&id)
    }
    /// The declared names in export order. The members of a block come in canonical order:
    /// by role, then by type and constructor position.
    pub fn declared(&self) -> impl Iterator<Item = NameId> + '_ {
        self.rows.iter().flat_map(|row| match &row.record {
            DeclRecord::Axiom(d) => vec![d.name],
            DeclRecord::Def(d) => vec![d.name],
            DeclRecord::Thm(d) => vec![d.name],
            DeclRecord::Opaque(d) => vec![d.name],
            DeclRecord::Quot(d) => vec![d.name],
            DeclRecord::Inductive(block) => {
                let mut members: Vec<_> = block
                    .member_names()
                    .filter_map(|name| Some((self.member(name)?, name)))
                    .collect();
                members.sort_unstable();
                members.into_iter().map(|(_, name)| name).collect()
            }
        })
    }

    /// The index of the row that declares a name.
    pub fn row_index(&self, id: NameId) -> Option<usize> {
        self.bound.get(&id).map(|decl| decl.index())
    }
    pub fn row(&self, index: usize) -> &Row {
        &self.rows[index]
    }
    /// The position of a name in its inductive block.
    pub fn member(&self, id: NameId) -> Option<Member> {
        match *self.bound.get(&id)? {
            Decl::Member(_, member) => Some(member),
            Decl::Simple(_) => None,
        }
    }
    pub fn kind(&self, id: NameId) -> Option<Kind> {
        Some(match *self.bound.get(&id)? {
            Decl::Member(_, member) => match member.role {
                h::role::INDUCTIVE => Kind::Inductive,
                h::role::CONSTRUCTOR => Kind::Constructor,
                _ => Kind::Recursor,
            },
            Decl::Simple(i) => match &self.rows[i].record {
                DeclRecord::Axiom(_) => Kind::Axiom,
                DeclRecord::Def(_) => Kind::Definition,
                DeclRecord::Thm(_) => Kind::Theorem,
                DeclRecord::Opaque(_) => Kind::Opaque,
                DeclRecord::Quot(_) => Kind::Quotient,
                DeclRecord::Inductive(_) => return None,
            },
        })
    }

    /// The constants in the types and constructors of a block, except the types themselves.
    pub fn block_constants(&self, block: &InductiveDecl) -> Result<Vec<NameId>> {
        let roots = block.types.iter().map(|t| t.ty);
        let roots = roots.chain(block.ctors.iter().map(|c| c.ty));
        let mut found = self.constants(roots, &block.types[0].level_params)?;
        found.retain(|n| block.types.iter().all(|t| t.name != *n));
        Ok(found)
    }
}

const _: () = {
    const fn shared<T: Send + Sync>() {}
    shared::<Export>()
};
