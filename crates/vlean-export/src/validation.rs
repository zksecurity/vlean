//! Validate stream references and declaration records before readers erase export fields.
use crate::{DeclRecord, ExprRecord, LevelRecord, NameNode, Record};
use std::collections::{HashMap, HashSet};

/// The version of lean4export understood by both readers.
pub const EXPORT_FORMAT: &str = "3.1.0";

/// Keep the reason for a rejection independent of its diagnostic text.
pub(crate) enum Rejection {
    Format(&'static str),
    Lean,
    Invalid(&'static str),
}

impl Rejection {
    pub(crate) fn message(self) -> &'static str {
        match self {
            Self::Format(message) | Self::Invalid(message) => message,
            Self::Lean => "unsupported Lean toolchain",
        }
    }
}

/// Identifiers seen so far. Exports number their rows consecutively, so nearly every one is in
/// the prefix. Sparse identifiers cost memory only for themselves.
#[derive(Default)]
struct Known {
    prefix: u64,
    sparse: HashSet<u32>,
}

impl Known {
    fn contains(&self, id: u32) -> bool {
        u64::from(id) < self.prefix || self.sparse.contains(&id)
    }

    fn insert(&mut self, id: u32) {
        if u64::from(id) != self.prefix {
            self.sparse.insert(id);
            return;
        }
        self.prefix += 1;
        while u32::try_from(self.prefix).is_ok_and(|next| self.sparse.remove(&next)) {
            self.prefix += 1;
        }
    }
}

pub struct Validation {
    header: bool,
    declared: HashSet<u32>,
    names: Known,
    components: HashMap<NameNode, u32>,
    levels: Known,
    expressions: Known,
    wrapped: HashSet<u32>,
    nested: HashSet<u32>,
}

impl Default for Validation {
    fn default() -> Self {
        // The anonymous name and level zero have no row.
        let zero = || Known {
            prefix: 1,
            ..Default::default()
        };
        Self {
            header: false,
            declared: HashSet::new(),
            names: zero(),
            components: HashMap::new(),
            levels: zero(),
            expressions: Known::default(),
            wrapped: HashSet::new(),
            nested: HashSet::new(),
        }
    }
}

impl Validation {
    /// Validate a record and return the canonical position of each exported recursor.
    pub fn observe(&mut self, record: &Record) -> Result<Vec<usize>, &'static str> {
        self.observe_checked(record).map_err(Rejection::message)
    }

    pub(crate) fn observe_checked(&mut self, record: &Record) -> Result<Vec<usize>, Rejection> {
        if let Record::Meta(header) = record {
            if self.header || header["format"]["version"] != EXPORT_FORMAT {
                return Err(Rejection::Format("export format"));
            }
            if header["lean"]["version"] != vlean_hash::LEAN_VERSION
                || header["lean"]["githash"] != vlean_hash::LEAN_GITHASH
            {
                return Err(Rejection::Lean);
            }
            self.header = true;
            return Ok(Vec::new());
        }
        self.finish().map_err(Rejection::Format)?;
        self.observe_content(record).map_err(Rejection::Invalid)
    }

    fn observe_content(&mut self, record: &Record) -> Result<Vec<usize>, &'static str> {
        match record {
            Record::Meta(_) => unreachable!(),
            Record::Name(id, node) => self.add_name(*id, node)?,
            Record::Level(id, node) => self.add_level(*id, *node)?,
            Record::Expr(id, node) => self.add_expression(*id, node)?,
            Record::Decl(decl) => {
                self.declaration(decl)?;
                if let DeclRecord::Inductive(block) = &**decl {
                    return self.recursor_positions(block);
                }
            }
        }
        Ok(Vec::new())
    }

    fn recursor_positions(&self, block: &crate::InductiveDecl) -> Result<Vec<usize>, &'static str> {
        let mut expected = HashMap::new();
        for (i, t) in block.types.iter().enumerate() {
            let component = NameNode::Str(self.name(t.name)?, "rec".into());
            expected.insert(
                self.components
                    .get(&component)
                    .copied()
                    .ok_or("missing recursor")?,
                i,
            );
        }
        let first = self.name(block.types[0].name)?;
        for i in block.types.len()..block.recs.len() {
            let component = NameNode::Str(first, format!("rec_{}", 1 + i - block.types.len()));
            expected.insert(
                self.components
                    .get(&component)
                    .copied()
                    .ok_or("missing recursor")?,
                i,
            );
        }
        let indices = block
            .recs
            .iter()
            .map(|r| {
                expected
                    .remove(&self.name(r.name)?)
                    .ok_or("unexpected recursor name")
            })
            .collect::<Result<Vec<_>, _>>()?;
        if !expected.is_empty() {
            return Err("missing recursor");
        }
        Ok(indices)
    }

    fn add_name(&mut self, id: u32, node: &NameNode) -> Result<(), &'static str> {
        if self.names.contains(id) {
            return Err("duplicate name index");
        }
        let (NameNode::Str(prefix, part) | NameNode::Num(prefix, part)) = node else {
            return Err("bad name");
        };
        if matches!(node, NameNode::Num(..)) && !crate::canonical_nat(part) {
            return Err("invalid numeric name");
        }
        if *prefix >= id {
            return Err("name prefix order");
        }
        self.name(*prefix)?;
        if self.components.contains_key(node) {
            return Err("duplicate structural name");
        }
        self.components.insert(node.clone(), id);
        self.names.insert(id);
        Ok(())
    }

    fn add_level(&mut self, id: u32, node: LevelRecord) -> Result<(), &'static str> {
        if self.levels.contains(id) {
            return Err("duplicate level index");
        }
        let earlier = |l| l < id && self.levels.contains(l);
        let ordered = match node {
            LevelRecord::Succ(a) => earlier(a),
            LevelRecord::Max(a, b) | LevelRecord::IMax(a, b) => earlier(a) && earlier(b),
            LevelRecord::Param(p) => {
                self.name(p)?;
                true
            }
        };
        if !ordered {
            return Err("level order");
        }
        self.levels.insert(id);
        Ok(())
    }

    fn add_expression(&mut self, id: u32, node: &ExprRecord) -> Result<(), &'static str> {
        let field = |n: u64| {
            if n >= u64::from(vlean_hash::SMALL_LIMIT) {
                return Err("expression index exceeds hash field");
            }
            Ok(())
        };
        let mut children = [None; 3];
        match node {
            ExprRecord::BVar(n) => field(*n)?,
            ExprRecord::Sort(l) => {
                if !self.levels.contains(*l) {
                    return Err("unknown expression level");
                }
            }
            ExprRecord::Const(name, us) => {
                if !us.iter().all(|&l| self.levels.contains(l)) {
                    return Err("unknown expression level");
                }
                self.name(*name)?;
            }
            ExprRecord::App(a, b) | ExprRecord::Lam(a, b) | ExprRecord::Pi(a, b) => {
                children = [Some(*a), Some(*b), None];
            }
            ExprRecord::Let {
                ty,
                value,
                body,
                nondep,
            } => {
                if *nondep {
                    return Err("noncanonical let nondep flag");
                }
                children = [Some(*ty), Some(*value), Some(*body)];
            }
            ExprRecord::Proj(name, index, e) => {
                field(*index)?;
                self.name(*name)?;
                children[0] = Some(*e);
            }
            ExprRecord::Nat(n) => {
                if !crate::canonical_nat(n) {
                    return Err("invalid Nat literal");
                }
            }
            ExprRecord::Str(_) => {}
            ExprRecord::MData(e) => children[0] = Some(*e),
        }
        if self.expressions.contains(id) {
            return Err("duplicate expression index");
        }
        let children = children.into_iter().flatten();
        if children
            .clone()
            .any(|child| child >= id || !self.expressions.contains(child))
        {
            return Err("expression order");
        }
        if let ExprRecord::MData(e) = node {
            if self.nested.contains(e) {
                self.nested.insert(id);
            } else {
                self.wrapped.insert(id);
            }
        } else if !self.wrapped.is_empty()
            && children
                .into_iter()
                .any(|child| self.wrapped.contains(&child) || self.nested.contains(&child))
        {
            // Nested metadata starts at a wrapped expression.
            self.nested.insert(id);
        }
        self.expressions.insert(id);
        Ok(())
    }

    fn declare(&mut self, name: u32) -> Result<(), &'static str> {
        let canonical = self.name(name)?;
        if !self.declared.insert(canonical) {
            return Err("duplicate declaration name");
        }
        Ok(())
    }

    fn declaration(&mut self, decl: &DeclRecord) -> Result<(), &'static str> {
        match decl {
            DeclRecord::Axiom(d) => self.declare(d.name)?,
            DeclRecord::Def(d) => self.declare(d.name)?,
            DeclRecord::Thm(d) => self.declare(d.name)?,
            DeclRecord::Opaque(d) => self.declare(d.name)?,
            DeclRecord::Quot(d) => self.declare(d.name)?,
            DeclRecord::Inductive(b) => {
                for name in b.member_names() {
                    self.declare(name)?;
                }
            }
        }
        self.check_parameters(decl)?;
        let root = |id, allow_outer: bool| {
            if !self.expressions.contains(id) {
                Err("unknown declaration expression")
            } else if self.nested.contains(&id) || (!allow_outer && self.wrapped.contains(&id)) {
                Err("mdata in a syntax-sensitive declaration position")
            } else {
                Ok(())
            }
        };
        match decl {
            DeclRecord::Inductive(block) => {
                if block.types.iter().any(|t| t.is_unsafe) {
                    return Ok(());
                }
                for t in &block.types {
                    root(t.ty, false)?;
                }
                for c in &block.ctors {
                    root(c.ty, false)?;
                }
                for r in &block.recs {
                    root(r.ty, false)?;
                    for rule in &r.rules {
                        root(rule.rhs, false)?;
                    }
                }
            }
            DeclRecord::Quot(d) => root(d.ty, false)?,
            DeclRecord::Axiom(d) => {
                if !d.is_unsafe {
                    root(d.ty, false)?;
                }
            }
            DeclRecord::Def(d) => {
                if d.safety == "safe" {
                    root(d.ty, false)?;
                    root(d.value, false)?;
                }
            }
            DeclRecord::Thm(d) => {
                root(d.ty, false)?;
                root(d.value, true)?;
            }
            DeclRecord::Opaque(d) => {
                if !d.is_unsafe {
                    root(d.ty, false)?;
                    root(d.value, true)?;
                }
            }
        }
        Ok(())
    }

    pub fn finish(&self) -> Result<(), &'static str> {
        if self.header {
            Ok(())
        } else {
            Err("missing export header")
        }
    }

    fn name(&self, id: u32) -> Result<u32, &'static str> {
        if self.names.contains(id) {
            Ok(id)
        } else {
            Err("unknown name")
        }
    }

    fn check_parameters(&self, decl: &DeclRecord) -> Result<(), &'static str> {
        let check = |params: &[u32]| {
            let mut seen = HashSet::new();
            for &p in params {
                if !seen.insert(self.name(p)?) {
                    return Err("duplicate universe parameter");
                }
            }
            Ok(())
        };
        match decl {
            DeclRecord::Inductive(block) => {
                block.check_layout()?;
                let mut membership = HashMap::new();
                for t in &block.types {
                    for (i, &n) in t.ctors.iter().enumerate() {
                        if membership
                            .insert(self.name(n)?, (n, t.name, i as u64))
                            .is_some()
                        {
                            return Err("duplicate constructor membership");
                        }
                    }
                }
                let mut counts = HashMap::new();
                for c in &block.ctors {
                    // Import uses table indices to retrieve the owner's constructor record.
                    if membership.remove(&self.name(c.name)?) != Some((c.name, c.induct, c.cidx)) {
                        return Err("constructor owner or index");
                    }
                    counts.insert(self.name(c.name)?, c.num_fields);
                }
                if !membership.is_empty() {
                    return Err("missing constructor record");
                }
                for rule in block.recs.iter().flat_map(|r| &r.rules) {
                    if counts
                        .get(&self.name(rule.ctor)?)
                        .is_some_and(|count| *count != rule.nfields)
                    {
                        return Err("constructor rule field count");
                    }
                }
                check(&block.types[0].level_params)?;
                for r in &block.recs {
                    check(&r.level_params)?;
                }
            }
            DeclRecord::Quot(d) => {
                let expected: &[&str] = match d.kind.as_str() {
                    "lift" => &["u", "v"],
                    "type" | "ctor" | "ind" => &["u"],
                    _ => return Err("unknown quotient kind"),
                };
                if d.level_params.len() != expected.len()
                    || !d.level_params.iter().zip(expected).all(|(&p, &s)| {
                        self.name(p).is_ok_and(|n| {
                            self.components.get(&NameNode::Str(0, s.into())) == Some(&n)
                        })
                    })
                {
                    return Err("quotient universe parameters");
                }
            }
            DeclRecord::Axiom(d) => check(&d.level_params)?,
            DeclRecord::Def(d) => check(&d.level_params)?,
            DeclRecord::Thm(d) => check(&d.level_params)?,
            DeclRecord::Opaque(d) => check(&d.level_params)?,
        }
        Ok(())
    }
}

impl crate::InductiveDecl {
    pub fn member_names(&self) -> impl Iterator<Item = u32> + '_ {
        let types = self.types.iter().map(|t| t.name);
        let ctors = self.ctors.iter().map(|c| c.name);
        types.chain(ctors).chain(self.recs.iter().map(|r| r.name))
    }

    pub fn check_layout(&self) -> Result<(), &'static str> {
        let limit = u64::from(vlean_hash::SMALL_LIMIT);
        if self.types.iter().any(|t| {
            t.num_params >= limit || t.num_indices >= limit || t.num_nested > u64::from(u32::MAX)
        }) || self.ctors.iter().any(|c| c.num_fields >= limit)
            || self.recs.iter().any(|r| {
                [r.num_params, r.num_indices, r.num_motives, r.num_minors]
                    .into_iter()
                    .any(|v| v >= limit)
                    || r.rules.iter().any(|rule| rule.nfields >= limit)
            })
        {
            return Err("inductive metadata out of range");
        }
        let first = self.types.first().ok_or("empty inductive block")?;
        let order: Vec<_> = self.types.iter().map(|t| t.name).collect();
        if self.types.iter().any(|t| {
            t.all != order
                || t.is_unsafe != first.is_unsafe
                || t.level_params != first.level_params
                || t.num_params != first.num_params
        }) || self
            .recs
            .iter()
            .any(|r| r.all != order || r.is_unsafe != first.is_unsafe)
            || self.ctors.iter().any(|c| {
                c.is_unsafe != first.is_unsafe
                    || c.level_params != first.level_params
                    || c.num_params != first.num_params
            })
        {
            return Err("inconsistent inductive block parameters, safety or membership");
        }
        Ok(())
    }
}

#[cfg(test)]
mod toolchain_tests {
    use super::*;
    use serde_json::json;

    #[test]
    fn requires_the_exact_pinned_lean_release() {
        let lean = json!({"version":vlean_hash::LEAN_VERSION,"githash":vlean_hash::LEAN_GITHASH});
        let header =
            |lean| Record::Meta(Box::new(json!({"format":{"version":"3.1.0"},"lean":lean})));
        Validation::default()
            .observe(&header(lean.clone()))
            .unwrap();
        for other in [
            json!(null),
            json!({"version":vlean_hash::LEAN_VERSION}),
            json!({"version":"4.36.0-rc1","githash":vlean_hash::LEAN_GITHASH}),
            json!({"version":"4.36.1","githash":vlean_hash::LEAN_GITHASH}),
            json!({"version":vlean_hash::LEAN_VERSION,"githash":"611c117"}),
        ] {
            assert_eq!(
                Validation::default().observe(&header(other)),
                Err("unsupported Lean toolchain")
            );
        }
    }
}
