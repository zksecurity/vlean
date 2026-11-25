//! Validate stream references and declaration records before readers erase export fields.
use crate::NameNode;
use std::collections::{HashMap, HashSet};

use crate::Line;

#[derive(Default)]
pub struct Validation {
    header: bool,
    declared: HashSet<u32>,
    names: HashMap<u32, u32>,
    components: HashMap<NameNode, u32>,
    levels: HashSet<u32>,
    prefix: u64,
    sparse: HashSet<u32>,
    wrapped: HashSet<u32>,
    nested: HashSet<u32>,
}

impl Validation {
    fn known(&self, id: u32) -> bool {
        u64::from(id) < self.prefix || self.sparse.contains(&id)
    }

    /// Validate a record and return the canonical position of each exported recursor.
    pub fn observe(&mut self, line: &Line) -> Result<Vec<usize>, &'static str> {
        self.validate(line)?;
        let Some(block) = &line.inductive else {
            return Ok(Vec::new());
        };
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

    fn validate(&mut self, line: &Line) -> Result<(), &'static str> {
        if let Some(header) = &line.meta {
            if self.header || header["format"]["version"] != "3.1.0" {
                return Err("export format");
            }
            self.header = true;
            return Ok(());
        }
        self.finish()?;
        let contains = |id| self.wrapped.contains(&id) || self.nested.contains(&id);
        if let Some(id) = line.in_ {
            if id == 0 || self.names.contains_key(&id) {
                return Err("duplicate name index");
            }
            let parent = |p| {
                if p >= id {
                    return Err("name prefix order");
                }
                self.name(p)
            };
            let node = if let Some(s) = &line.str {
                NameNode::Str(parent(s.pre)?, s.str.clone())
            } else {
                let n = line.num.as_ref().ok_or("bad name")?;
                let part = n.i.to_string();
                if !part.bytes().all(|b| b.is_ascii_digit()) {
                    return Err("invalid numeric name");
                }
                NameNode::Num(parent(n.pre)?, part)
            };
            self.names
                .insert(id, *self.components.entry(node).or_insert(id));
            return Ok(());
        }
        let known_level = |l| l == 0 || self.levels.contains(&l);
        if let Some(id) = line.il {
            if id == 0 || self.levels.contains(&id) {
                return Err("duplicate level index");
            }
            if line
                .succ
                .into_iter()
                .chain(line.max.into_iter().flatten())
                .chain(line.imax.into_iter().flatten())
                .any(|l| l >= id || !known_level(l))
            {
                return Err("level order");
            }
            if let Some(p) = line.param {
                self.name(p)?;
            }
            self.levels.insert(id);
            return Ok(());
        }
        if line
            .sort
            .into_iter()
            .chain(line.const_.iter().flat_map(|c| c.us.iter().copied()))
            .any(|l| !known_level(l))
        {
            return Err("unknown expression level");
        }
        if line
            .nat_val
            .as_ref()
            .is_some_and(|n| n.is_empty() || !n.bytes().all(|c| c.is_ascii_digit()))
        {
            return Err("invalid Nat literal");
        }
        if line
            .bvar
            .or_else(|| line.proj.as_ref().map(|p| p.idx))
            .is_some_and(|n| n >= u64::from(vlean_hash::SMALL_LIMIT))
        {
            return Err("expression index exceeds hash field");
        }
        if let Some(c) = &line.const_ {
            self.name(c.name)?;
        }
        if let Some(p) = &line.proj {
            self.name(p.type_name)?;
        }
        if let Some(id) = line.ie {
            if line.let_e.as_ref().is_some_and(|l| l.nondep) {
                return Err("noncanonical let nondep flag");
            }
            let children = if let Some(a) = &line.app {
                [Some(a.f), Some(a.arg), None]
            } else if let Some(b) = line.lam.as_ref().or(line.forall_e.as_ref()) {
                [Some(b.ty), Some(b.body), None]
            } else if let Some(l) = &line.let_e {
                [Some(l.ty), Some(l.value), Some(l.body)]
            } else {
                [
                    line.proj
                        .as_ref()
                        .map(|p| p.e)
                        .or_else(|| line.mdata.as_ref().map(|m| m.expr)),
                    None,
                    None,
                ]
            };
            if self.known(id) {
                return Err("duplicate expression index");
            }
            if children
                .into_iter()
                .flatten()
                .any(|child| child >= id || !self.known(child))
            {
                return Err("expression order");
            }
            if let Some(m) = &line.mdata {
                if self.nested.contains(&m.expr) {
                    self.nested.insert(id);
                } else {
                    self.wrapped.insert(id);
                }
            } else if children.into_iter().flatten().any(contains) {
                self.nested.insert(id);
            }
            if u64::from(id) == self.prefix {
                self.prefix += 1;
                while u32::try_from(self.prefix).is_ok_and(|next| self.sparse.remove(&next)) {
                    self.prefix += 1;
                }
            } else {
                self.sparse.insert(id);
            }
            return Ok(());
        }
        if line.quot.is_some()
            && !self
                .components
                .get(&NameNode::Str(0, "Eq".into()))
                .is_some_and(|eq| self.declared.contains(eq))
        {
            return Err("Eq must precede quotient declarations");
        }
        let mut declare = |n| {
            let canonical = self.name(n)?;
            if !self.declared.insert(canonical) {
                return Err("duplicate declaration name");
            }
            Ok(())
        };
        if let Some(b) = &line.inductive {
            for n in b
                .types
                .iter()
                .map(|t| t.name)
                .chain(b.ctors.iter().map(|c| c.name))
                .chain(b.recs.iter().map(|r| r.name))
            {
                declare(n)?;
            }
        } else if let Some(n) = line
            .axiom
            .as_ref()
            .map(|d| d.name)
            .or_else(|| line.def.as_ref().map(|d| d.name))
            .or_else(|| line.thm.as_ref().map(|d| d.name))
            .or_else(|| line.opaque.as_ref().map(|d| d.name))
            .or_else(|| line.quot.as_ref().map(|d| d.name))
        {
            declare(n)?;
        }
        self.check_parameters(line)?;
        let root = |id, allow_outer: bool| {
            if !self.known(id) {
                Err("unknown declaration expression")
            } else if self.nested.contains(&id) || (!allow_outer && self.wrapped.contains(&id)) {
                Err("mdata in a syntax-sensitive declaration position")
            } else {
                Ok(())
            }
        };
        if let Some(block) = &line.inductive {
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
        } else if let Some(d) = &line.quot {
            root(d.ty, false)?;
        } else if let Some(d) = &line.axiom {
            if !d.is_unsafe {
                root(d.ty, false)?;
            }
        } else if let Some(d) = &line.def {
            if d.safety == "safe" {
                root(d.ty, false)?;
                root(d.value, false)?;
            }
        } else if let Some(d) = &line.thm {
            root(d.ty, false)?;
            root(d.value, true)?;
        } else if let Some(d) = &line.opaque {
            if !d.is_unsafe {
                root(d.ty, false)?;
                root(d.value, true)?;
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
        if id == 0 {
            Ok(0)
        } else {
            self.names.get(&id).copied().ok_or("unknown name")
        }
    }

    fn check_parameters(&self, line: &Line) -> Result<(), &'static str> {
        let check = |params: &[u32]| {
            let mut seen = HashSet::new();
            for &p in params {
                if !seen.insert(self.name(p)?) {
                    return Err("duplicate universe parameter");
                }
            }
            Ok(())
        };
        if let Some(block) = &line.inductive {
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
        } else if let Some(d) = &line.quot {
            let expected: &[&str] = match d.kind.as_str() {
                "lift" => &["u", "v"],
                "type" | "ctor" | "ind" => &["u"],
                _ => return Err("unknown quotient kind"),
            };
            if d.level_params.len() != expected.len()
                || !d.level_params.iter().zip(expected).all(|(&p, &s)| {
                    self.name(p)
                        .is_ok_and(|n| self.components.get(&NameNode::Str(0, s.into())) == Some(&n))
                })
            {
                return Err("quotient universe parameters");
            }
        } else if let Some(d) = &line.axiom {
            check(&d.level_params)?;
        } else if let Some(d) = &line.def {
            check(&d.level_params)?;
        } else if let Some(d) = &line.thm {
            check(&d.level_params)?;
        } else if let Some(d) = &line.opaque {
            check(&d.level_params)?;
        }
        Ok(())
    }
}

impl crate::InductiveDecl {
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
