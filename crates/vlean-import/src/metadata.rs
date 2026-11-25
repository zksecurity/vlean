//! Admission of metadata before converting export expressions to their erased representation.
use std::collections::HashSet;

use crate::Line;

#[derive(Default)]
pub struct Metadata {
    prefix: u64,
    sparse: HashSet<u32>,
    wrapped: HashSet<u32>,
    nested: HashSet<u32>,
}

impl Metadata {
    fn known(&self, id: u32) -> bool {
        u64::from(id) < self.prefix || self.sparse.contains(&id)
    }

    pub fn observe(&mut self, line: &Line) -> Result<(), &'static str> {
        let contains = |id| self.wrapped.contains(&id) || self.nested.contains(&id);
        if line.mdata.is_some()
            && (line.ie.is_none()
                || line.bvar.is_some()
                || line.sort.is_some()
                || line.const_.is_some()
                || line.app.is_some()
                || line.lam.is_some()
                || line.forall_e.is_some()
                || line.let_e.is_some()
                || line.proj.is_some()
                || line.nat_val.is_some()
                || line.str_val.is_some())
        {
            return Err("ambiguous metadata expression");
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
}

/// Universe binders are positional after import. Compare structural names before
/// losing their spelling, including distinct table indices for the same name.
pub fn check_parameters(line: &Line, names: &[crate::NameNode]) -> Result<(), &'static str> {
    use crate::NameNode;

    let same = |mut a: u32, mut b: u32| {
        while a != b {
            match (names.get(a as usize), names.get(b as usize)) {
                (Some(NameNode::Str(pa, x)), Some(NameNode::Str(pb, y))) if x == y => {
                    a = *pa;
                    b = *pb;
                }
                (Some(NameNode::Num(pa, x)), Some(NameNode::Num(pb, y))) if x == y => {
                    a = *pa;
                    b = *pb;
                }
                _ => return false,
            }
        }
        true
    };
    let check = |params: &[u32]| {
        for (i, &p) in params.iter().enumerate() {
            if !known_name(names, p) {
                return Err("unknown universe parameter name");
            }
            if params[..i].iter().any(|&q| same(p, q)) {
                return Err("duplicate universe parameter");
            }
        }
        Ok(())
    };
    if let Some(block) = &line.inductive {
        block.check_layout()?;
        check(&block.types[0].level_params)?;
        for r in &block.recs {
            check(&r.level_params)?;
        }
    } else if let Some(d) = &line.quot {
        let expected = quotient_parameters(&d.kind);
        if d.level_params.len() != expected.len() || !d.level_params.iter().zip(expected).all(|(&p, &s)| matches!(names.get(p as usize), Some(NameNode::Str(0, part)) if part == s)) {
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

pub fn quotient_parameters(kind: &str) -> &'static [&'static str] {
    if kind == "lift" {
        &["u", "v"]
    } else {
        &["u"]
    }
}

impl crate::InductiveDecl {
    pub fn check_layout(&self) -> Result<(), &'static str> {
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

fn known_name(names: &[crate::NameNode], id: u32) -> bool {
    id == 0
        || matches!(
            names.get(id as usize),
            Some(crate::NameNode::Str(..) | crate::NameNode::Num(..))
        )
}

pub fn check_name_node(
    names: &[crate::NameNode],
    id: u32,
    node: &crate::NameNode,
) -> Result<(), &'static str> {
    if known_name(names, id) {
        return Err("duplicate name index");
    }
    let (crate::NameNode::Str(parent, _) | crate::NameNode::Num(parent, _)) = node else {
        return Err("anonymous name record");
    };
    if !known_name(names, *parent) {
        return Err("unknown name prefix");
    }
    Ok(())
}
