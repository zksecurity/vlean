//! Admission of metadata before converting export expressions to their erased representation.
use std::collections::HashSet;

use crate::Line;

#[derive(Default)]
pub struct Metadata {
    wrapped: HashSet<u32>,
    nested: HashSet<u32>,
}

impl Metadata {
    pub fn observe(&mut self, line: &Line) -> Result<(), &'static str> {
        let contains = |id| self.wrapped.contains(&id) || self.nested.contains(&id);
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
            if children.into_iter().flatten().any(|child| child >= id) {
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
            return Ok(());
        }
        let forbidden = if let Some(block) = &line.inductive {
            block.types.iter().any(|t| contains(t.ty))
                || block.ctors.iter().any(|c| contains(c.ty))
                || block
                    .recs
                    .iter()
                    .any(|r| contains(r.ty) || r.rules.iter().any(|rule| contains(rule.rhs)))
        } else if let Some(d) = &line.quot {
            contains(d.ty)
        } else if let Some(d) = &line.axiom {
            contains(d.ty)
        } else if let Some(d) = &line.def {
            contains(d.ty) || contains(d.value)
        } else if let Some(d) = &line.thm {
            contains(d.ty) || self.nested.contains(&d.value)
        } else if let Some(d) = &line.opaque {
            contains(d.ty) || self.nested.contains(&d.value)
        } else {
            false
        };
        if forbidden {
            Err("mdata in a syntax-sensitive declaration position")
        } else {
            Ok(())
        }
    }
}

/// Universe binders are positional after import. Compare structural names before
/// losing their spelling, including distinct table indices for the same name.
pub fn check_parameters(line: &Line, names: &[crate::NameNode]) -> Result<(), &'static str> {
    use crate::NameNode;

    let same = |mut a: u32, mut b: u32| {
        while a != b {
            match (names.get(a as usize), names.get(b as usize)) {
                (Some(NameNode::Str(pa, x)), Some(NameNode::Str(pb, y)))
                    if x == y && *pa < a && *pb < b =>
                {
                    a = *pa;
                    b = *pb;
                }
                (Some(NameNode::Num(pa, x)), Some(NameNode::Num(pb, y)))
                    if x == y && *pa < a && *pb < b =>
                {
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
            if names.get(p as usize).is_none() {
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
