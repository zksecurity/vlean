//! The source view's premises (`fv/Spec/Rules/Families/NestedSources.lean` `Sources`,
//! `SourceEntry.valid`).

use crate::block::SourceGroup;
use crate::context::{Context, SlotKind};
use crate::layout::{SourceEntry, Sources};
use crate::premise::PremiseId;
use crate::vlean::{syntax, Expr};
use crate::{get, len};

fn need(ok: bool, id: PremiseId) -> Result<(), PremiseId> {
    if ok {
        Ok(())
    } else {
        Err(id)
    }
}

// fv/Spec/Rules/Families/NestedSources.lean SourceEntry.valid
pub fn entry_valid(
    before: &Context,
    groups: &[SourceGroup],
    e: &SourceEntry,
    i: usize,
) -> Result<(), PremiseId> {
    let (s, ds) = (&before.env, &before.decls);
    need(
        s.has_const_type(e.index(), e.arity(), &e.ty()),
        PremiseId::S2Typed(i),
    )?;
    need(syntax(e.arity(), &e.ty()), PremiseId::S2Syntax(i))?;
    // The definition-like slot columns, shared by `.alias` and `.definition`.
    let definition_slot = |c| {
        need(s.kind.at(c) == SlotKind::Definition, PremiseId::S2Kind(i))?;
        need(s.nat_op_class.at(c) == 0, PremiseId::S2NatOp(i))?;
        need(!s.eliminator.at(c), PremiseId::S2Eliminator(i))
    };
    match e {
        SourceEntry::TypeOnly(..) => Ok(()),
        SourceEntry::Former(g, m) => {
            need(groups.contains(g), PremiseId::S2Group(i))?;
            need(g.members.contains(m), PremiseId::S2Member(i))?;
            need(
                ds.has_ind_data((
                    m.former.index,
                    g.num_params,
                    m.num_indices,
                    len(m.ctors.len()),
                    u64::from(g.recursive),
                )),
                PremiseId::S2IndData(i),
            )
        }
        SourceEntry::Ctor(g, m, c, j, nf) => {
            need(groups.contains(g), PremiseId::S2Group(i))?;
            need(g.members.contains(m), PremiseId::S2Member(i))?;
            need(get(&m.ctors, *j) == Some(c), PremiseId::S2CtorAt(i))?;
            need(
                ds.has_ctor_of((c.index, m.former.index, *j)),
                PremiseId::S2CtorOf(i),
            )?;
            need(
                ds.has_ctor_data(c.index, g.num_params, *nf),
                PremiseId::S2CtorData(i),
            )
        }
        SourceEntry::Alias(c, target, _) => {
            definition_slot(*c)?;
            need(
                s.type_and_value(*c, 0, &e.ty(), &Expr::Const(*target, vec![])),
                PremiseId::S2Value(i),
            )
        }
        SourceEntry::Definition(c, arity, ty, body) => {
            need(syntax(*arity, body), PremiseId::S2BodySyntax(i))?;
            definition_slot(*c)?;
            need(
                s.type_and_value(*c, *arity, ty, body),
                PremiseId::S2Value(i),
            )
        }
    }
}

// fv/Spec/Rules/Families/NestedSources.lean Sources (distinct, valid, complete)
pub fn check(before: &Context, groups: &[SourceGroup], src: &Sources) -> Result<(), PremiseId> {
    let es = &src.entries;
    // Sources.distinct
    let mut seen = std::collections::BTreeSet::new();
    need(
        es.iter().all(|e| seen.insert(e.index())),
        PremiseId::S1Distinct,
    )?;
    // Sources.valid
    for (i, e) in es.iter().enumerate() {
        entry_valid(before, groups, e, i)?;
    }
    // Sources.complete
    for (i, e) in es.iter().enumerate() {
        if let SourceEntry::Former(g, m) = e {
            for (j, c) in m.ctors.iter().enumerate() {
                let present = es.iter().any(|x| {
                    matches!(x, SourceEntry::Ctor(g2, m2, c2, j2, _)
                        if g2 == g && m2 == m && c2 == c && *j2 == len(j))
                });
                need(present, PremiseId::S3Complete(i, len(j)))?;
            }
        }
    }
    Ok(())
}
