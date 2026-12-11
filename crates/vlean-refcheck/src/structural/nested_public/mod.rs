//! Replay of the nested public certificate, one file per family
//! (`docs/nested-public/<family>.json`). Every family concludes facts of the one contract enum
//! [`NpFact`] (`contract.rs`, generated with the circuit's bus contract), which reaches the shared
//! structural fact set through `structural::Fact::NestedPublic`. A rule ranked at `first`
//! (`docs/nested-public/contract.md` §0, R@first) concludes unranked facts too: `conclusion` is
//! read for every row of the family, ranked or not.
//!
//! The family hooks keep the signatures of the scaffold, and each may widen its own:
//! * `conclusion(row)` returns `Option<NpFact>` or `Vec<NpFact>` (every fact the row gives), and
//!   may be declared `conclusion(row, cx: &mut Context<'_, '_, '_>)` to read the stores and
//!   digests (a fold digest, an address) while concluding;
//! * `validate(s, row, stores)` takes `stores: &Stores<'_>`, or `cx: &mut Context<'_, '_, '_>`
//!   for the digests as well (slot addresses, the Nat-operation class); a `Context` derefs to
//!   the stores, so the narrower signature still compiles.

mod apart;
mod apps;
mod classes;
mod compare;
pub(crate) mod contract;
mod generator;
mod header;
mod infer;
mod iota;
mod level;
mod occur;
mod recursor;
mod seal;
mod select;
mod shift;
mod tables;
mod tele;
mod view;
mod walk;

pub(crate) use contract::NpFact;
use vlean_cert::RuleInstance;

use super::Structural;
use crate::digest::Digests;
use crate::{Error, Result, Stores};

/// What a family's unranked replay reads besides the structural facts: the stores, and the
/// digests for slot addresses and address-derived columns (`hashes.address(cx.stores, slot)`).
// The digests are read by the families that need them.
#[allow(dead_code)]
pub(crate) struct Context<'a, 'c, 'd> {
    pub(crate) stores: &'a Stores<'c>,
    pub(crate) hashes: &'a mut Digests<'d>,
}

impl<'c> std::ops::Deref for Context<'_, 'c, '_> {
    type Target = Stores<'c>;

    fn deref(&self) -> &Stores<'c> {
        self.stores
    }
}

/// The facts a family's `conclusion` gives: one optional fact or several.
pub(crate) trait IntoFacts {
    fn into_facts(self) -> Vec<NpFact>;
}

impl IntoFacts for Option<NpFact> {
    fn into_facts(self) -> Vec<NpFact> {
        self.into_iter().collect()
    }
}

impl IntoFacts for Vec<NpFact> {
    fn into_facts(self) -> Vec<NpFact> {
        self
    }
}

/// A family's `conclusion` hook in either of its forms (`Plain` or `WithContext`).
pub(crate) trait Conclude<Form> {
    fn conclude(self, row: &RuleInstance, cx: &mut Context<'_, '_, '_>) -> Vec<NpFact>;
}

/// `conclusion(row)`.
pub(crate) struct Plain;
/// `conclusion(row, cx)`.
pub(crate) struct WithContext;

impl<F, R> Conclude<Plain> for F
where
    F: FnOnce(&RuleInstance) -> R,
    R: IntoFacts,
{
    fn conclude(self, row: &RuleInstance, _: &mut Context<'_, '_, '_>) -> Vec<NpFact> {
        self(row).into_facts()
    }
}

impl<F, R> Conclude<WithContext> for F
where
    F: FnOnce(&RuleInstance, &mut Context<'_, '_, '_>) -> R,
    R: IntoFacts,
{
    fn conclude(self, row: &RuleInstance, cx: &mut Context<'_, '_, '_>) -> Vec<NpFact> {
        self(row, cx).into_facts()
    }
}

fn conclude<Form>(
    hook: impl Conclude<Form>,
    row: &RuleInstance,
    cx: &mut Context<'_, '_, '_>,
) -> Vec<NpFact> {
    hook.conclude(row, cx)
}

/// Whether `fact` is provided once (`provide_once` in the circuit: `docs/nested-public/contract.md`
/// §0 decision 3's chain tokens and anchor, and the publication chains `NpOuter`/`NpInner`). Its
/// providers and readers are counted and must balance, as the LogUp sum does.
pub(crate) fn provided_once(fact: &NpFact) -> bool {
    matches!(
        fact,
        NpFact::NpChain(..) | NpFact::NpAnchor(..) | NpFact::NpOuter(..) | NpFact::NpInner(..)
    )
}

/// The facts of a `block-spec-prefix` row: the prefix `BlockSpecPrefix(u, params, count, i,
/// state)` for every `i ≤ |specs|`, where `state` starts at `ADDR_BLOCK[u, params, count]` and
/// absorbs one member specification per step (`hash_air.rs` `block_spec_prefix`).
pub(crate) fn block_spec_prefix(row: &RuleInstance) -> Result<Vec<NpFact>> {
    use vlean_hash as hash;
    let n = |key| crate::number(&row.fields, key);
    let (u, params, count) = (n("u"), n("params"), n("count"));
    let vlean_cert::Field::Digests(specs) = &row.fields["specs"] else {
        return Err(Error(
            "block-spec-prefix needs its member specifications".into(),
        ));
    };
    let mut state = hash::hash_tagged(hash::tag::ADDR_BLOCK, &[u, params, count], &[])?;
    let mut facts = vec![NpFact::BlockSpecPrefix(
        u,
        params,
        count,
        0,
        hash::to_u32s(&state),
    )];
    for (i, spec) in specs.iter().enumerate() {
        state = hash::compress(&state, &crate::canonical(*spec)?);
        let index = crate::natural(i as u64 + 1)?;
        facts.push(NpFact::BlockSpecPrefix(
            u,
            params,
            count,
            index,
            hash::to_u32s(&state),
        ));
    }
    Ok(facts)
}

/// The family of a nested public rule, from the catalog.
pub(crate) fn family(rule: &str) -> Option<&'static str> {
    if !rule.starts_with("np-") {
        return None;
    }
    vlean_cert::schema::catalog()
        .rule(rule)
        .and_then(|schema| schema.family)
}

impl From<NpFact> for super::Fact {
    fn from(fact: NpFact) -> Self {
        super::Fact::NestedPublic(fact)
    }
}

/// The unranked facts a `family` row concludes, ranked or not.
pub(crate) fn conclusions(
    family: &str,
    row: &RuleInstance,
    stores: &Stores<'_>,
    hashes: &mut Digests<'_>,
) -> Vec<NpFact> {
    let cx = &mut Context { stores, hashes };
    match family {
        "shift" => conclude(shift::conclusion, row, cx),
        "apps" => conclude(apps::conclusion, row, cx),
        "occur" => conclude(occur::conclusion, row, cx),
        "tele" => conclude(tele::conclusion, row, cx),
        "level" => conclude(level::conclusion, row, cx),
        "header" => conclude(header::conclusion, row, cx),
        "view" => conclude(view::conclusion, row, cx),
        "infer" => conclude(infer::conclusion, row, cx),
        "compare" => conclude(compare::conclusion, row, cx),
        "walk" => conclude(walk::conclusion, row, cx),
        "classes" => conclude(classes::conclusion, row, cx),
        "generator" => conclude(generator::conclusion, row, cx),
        "select" => conclude(select::conclusion, row, cx),
        "apart" => conclude(apart::conclusion, row, cx),
        "recursor" => conclude(recursor::conclusion, row, cx),
        "iota" => conclude(iota::conclusion, row, cx),
        "tables" => conclude(tables::conclusion, row, cx),
        "seal" => conclude(seal::conclusion, row, cx),
        _ => Vec::new(),
    }
}

impl Structural {
    /// Check an unranked `family` row against the stores and the structural facts.
    pub(crate) fn validate_nested_public(
        &self,
        family: &str,
        row: &RuleInstance,
        stores: &Stores<'_>,
        hashes: &mut Digests<'_>,
    ) -> Result<()> {
        let cx = &mut Context { stores, hashes };
        match family {
            "shift" => shift::validate(self, row, cx),
            "apps" => apps::validate(self, row, cx),
            "occur" => occur::validate(self, row, cx),
            "tele" => tele::validate(self, row, cx),
            "level" => level::validate(self, row, cx),
            "header" => header::validate(self, row, cx),
            "view" => view::validate(self, row, cx),
            "infer" => infer::validate(self, row, cx),
            "compare" => compare::validate(self, row, cx),
            "walk" => walk::validate(self, row, cx),
            "classes" => classes::validate(self, row, cx),
            "generator" => generator::validate(self, row, cx),
            "select" => select::validate(self, row, cx),
            "apart" => apart::validate(self, row, cx),
            "recursor" => recursor::validate(self, row, cx),
            "iota" => iota::validate(self, row, cx),
            "tables" => tables::validate(self, row, cx),
            "seal" => seal::validate(self, row, cx),
            _ => unreachable!("unknown nested public family {family}"),
        }
    }

    /// Read the nested public premise `fact`.
    pub(crate) fn np(&self, fact: NpFact) -> Result<()> {
        self.premise(fact.into())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn plain(_: &RuleInstance) -> Option<NpFact> {
        None
    }

    fn with_context(_: &RuleInstance, _: &mut Context<'_, '_, '_>) -> Vec<NpFact> {
        Vec::new()
    }

    /// Both forms of a family's `conclusion` hook dispatch (a compile-time check).
    #[allow(dead_code)]
    fn both_conclusion_forms_dispatch(row: &RuleInstance, cx: &mut Context<'_, '_, '_>) {
        conclude(plain, row, cx);
        conclude(with_context, row, cx);
    }
}
