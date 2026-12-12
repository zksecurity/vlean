//! The name invariant. `ANONYMOUS` stands for con-leche's `Name.anonymous`, which is never a
//! stored constant or level parameter, so no slot or level position given to the mirror may
//! equal it. Every public entry point of the checker validates its inputs with `validate`; the
//! functions below it assume the invariant.

use crate::classes::{
    BlockShape, ClassKey, ClassRead, ClassSlot, MemberShape, RecShape, TargetMajor,
};
use crate::env::{ConstantInfo, ConstantVal, Env, IndCaps, ProjTable, RecRule, RecRuleFire};
use crate::expr::Expr;
use crate::level::Level;
use crate::positivity::{NestCtorNf, NestHole, NestKey};
use crate::{CheckError, Name, ANONYMOUS};

/// Values whose names can be listed.
pub trait Names {
    /// Calls `f` on every slot and level position in `self`.
    fn names(&self, f: &mut dyn FnMut(Name));
}

/// Refuses an input that names `ANONYMOUS` as a slot or a level position.
pub fn validate<T: Names + ?Sized>(x: &T) -> Result<(), CheckError> {
    let mut bad = false;
    x.names(&mut |n| bad |= n == ANONYMOUS);
    if bad {
        Err(CheckError::Invalid(
            "an input names the reserved anonymous name".into(),
        ))
    } else {
        Ok(())
    }
}

/// A `Name` (`u64`, the same type as `Nat`): pairs and lists of counts are never passed here.
impl Names for Name {
    fn names(&self, f: &mut dyn FnMut(Name)) {
        f(*self)
    }
}

impl<T: Names> Names for [T] {
    fn names(&self, f: &mut dyn FnMut(Name)) {
        self.iter().for_each(|x| x.names(f))
    }
}

impl<T: Names> Names for Vec<T> {
    fn names(&self, f: &mut dyn FnMut(Name)) {
        self.as_slice().names(f)
    }
}

impl<T: Names> Names for Option<T> {
    fn names(&self, f: &mut dyn FnMut(Name)) {
        if let Some(x) = self {
            x.names(f)
        }
    }
}

impl<A: Names, B: Names> Names for (A, B) {
    fn names(&self, f: &mut dyn FnMut(Name)) {
        self.0.names(f);
        self.1.names(f);
    }
}

impl Names for Level {
    fn names(&self, f: &mut dyn FnMut(Name)) {
        match self {
            Level::Zero => {}
            Level::Succ(l) => l.names(f),
            Level::Max(a, b) | Level::IMax(a, b) => {
                a.names(f);
                b.names(f);
            }
            Level::Param(n) => f(*n),
        }
    }
}

impl Names for Expr {
    fn names(&self, f: &mut dyn FnMut(Name)) {
        match self {
            Expr::BVar(_) | Expr::Lit(_) => {}
            Expr::FVar(_, t) => t.names(f),
            Expr::Sort(u) => u.names(f),
            Expr::Const(n, us) => {
                f(*n);
                us.names(f);
            }
            Expr::App(a, b) | Expr::Lam(a, b) | Expr::ForallE(a, b) => {
                a.names(f);
                b.names(f);
            }
            Expr::LetE(a, b, c) => {
                a.names(f);
                b.names(f);
                c.names(f);
            }
            Expr::Proj(s, _, e) => {
                f(*s);
                e.names(f);
            }
        }
    }
}

impl Names for ConstantVal {
    fn names(&self, f: &mut dyn FnMut(Name)) {
        f(self.name);
        self.level_params.names(f);
        self.ty.names(f);
    }
}

impl Names for RecRuleFire {
    fn names(&self, f: &mut dyn FnMut(Name)) {
        match self {
            RecRuleFire::Plain => {}
            RecRuleFire::Nested(l, p) => {
                l.names(f);
                p.names(f);
            }
            RecRuleFire::Levels(l) => l.names(f),
        }
    }
}

impl Names for RecRule {
    fn names(&self, f: &mut dyn FnMut(Name)) {
        f(self.ctor);
        self.fire.names(f);
        self.rhs.names(f);
    }
}

impl Names for IndCaps {
    fn names(&self, f: &mut dyn FnMut(Name)) {
        self.all.names(f);
        self.ctors.names(f);
    }
}

impl Names for ConstantInfo {
    fn names(&self, f: &mut dyn FnMut(Name)) {
        self.to_constant_val().names(f);
        match self {
            ConstantInfo::AxiomInfo(_) | ConstantInfo::ThmInfo(_) => {}
            ConstantInfo::DefnInfo(_, e, _) => e.names(f),
            ConstantInfo::IndInfo(_, caps) => caps.names(f),
            ConstantInfo::CtorInfo(_, _, _, induct) => f(*induct),
            ConstantInfo::RecInfo(_, _, _, _, rules) => rules.names(f),
        }
    }
}

impl Names for ProjTable {
    fn names(&self, f: &mut dyn FnMut(Name)) {
        f(self.struct_name);
        self.level_params.names(f);
        f(self.ctor);
        self.bodies.names(f);
    }
}

impl Names for Env {
    fn names(&self, f: &mut dyn FnMut(Name)) {
        self.consts.names(f);
        self.tables.names(f);
    }
}

impl Names for MemberShape {
    fn names(&self, f: &mut dyn FnMut(Name)) {
        self.cv_t.names(f);
        self.declared.names(f);
        for (c, _) in &self.ctors {
            c.names(f);
        }
    }
}

impl Names for RecShape {
    fn names(&self, f: &mut dyn FnMut(Name)) {
        self.cv_r.names(f);
        self.rules.names(f);
    }
}

impl Names for BlockShape {
    fn names(&self, f: &mut dyn FnMut(Name)) {
        self.members.names(f);
        self.recs.names(f);
        // A small eliminator's level name is con-leche's anonymous name (`readBlock`).
        if self.large {
            f(self.elim);
        }
        self.res_sort.names(f);
    }
}

impl Names for ClassKey {
    fn names(&self, f: &mut dyn FnMut(Name)) {
        f(self.ind);
        self.lvls.names(f);
        self.ds.names(f);
    }
}

impl Names for ClassSlot {
    fn names(&self, f: &mut dyn FnMut(Name)) {
        match self {
            ClassSlot::Motive(k) => k.names(f),
            ClassSlot::Minor(_, c, _) => f(*c),
        }
    }
}

impl Names for ClassRead {
    fn names(&self, f: &mut dyn FnMut(Name)) {
        self.slots.names(f);
    }
}

impl Names for NestKey {
    fn names(&self, f: &mut dyn FnMut(Name)) {
        f(self.cname);
        self.lvls.names(f);
        self.ds.names(f);
    }
}

impl Names for NestHole {
    fn names(&self, f: &mut dyn FnMut(Name)) {
        self.key.names(f);
    }
}

impl Names for NestCtorNf {
    fn names(&self, f: &mut dyn FnMut(Name)) {
        f(self.ctor);
        self.lvls.names(f);
        self.ds.names(f);
        self.ty.names(f);
    }
}

impl Names for TargetMajor {
    fn names(&self, f: &mut dyn FnMut(Name)) {
        f(self.ind);
        self.lvls.names(f);
        self.ds.names(f);
        for (c, _) in &self.ctors {
            c.names(f);
        }
        self.nfs.names(f);
        self.pfvs.names(f);
    }
}

impl Names for crate::generator::ClassField {
    fn names(&self, _: &mut dyn FnMut(Name)) {}
}

impl Names for crate::generator::ClassCtor {
    fn names(&self, f: &mut dyn FnMut(Name)) {
        self.cv.names(f);
        self.ty_d.names(f);
        self.ty_n.names(f);
    }
}

impl Names for crate::generator::ClassGen {
    fn names(&self, f: &mut dyn FnMut(Name)) {
        self.params.names(f);
        self.cls.names(f);
        self.former_tys.names(f);
        self.slots.names(f);
        self.ctors.names(f);
        self.elim.names(f);
        self.pre.names(f);
    }
}

impl Names for crate::layout::RelaxedWitness {
    fn names(&self, f: &mut dyn FnMut(Name)) {
        self.sort.names(f);
        self.params.names(f);
        self.holes.names(f);
        self.read.names(f);
        self.classes.names(f);
        self.gen.names(f);
        self.tables.names(f);
        self.data.names(f);
        self.gtys.names(f);
        self.gens.names(f);
    }
}

/// The slots a vlean term names (constants and projection owners).
fn vlean_slots(e: &crate::vlean::Expr, f: &mut dyn FnMut(Name)) {
    use crate::vlean::Expr as V;
    match e {
        V::Const(c, _) => f(*c),
        V::Proj(c, _, t) => {
            f(*c);
            vlean_slots(t, f)
        }
        V::FVar(_, t) => vlean_slots(t, f),
        V::App(a, b) | V::Lam(a, b) | V::Pi(a, b) => {
            vlean_slots(a, f);
            vlean_slots(b, f)
        }
        V::LetE(t, v, b) => {
            vlean_slots(t, f);
            vlean_slots(v, f);
            vlean_slots(b, f)
        }
        _ => {}
    }
}

fn constant_slots(c: &crate::block::Constant, f: &mut dyn FnMut(Name)) {
    f(c.index);
    vlean_slots(&c.ty, f);
}

/// Refuses vlean-side inputs whose encoding would not be injective: a slot is encoded as the
/// mirror name `slot` and a formal universe position `j < arity` as `j`, so every slot must lie
/// below `MOTIVE` and every arity at or below it.
pub fn validate_vlean(
    p: &crate::block::PublicBlock,
    src: &crate::layout::Sources,
    groups: &[crate::block::SourceGroup],
) -> Result<(), CheckError> {
    use crate::layout::SourceEntry;
    let mut bad = false;
    let mut slot = |n: Name| bad |= n >= crate::MOTIVE;
    let b = &p.original;
    for m in &b.members {
        constant_slots(&m.former, &mut slot);
        constant_slots(&m.recursor, &mut slot);
        for k in &m.ctors {
            constant_slots(&k.constant, &mut slot);
            vlean_slots(&k.rhs, &mut slot);
        }
    }
    for r in &p.auxiliary {
        constant_slots(&r.constant, &mut slot);
        for row in &r.rules {
            slot(row.ctor);
            vlean_slots(&row.rhs, &mut slot);
        }
    }
    let group = |g: &crate::block::SourceGroup, slot: &mut dyn FnMut(Name)| {
        for m in &g.members {
            constant_slots(&m.former, slot);
            m.ctors.iter().for_each(|c| constant_slots(c, slot));
        }
    };
    for g in groups {
        group(g, &mut slot);
    }
    for e in &src.entries {
        slot(e.index());
        vlean_slots(&e.ty(), &mut slot);
        match e {
            SourceEntry::Former(g, _) | SourceEntry::Ctor(g, ..) => group(g, &mut slot),
            SourceEntry::Alias(_, t, _) => slot(*t),
            SourceEntry::Definition(_, _, _, body) => vlean_slots(body, &mut slot),
            SourceEntry::TypeOnly(..) => {}
        }
    }
    let arities = [b.num_universes]
        .into_iter()
        .chain(src.entries.iter().map(|e| e.arity()));
    let wide = arities.into_iter().any(|n| n > crate::MOTIVE);
    if bad || wide {
        Err(CheckError::Invalid(
            "a slot or universe arity is out of the encoding's range".into(),
        ))
    } else {
        Ok(())
    }
}
