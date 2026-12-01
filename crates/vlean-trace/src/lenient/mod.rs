use crate::env::ConstInfo;
#[cfg(feature = "lenient-admission")]
use std::cell::RefCell;

#[cfg(feature = "lenient-admission")]
pub mod cases;
#[cfg(feature = "lenient-admission")]
pub mod export;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Check {
    TypeFormation,
    MutualUniverse,
    TypeParameters,
    ConstructorFormation,
    ConstructorParameters,
    FieldUniverse,
    Positivity,
    ConstructorResult,
    UniformOccurrences,
    ElimOnlyAtZero,
    KTarget,
    RecursorRules,
    RestoredMembers,
    ExportedMembers,
    FreshNames,
    NestedLooseBound,
    LevelEquivalence,

    ForgePlainField,
    ForgeArgumentDomains,
    ForgeIndexOccurrence,
    ForgeApplication,
    ForgeLevelLeq,
    ForgeDefEq,
    ForgeTypeOccurrence,
    ForgeSort,
    ForgeRuleRhs,
    ForgeRestoredTerm,
    ForgeRecursorChecks,
}

#[cfg(feature = "lenient-admission")]
thread_local! {
    static SKIPPED: RefCell<Vec<Check>> = const { RefCell::new(Vec::new()) };
    static GENERATED: RefCell<Option<Vec<ConstInfo>>> = const { RefCell::new(None) };
}

#[cfg(feature = "lenient-admission")]
pub fn with<T>(checks: &[Check], f: impl FnOnce() -> T) -> T {
    struct Reset(Vec<Check>);
    impl Drop for Reset {
        fn drop(&mut self) {
            SKIPPED.with(|s| *s.borrow_mut() = std::mem::take(&mut self.0));
        }
    }
    let previous = SKIPPED.with(|s| std::mem::replace(&mut *s.borrow_mut(), checks.to_vec()));
    let _reset = Reset(previous);
    f()
}

#[cfg(feature = "lenient-admission")]
pub fn generated<T>(f: impl FnOnce() -> T) -> (T, Vec<ConstInfo>) {
    GENERATED.with(|g| *g.borrow_mut() = Some(Vec::new()));
    let value = f();
    let members = GENERATED
        .with(|g| g.borrow_mut().take())
        .unwrap_or_default();
    (value, members)
}

#[inline(always)]
pub(crate) fn skip(check: Check) -> bool {
    #[cfg(feature = "lenient-admission")]
    {
        SKIPPED.with(|s| s.borrow().contains(&check))
    }
    #[cfg(not(feature = "lenient-admission"))]
    {
        let _ = check;
        false
    }
}

#[inline(always)]
pub(crate) fn capturing() -> bool {
    #[cfg(feature = "lenient-admission")]
    {
        GENERATED.with(|g| g.borrow().is_some())
    }
    #[cfg(not(feature = "lenient-admission"))]
    {
        false
    }
}

#[inline(always)]
pub(crate) fn observe(member: &ConstInfo) {
    #[cfg(feature = "lenient-admission")]
    GENERATED.with(|g| {
        if let Some(members) = g.borrow_mut().as_mut() {
            members.push(member.clone());
        }
    });
    #[cfg(not(feature = "lenient-admission"))]
    let _ = member;
}
