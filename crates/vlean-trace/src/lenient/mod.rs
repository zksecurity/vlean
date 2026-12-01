//! Test-only switches that make the port carry on past one of its acceptance checks for
//! inductive admission, so that the recorder can attempt a certificate for a declaration the
//! kernel rejects (`DESIGN.md` section 11.10, `PORT.md`).
//!
//! The switches are set only through [`with`], which exists only with the cargo feature
//! `lenient-admission`. That feature is enabled only by the dev-dependencies of the trusted
//! checkers' test suites; no binary, example, or library entry point of this crate calls [`with`].
//! Without a [`with`] scope on the current thread every query answers "check", so the default
//! behaviour is unchanged.

use crate::env::ConstInfo;
#[cfg(feature = "lenient-admission")]
use std::cell::RefCell;

#[cfg(feature = "lenient-admission")]
pub mod cases;
#[cfg(feature = "lenient-admission")]
pub mod export;

/// A named acceptance check of `kernel/inductive.cpp` as ported in `crate::inductive`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Check {
    /// `check_inductive_types`: each type is well formed and its telescope ends in a sort.
    TypeFormation,
    /// `check_inductive_types`: every type of a mutual block lives in the same universe.
    MutualUniverse,
    /// `check_inductive_types`: the parameter telescopes of a mutual block agree, and every
    /// type has at least `num_params` binders.
    TypeParameters,
    /// `check_constructors`: a constructor is well typed and each field is a type.
    ConstructorFormation,
    /// `check_constructors`: a constructor's parameter binders agree with the block's.
    ConstructorParameters,
    /// `check_constructors`: each field's universe is at most the result universe.
    FieldUniverse,
    /// `check_positivity`: block occurrences in fields are strictly positive.
    Positivity,
    /// `check_constructors`: the constructor result `is_valid_ind_app` of its own type.
    ConstructorResult,
    /// `check_uniform_ind_occs`: every block occurrence uses the shared parameters.
    UniformOccurrences,
    /// `elim_only_at_universe_zero`: the switch makes the block eliminate into every universe.
    ElimOnlyAtZero,
    /// `init_K_target`: the switch sets the K flag.
    KTarget,
    /// `check_recursors` (the port's type-preservation check of the generated rules).
    RecursorRules,
    /// `add_inductive` after `restore_nested`: the re-check of the restored constructor types,
    /// recursor types and rule right-hand sides of a nested block.
    RestoredMembers,
    /// Comparison of the generated members (types, constructors, recursors, and for a nested
    /// block the restored ones) with the exported members.
    ExportedMembers,
    /// `add_inductive`: member names are fresh and pairwise distinct.
    FreshNames,
    /// `is_nested_inductive_app` / `replace_if_nested`: container parameters of a nested
    /// occurrence contain no loose bound variable.
    NestedLooseBound,
    /// `quick_is_def_eq`: two sorts are equal only when their levels are `is_equivalent`. The
    /// switch makes the port accept any two sorts, so that the recorder attempts a definition
    /// the kernel rejects.
    LevelEquivalence,

    // Recorder switches (`crate::emission`). Where the recorder would refuse a block because a
    // premise of its rule rows cannot hold, it writes the rows a malicious prover would write.
    /// Present a field with block occurrences as plain (`family-hyps-plain`).
    ForgePlainField,
    /// Write a recursive field whose argument domains mention the block (`family-hyps-rec`).
    ForgeArgumentDomains,
    /// Write `IndArgs` with a block occurrence in an index (`ind-args-snoc`).
    ForgeIndexOccurrence,
    /// Write `IndApp` with parameters, universes or index count other than the block's.
    ForgeApplication,
    /// Cite rank 1 as the premise of a false universe inequality, and give one side's normal
    /// form as the common normal form of two inequivalent universes.
    ForgeLevelLeq,
    /// Cite rank 1 as the premise of a false definitional equality of binder domains.
    ForgeDefEq,
    /// Write `adm-family-type` for a type that mentions its block.
    ForgeTypeOccurrence,
    /// Write a family member whose telescope does not end in a sort, at level zero.
    ForgeSort,
    /// Write the exported computation rule instead of the constructed one.
    ForgeRuleRhs,
    /// Write the exported restored term instead of the restoration's result.
    ForgeRestoredTerm,
    /// Cite rank 1 for a generated recursor type that does not check, and leave out each
    /// `recursor-rule` row whose computation check cannot be derived.
    ForgeRecursorChecks,
}

#[cfg(feature = "lenient-admission")]
thread_local! {
    static SKIPPED: RefCell<Vec<Check>> = const { RefCell::new(Vec::new()) };
    static GENERATED: RefCell<Option<Vec<ConstInfo>>> = const { RefCell::new(None) };
}

/// Run `f` with `checks` skipped on this thread. Test-only (feature `lenient-admission`).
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

/// Run `f` and return the members the port generated for comparison with the export, in
/// comparison order (the restored members for a nested block). Test-only.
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

/// Whether [`generated`] is capturing on this thread.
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

/// Record a generated member about to be compared with the export.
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
