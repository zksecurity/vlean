//! The names of the nested rule's premises, as `check_relaxed` reports the first that fails.
//! An index names the entry, member, constructor, class or recursor the premise is about, in the
//! order of the list the Lean premise quantifies over.

use crate::Nat;

/// A premise of the nested arm (P), of the source view (S), of the certificate (C) or of an
/// auxiliary judgment (J).
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum PremiseId {
    /// An input names a slot or level position the encoding cannot represent.
    InvalidInput,
    /// `Admitted.lean` `Admits.nested` `names` (`NewNames`): constant `i` of the block reuses an
    /// earlier declared name.
    P2Names(usize),
    /// `Admits.nested` `unprotected`: constant `i` has a protected name.
    P3Unprotected(usize),
    /// `NestedSources.lean` `Sources.distinct`.
    S1Distinct,
    /// `SourceEntry.valid`, entry `i`: `∃ q, before.1.constType e.index e.arity e.type q`.
    S2Typed(usize),
    /// `SourceEntry.valid`, entry `i`: `Syntax e.arity e.type`.
    S2Syntax(usize),
    /// `.former`/`.ctor`: `g ∈ groups`.
    S2Group(usize),
    /// `.former`/`.ctor`: `m ∈ g.members`.
    S2Member(usize),
    /// `.former`: `before.2.indData …`.
    S2IndData(usize),
    /// `.ctor`: `m.ctors[j]? = some c`.
    S2CtorAt(usize),
    /// `.ctor`: `before.2.ctorOf c.index m.former.index j`.
    S2CtorOf(usize),
    /// `.ctor`: `∃ q, before.2.ctorData c.index g.numParams nf q`.
    S2CtorData(usize),
    /// `.definition`: `Syntax arity body`.
    S2BodySyntax(usize),
    /// `.alias`/`.definition`: `before.1.kind i = .definition`.
    S2Kind(usize),
    /// `.alias`/`.definition`: `before.1.natOpClass i = 0`.
    S2NatOp(usize),
    /// `.alias`/`.definition`: `before.1.eliminator i = false`.
    S2Eliminator(usize),
    /// `.alias`/`.definition`: `∃ q, constType … q ∧ constValue … q`.
    S2Value(usize),
    /// `Sources.complete`: former entry `i` lacks its constructor at position `j`.
    S3Complete(usize, Nat),
    /// A premise of an auxiliary judgment: the Lean judgment, its constructor (empty for a
    /// judgment that is a definition) and the premise's binder name, or `conclusion` when the
    /// judged values do not have the constructor's conclusion form.
    J(&'static str, &'static str, &'static str),
    /// A field of `RelaxedCertificate` (its Lean name), the positions it quantifies over (member,
    /// constructor, class, recursor, rule, … in the Lean order), and the failing premise of the
    /// auxiliary judgment the field reads, if any.
    C(&'static str, Vec<Nat>, Option<Box<PremiseId>>),
}
