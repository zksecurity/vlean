import Proof.Families.RecursiveFrame
import Proof.Families.RecursiveCallCrest

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory

/-- The selected constructor certificate, its opening, and its actual
ordered recursive calls are retained together for recursor installation. -/
structure RecursiveBranchReadout {roles ann Γ b member}
    (o : RecursiveFrame roles ann Γ b member) (names : Names) (j : Fin member.ctors.length) where
  minor : Expr
  erased : Bool
  recursive : Bool
  minorAt : o.minors[j.val]? = some minor
  erasureAt : o.erasure[j.val]? = some erased
  recursiveAt : o.recursion[j.val]? = some recursive
  certificate : RecursiveConstructor ann (withTypes Γ b roles b.formers) (withTypes Γ b roles b.entries)
    b member member.ctors[j] o.params (o.params ++ .fvar o.motiveDepth o.motiveType :: o.minors)
    (.fvar o.motiveDepth o.motiveType) minor o.blockLevel erased recursive
  readout : RecursiveConstructorReadout ann (withTypes Γ b roles b.formers) (withTypes Γ b roles b.entries)
    b member member.ctors[j] o.params (o.params ++ .fvar o.motiveDepth o.motiveType :: o.minors)
    (.fvar o.motiveDepth o.motiveType) minor o.blockLevel recursive names
  infos : List (RecursiveCallInfo ann (withTypes Γ b roles b.formers) b member o.params readout.minimumDepth
    (.fvar o.motiveDepth o.motiveType)
    (apps (.const member.recursor.index (universes (b.numUniverses+b.large.toNat) 0))
      (o.params ++ .fvar o.motiveDepth o.motiveType :: o.minors)))
  hypotheses : infos.map RecursiveCallInfo.hypothesis = readout.hypotheses
  calls : infos.map RecursiveCallInfo.call = readout.calls
  fields : infos.map RecursiveCallInfo.field = readout.recursiveFields
  aligned : RecursiveCallsAligned readout.fields readout.fieldDomains readout.walkedDomains infos

theorem RecursiveFrame.branchReadout {roles ann Γ b member} (o : RecursiveFrame roles ann Γ b member)
    (names : Names) (injective : Function.Injective names.constant)
    (closed : ∀ c ∈ member.ctors, Closed b.numUniverses c.type) (j : Fin member.ctors.length) :
    Nonempty (RecursiveBranchReadout o names j) := by
  obtain ⟨minor,erased,minorAt,erasureAt,recursive,recursiveAt,certificate⟩ := o.constructors j
  have ordered := (orderedOfLocals o.recursor.localOrder).left.left
  obtain ⟨readout⟩ := certificate.openingReadout ordered names injective (closed _ (List.getElem_mem ..))
  obtain ⟨infos,hypotheses,calls,fields,aligned⟩ := readout.folded.callReadout
  exact ⟨⟨minor,erased,recursive,minorAt,erasureAt,recursiveAt,certificate,readout,
    infos,hypotheses,calls,fields,aligned⟩⟩

variable {V : Type _} [ConLeche.SetTheory V]

noncomputable def RecursiveBranchReadout.generated {roles ann Γ b member}
    {o : RecursiveFrame roles ann Γ b member} {names : Names} {j : Fin member.ctors.length}
    (branch : RecursiveBranchReadout o names j)
    (M : ConLeche.Name → List Nat → V) (φ : ConLeche.Name → Nat) (ps fs : List V) : List (GenIh V) :=
  branch.infos.map (fun info => info.generated branch.readout.toRecursiveOpening M φ ps fs)

/-- The generator reads one checked constructor branch and preserves
its recursive-field order. Out-of-range branch keys have no calls. -/
noncomputable def recursiveBranchCalls {roles ann Γ b member}
    {o : RecursiveFrame roles ann Γ b member} {names : Names}
    (branches : ∀ j : Fin member.ctors.length, RecursiveBranchReadout o names j)
    (M : ConLeche.Name → List Nat → V) (φ : ConLeche.Name → Nat)
    (front : List V) (c j : Nat) (fs : List V) : List (GenIh V) :=
  if c = 0 then if valid : j < member.ctors.length then
    (branches ⟨j,valid⟩).generated M φ (front.take b.numParams) fs else [] else []

end VLean.Core.Families
