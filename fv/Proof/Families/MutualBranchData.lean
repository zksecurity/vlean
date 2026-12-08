import Proof.Families.MutualCallData
import Proof.Families.MutualFrame

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory

/-- Constructor `j` of member `i`: its checked certificate, its opening
readout, and its actual ordered recursive calls, retained together for
recursor installation. Each call keeps its own target member. -/
structure MutualBranchReadout {roles ann Γ b L} (family : MutualFamily roles ann Γ b L)
    (names : Names) (i : Fin b.members.length) (j : Fin b.members[i].ctors.length) where
  certificate : MutualConstructor ann (withTypes Γ b roles b.formers) (withTypes Γ b roles b.entries)
    b L b.members[i] (family.memberLayout i).motive b.members[i].ctors[j] (family.constructorLayout i j)
  readout : MutualConstructorReadout ann (withTypes Γ b roles b.formers) (withTypes Γ b roles b.entries)
    b L i b.members[i] (family.memberLayout i).motive b.members[i].ctors[j] (family.constructorLayout i j) names
  infos : List (MutualCallInfo ann (withTypes Γ b roles b.formers) b L.params L.prefixVars L.motives
    (max (arrayFvb (family.constructorLayout i j).fields) (arrayFvb L.prefixVars)))
  hypotheses : infos.map MutualCallInfo.hypothesis = (family.constructorLayout i j).hyps
  calls : infos.map MutualCallInfo.call = (family.constructorLayout i j).calls
  fields : infos.map MutualCallInfo.field = (family.constructorLayout i j).recursiveFields
  aligned : MutualCallsAligned (family.constructorLayout i j).fields (family.constructorLayout i j).domains
    (family.constructorLayout i j).walked infos

theorem MutualFamily.branchReadout {roles ann Γ b L} (family : MutualFamily roles ann Γ b L)
    (names : Names) (injective : Function.Injective names.constant)
    (closed : ∀ member ∈ b.members, ∀ c ∈ member.ctors, Closed b.numUniverses c.type)
    (i : Fin b.members.length) (j : Fin b.members[i].ctors.length) :
    Nonempty (MutualBranchReadout family names i j) := by
  have certificate := family.constructorAt i j
  have ordered : OrderedBinders L.prefixVars :=
    (orderedOfLocals (family.memberAt i).recursor.localOrder).left.left
  obtain ⟨readout⟩ := certificate.openingReadout i (List.getElem?_eq_getElem i.isLt) ordered names injective
    (closed _ (List.getElem_mem i.isLt) _ (List.getElem_mem j.isLt))
  obtain ⟨infos,hypotheses,calls,fields,aligned⟩ := certificate.fold.callReadout
  exact ⟨⟨certificate,readout,infos,hypotheses,calls,fields,aligned⟩⟩

variable {V : Type _} [ConLeche.SetTheory V]

/-- The generated recursive calls of one branch, in field order, each at
the hole of its own target member. -/
noncomputable def MutualBranchReadout.generated {roles ann Γ b L}
    {family : MutualFamily roles ann Γ b L} {names : Names}
    {i : Fin b.members.length} {j : Fin b.members[i].ctors.length}
    (branch : MutualBranchReadout family names i j)
    (M : ConLeche.Name → List Nat → V) (φ : ConLeche.Name → Nat) (ps fs : List V) : List (GenIh V) :=
  branch.infos.map (fun info => info.generated branch.readout.toMutualOpening M φ ps fs)

/-- The generator reads the checked branch of member `c`, constructor `j`,
and preserves its recursive-field order. Out-of-range keys have no calls. -/
noncomputable def mutualBranchCalls {roles ann Γ b L} {family : MutualFamily roles ann Γ b L} {names : Names}
    (branches : ∀ (i : Fin b.members.length) (j : Fin b.members[i].ctors.length),
      MutualBranchReadout family names i j)
    (M : ConLeche.Name → List Nat → V) (φ : ConLeche.Name → Nat)
    (front : List V) (c j : Nat) (fs : List V) : List (GenIh V) :=
  if hc : c < b.members.length then
    if hj : j < b.members[c].ctors.length then
      (branches ⟨c,hc⟩ ⟨j,hj⟩).generated M φ (front.take b.numParams) fs
    else []
  else []

theorem mutualBranchCalls_at {roles ann Γ b L} {family : MutualFamily roles ann Γ b L} {names : Names}
    (branches : ∀ (i : Fin b.members.length) (j : Fin b.members[i].ctors.length),
      MutualBranchReadout family names i j)
    (M : ConLeche.Name → List Nat → V) (φ : ConLeche.Name → Nat) (front : List V)
    (i : Fin b.members.length) (j : Fin b.members[i].ctors.length) (fs : List V) :
    mutualBranchCalls branches M φ front i j fs = (branches i j).generated M φ (front.take b.numParams) fs := by
  simp [mutualBranchCalls,i.isLt]

end VLean.Core.Families
