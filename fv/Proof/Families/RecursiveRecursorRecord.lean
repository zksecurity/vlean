import Proof.Families.RecursiveRuleSyntax
import Proof.Families.RecursorRecord

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model

def recursiveRecursorInfo (b : Block) (member : Member) (n : Names) : ConLeche.ConstantInfo :=
  .recInfo (member.recursor.translate n b.recFormals) (b.recPrefix+member.numIndices) b.recPrefix member.isK
    (member.ctors.map (blockRule b n))

/-- The selected recursive equations form a well-formed recursor record.
Their recursive self references are resolved in the extended environment. -/
theorem RecursiveFrame.recordWF {ann Γ b member roles} (o : RecursiveFrame roles ann Γ b member) (n : Names)
    (branches : ∀ j : Fin member.ctors.length, RecursiveBranchReadout o n j)
    (single : b.members = [member])
    (rc : Closed (b.numUniverses+b.large.toNat) member.recursor.type)
    (rr : ∀ c ∈ member.ctors, Closed (b.numUniverses+b.large.toNat) c.rhs)
    {E : ConLeche.Env} (wf : ConLeche.EnvWF E)
    (lit : ConLeche.litGuardNames.contains (n.constant member.recursor.index) = false)
    (refs : (member.recursor.translate n b.recFormals).type.constsResolve E = true) :
    ConLeche.EnvWF (E.consC (recursiveRecursorInfo b member n)) := by
  let ci := recursiveRecursorInfo b member n
  have syntaxOf (j : Fin member.ctors.length) :
      (blockRule b n member.ctors[j]).rhs.constsResolve (E.consC ci) = true ∧
      ((blockRule b n member.ctors[j]).rhs.stripLams (b.recPrefix+member.ctors[j].numFields)).isSome = true :=
    (branches j).equationSyntax single (ConLeche.Expr.constsResolve_mono refs) (by
      change ((E.consC ci).find? ci.name).isSome = true
      rw [ConLeche.Env.find?_cons_self]; rfl)
  apply ConLeche.EnvWF.cons (ConLeche.litShapeOk_of_not_lit (c := ci) lit) wf _
    (.of_not_ind (fun _ _ h => nomatch h)) (.of_not_ctor (fun _ _ _ _ h => nomatch h)) ?_
  · have t := termBounds (n := n) rc
    refine ⟨t.1,t.2.1,ConLeche.Expr.constsResolve_mono refs,t.2.2,(fun _ _ _ d => nomatch d),?_⟩
    intro cv major pre k rs same rule mem
    change ConLeche.ConstantInfo.recInfo _ _ _ _ _ = .recInfo cv major pre k rs at same
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := ConLeche.ConstantInfo.recInfo.inj same
    obtain ⟨j,rfl⟩ := ruleAtOrdinal mem
    have bound := termBounds (n := n) (rr _ (List.getElem_mem (l := member.ctors) j.isLt))
    exact ⟨bound.1,bound.2.1,(syntaxOf j).1,bound.2.2,fun _ _ nested => nomatch nested⟩
  · intro cv major pre k rs same rule mem
    change ConLeche.ConstantInfo.recInfo _ _ _ _ _ = .recInfo cv major pre k rs at same
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := ConLeche.ConstantInfo.recInfo.inj same
    obtain ⟨j,rfl⟩ := ruleAtOrdinal mem
    exact ⟨Nat.le_add_right ..,(syntaxOf j).2⟩

end VLean.Core.Families
