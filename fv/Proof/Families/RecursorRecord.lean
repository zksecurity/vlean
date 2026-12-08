import Proof.Families.RuleReferences

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model

def recursorInfo (b : Block) (member : Member) (n : Names) : ConLeche.ConstantInfo :=
  .recInfo (member.recursor.translate n b.recFormals) b.recPrefix b.recPrefix member.isK
    (member.ctors.map (blockRule b n))

theorem Block.recArity (b : Block) : b.recFormals.length = b.numUniverses + b.large.toNat := by
  cases flag : b.large <;> simp [Block.recFormals,flag,familyFormals]

theorem ruleAtOrdinal {b : Block} {member : Member} {n : Names} {rl : ConLeche.RecRule}
    (mem : rl ∈ (member.ctors.map (blockRule b n))) :
    ∃ j : Fin member.ctors.length, rl = blockRule b n member.ctors[j] := by
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp mem
  obtain ⟨i,hi,eq⟩ := List.getElem_of_mem hc
  exact ⟨⟨i,hi⟩,congrArg (blockRule b n) eq.symm⟩

theorem termBounds {n : Names} {b : Block} {e : Expr}
    (c : Closed (b.numUniverses+b.large.toNat) e) :
    let t := term (declarationNames n b.recFormals) id e
    t.hasFvar = false ∧ t.allLevelParamsDefined b.recFormals = true ∧ t.looseBVarsBounded 0 = true := by
  exact ⟨translatedNoFvar _ c.1,templateLevels n _ _ (b.recArity ▸ c.2.2),
    ConLeche.Expr.looseBVarsBounded_iff.mpr (by rw [boundedTerm,c.2.1]; exact Nat.le_refl _)⟩

theorem recordRecursorWFWith {b : Block} {member : Member} (n : Names)
    (rc : Closed (b.numUniverses+b.large.toNat) member.recursor.type)
    (rr : ∀ c ∈ member.ctors, Closed (b.numUniverses+b.large.toNat) c.rhs)
    {E : ConLeche.Env} (wf : ConLeche.EnvWF E)
    (lit : ConLeche.litGuardNames.contains (n.constant member.recursor.index) = false)
    (refs : (member.recursor.translate n b.recFormals).type.constsResolve E = true)
    (syntaxOf : ∀ j : Fin member.ctors.length, let rl := blockRule b n member.ctors[j]
      rl.rhs.constsResolve (E.consC (recursorInfo b member n)) = true ∧ (rl.rhs.stripLams (b.recPrefix+rl.nfields)).isSome = true) :
    ConLeche.EnvWF (E.consC (recursorInfo b member n)) := by
  let ci := recursorInfo b member n
  apply ConLeche.EnvWF.cons (ConLeche.litShapeOk_of_not_lit (c := ci) lit) wf _
    (.of_not_ind (fun _ _ h => nomatch h)) (.of_not_ctor (fun _ _ _ _ h => nomatch h)) ?_
  · have t := termBounds (n := n) rc
    refine ⟨t.1,t.2.1,ConLeche.Expr.constsResolve_mono refs,t.2.2,(fun _ _ _ d => nomatch d),?_⟩
    intro cv major pre k rs same rule mem
    change ConLeche.ConstantInfo.recInfo _ _ _ _ _ = .recInfo cv major pre k rs at same
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := ConLeche.ConstantInfo.recInfo.inj same
    obtain ⟨j,rfl⟩ := ruleAtOrdinal mem
    have rb := termBounds (n := n) (rr _ (List.getElem_mem (l := member.ctors) j.isLt))
    exact ⟨rb.1,rb.2.1,(syntaxOf j).1,rb.2.2,
      fun _ _ nested => nomatch nested⟩
  · intro cv major pre k rs same rule mem
    change ConLeche.ConstantInfo.recInfo _ _ _ _ _ = .recInfo cv major pre k rs at same
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := ConLeche.ConstantInfo.recInfo.inj same
    obtain ⟨j,rfl⟩ := ruleAtOrdinal mem
    exact ⟨Nat.le_refl _,(syntaxOf j).2⟩

theorem recordRecursorWF {b : Block} {member : Member} (n : Names)
    (rc : Closed (b.numUniverses+b.large.toNat) member.recursor.type)
    (rr : ∀ c ∈ member.ctors, Closed (b.numUniverses+b.large.toNat) c.rhs)
    {E : ConLeche.Env} (wf : ConLeche.EnvWF E)
    (lit : ConLeche.litGuardNames.contains (n.constant member.recursor.index) = false)
    (refs : (member.recursor.translate n b.recFormals).type.constsResolve E = true)
    (syntaxOf : ∀ j : Fin member.ctors.length, let rl := blockRule b n member.ctors[j]
      rl.rhs.constsResolve E = true ∧ (rl.rhs.stripLams (b.recPrefix+rl.nfields)).isSome = true) :
    ConLeche.EnvWF (E.consC (recursorInfo b member n)) := by
  exact recordRecursorWFWith n rc rr wf lit refs (fun j =>
    ⟨ConLeche.Expr.constsResolve_mono (syntaxOf j).1,(syntaxOf j).2⟩)

theorem RecursorOpening.Checked.recordWF {ann Γ b member roles} {o : FormerOpening ann Γ b member}
    {r : RecursorOpening o} (h : r.Checked roles) (single : b.members = [member]) (n : Names)
    (rc : Closed (b.numUniverses+b.large.toNat) member.recursor.type)
    (rr : ∀ c ∈ member.ctors, Closed (b.numUniverses+b.large.toNat) c.rhs)
    {E : ConLeche.Env} (wf : ConLeche.EnvWF E)
    (lit : ConLeche.litGuardNames.contains (n.constant member.recursor.index) = false)
    (refs : (member.recursor.translate n b.recFormals).type.constsResolve E = true) :
    ConLeche.EnvWF (E.consC (recursorInfo b member n)) := by
  apply recordRecursorWF n rc rr wf lit refs
  intro j
  obtain ⟨eq⟩ := h.equation j
  exact eq.syntax h single n refs

end VLean.Core.Families
