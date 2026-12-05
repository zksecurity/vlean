import Proof.Families.RecursiveSelectedAccess
import Proof.Families.RecursiveResultFrames

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory
open ConLeche.SetTheory.Tower

/-- Assemble one accessibility bound for the actual recursive family
datum from its constructor certificates and their sized candidate
typing models. Functional recursive fields use the same producer as
first-order fields. -/
theorem recursiveFitAcc {b : Block} {member : Member} {Γ : Context} {params : List Expr}
    {level : Level} {names : Names}
    (openings : ∀ j : Fin member.ctors.length, RecursiveOpening b member member.ctors[j] Γ params level names)
    (injective : Function.Injective names.constant) (numParams : params.length = b.numParams)
    (closed : ∀ j : Fin member.ctors.length,
      (member.ctors[j].toConstant.translate names (familyFormals b.numUniverses)).type.hasFvar = false)
    {V : Type _} [ConLeche.SetTheory V] (M : ConLeche.Name → List Nat → V)
    (normal : ConLeche.Expr) (result : ConLeche.Level) (isorts : List (List ConLeche.Level))
    (φ : ConLeche.Name → Nat) (ps : List V) (count : ps.length = b.numParams)
    (candidates : ∀ j : Fin member.ctors.length, ∀ X, InTupleSpace
      ((BlockData.ofRun M (singleBlock b member names normal result) isorts).w φ) 1
      ((BlockData.ofRun M (singleBlock b member names normal result) isorts).toLfp.idx φ ps) X →
      Nonempty (RecursiveCandidateReading (openings j) M normal result isorts φ ps X)) :
    let d := BlockData.ofRun M (singleBlock b member names normal result) isorts
    ∃ B, SmallAt (d.w φ) B ∧ d.toLfp.FitAcc φ ps B := by
  intro d
  let D := d.toLfp
  have members : D.k = 1 := rfl
  have universeCount : D.N = 1 := rfl
  have parameters : D.nP = params.length := numParams.symm
  have constructors : D.nctors 0 = member.ctors.length := by
    change (blkMem (singleBlock b member names normal result) 0).ctors.length = member.ctors.length
    simp [singleBlock,blkMem]
  have fields (j : Fin member.ctors.length) : D.nF 0 j = member.ctors[j].numFields := by
    change (blkCtor (singleBlock b member names normal result) 0 j).2 = _
    simp [singleBlock,blkCtor,blkMem,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem j.isLt]
  have indices : D.nIdx 0 = member.numIndices := rfl
  let Dom : Nat → Nat → Nat → (Nat → V) → V := fun _ j =>
    if h : j < member.ctors.length then fun i =>
      evalF M φ ((openings ⟨j,h⟩).walkedTerm ((openings ⟨j,h⟩).walkedDomains.getD i (.sort .zero)))
    else fun _ _ => empty
  let ordinary : Nat → Nat → Nat → Bool := fun _ j =>
    if h : j < member.ctors.length then
      ordinaryField (openings ⟨j,h⟩).fields (openings ⟨j,h⟩).recursiveFields
    else fun _ => true
  let bound : Nat → Nat → Nat → (Nat → V) → V := fun _ j =>
    if h : j < member.ctors.length then (openings ⟨j,h⟩).selectedBound M φ (d.w φ)
    else fun _ _ => empty
  let Q : Nat → Nat → Prop := fun q n => q = params.length ∧ n = member.numIndices
  have admissible : ∀ q n, Q q n → D.nP ≤ q ∧ q < D.nP+D.k ∧ D.MemberQ (q-D.nP) n := by
    intro q n h
    obtain ⟨rfl,rfl⟩ := h
    rw [parameters,members,Nat.sub_self]
    exact ⟨Nat.le_refl _,by omega,by change 0 < 1 ∧ member.numIndices = member.numIndices; simp⟩
  have free : d.w φ ≠ 0 → PtFreeOnF Q (liftRel D.nP D.k ps [] (D.accRel φ ps)) := by
    intro nz σ τ relation q values h
    obtain ⟨rfl,length⟩ := h
    obtain ⟨hs,hs',related,rfl,rfl⟩ := relation
    have atHole : blockFrame D.nP D.k ps hs [] params.length = hs.getD 0 empty := by
      rw [parameters,members,blockFrame_hole (Nat.le_refl _) (by omega),Nat.sub_self]
    rw [atHole]
    exact D.accRel_ptFree (by omega) nz hs hs' related 0 values
      ⟨by rw [members]; omega,by rw [indices]; exact length⟩
  apply fitAccOfRecursiveFrames D (by omega) Dom ?_ ordinary bound ?_ ?_ admissible ?_ ?_
  · intro c hc j hj X sized
    have zero : c = 0 := by rw [universeCount] at hc; omega
    subst c
    have valid : j < member.ctors.length := constructors ▸ hj
    obtain ⟨reading⟩ := candidates ⟨j,valid⟩ X sized
    have same := reading.fields injective numParams (closed ⟨j,valid⟩) count j
      (List.getElem?_eq_getElem valid)
    simpa only [Dom,dif_pos valid,evalF,D,BlockData.toLfp,BlockData.pre] using same
  · intro c hc j hj i
    have zero : c = 0 := by rw [universeCount] at hc; omega
    subst c
    have valid : j < member.ctors.length := constructors ▸ hj
    simp only [bound,ordinary,dif_pos valid,parameters,members]
    exact (openings ⟨j,valid⟩).selectedBoundInvariant injective M φ (d.w φ) i
  · intro c hc j hj i bit
    have zero : c = 0 := by rw [universeCount] at hc; omega
    subst c
    have valid : j < member.ctors.length := constructors ▸ hj
    simp only [ordinary,dif_pos valid] at bit
    simp only [Dom,ordinary,dif_pos valid,parameters,members]
    exact (openings ⟨j,valid⟩).selectedDomainInvariant injective M φ i bit
  · intro c hc j hj
    have zero : c = 0 := by rw [universeCount] at hc; omega
    subst c
    have valid : j < member.ctors.length := constructors ▸ hj
    simp only [Dom,bound,dif_pos valid]
    rw [fields ⟨j,valid⟩]
    exact (openings ⟨j,valid⟩).walkedAccessible injective numParams (closed ⟨j,valid⟩) M normal result isorts
      φ ps count (candidates ⟨j,valid⟩) Q (fun q n h => by obtain ⟨rfl,_⟩ := h; omega) ⟨rfl,rfl⟩ free
  · intro c hc j hj X Y _ _ fs _ _
    have zero : c = 0 := by rw [universeCount] at hc; omega
    subst c
    have valid : j < member.ctors.length := constructors ▸ hj
    exact (openings ⟨j,valid⟩).resultInvariant injective numParams (closed ⟨j,valid⟩) normal result j
      (List.getElem?_eq_getElem valid) M isorts φ ps _ _ fs (count.trans numParams.symm)

end VLean.Core.Families
