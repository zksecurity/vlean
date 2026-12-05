import Proof.Families.MutualWalkedAccess
import Proof.Families.MutualCandidateRead
import Proof.Families.MutualResultFrames
import Proof.Families.MutualCallIndexFit
import Proof.Families.RecursiveAccessible

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory
open ConLeche.SetTheory.Tower

/-- Every walked domain reached at a fitting candidate prefix is small. -/
theorem MutualOpening.walkedSmall {b L i member c cl G names}
    (opening : MutualOpening b L i member c cl G names)
    (injective : Function.Injective names.constant) (numParams : L.params.length = b.numParams)
    (closed : (c.toConstant.translate names (familyFormals b.numUniverses)).type.hasFvar = false)
    {V : Type _} [ConLeche.SetTheory V] (M : ConLeche.Name → List Nat → V)
    (normalized : Nat → ConLeche.Expr) (result : ConLeche.Level) (isorts : List (List ConLeche.Level))
    (φ : ConLeche.Name → Nat) (ps : List V) (count : ps.length = b.numParams)
    (candidates : ∀ X, InTupleSpace
      ((BlockData.ofRun M (mutualBlock b names normalized result) isorts).w φ)
      (BlockData.ofRun M (mutualBlock b names normalized result) isorts).toLfp.N
      ((BlockData.ofRun M (mutualBlock b names normalized result) isorts).toLfp.idx φ ps) X →
      Nonempty (MutualCandidateReading opening M normalized result isorts φ ps X))
    {j : Nat} (bound : j < c.numFields) :
    let d := BlockData.ofRun M (mutualBlock b names normalized result) isorts
    let Dom := fun j => evalF M φ (opening.walkedTerm (cl.walked.getD j (.sort .zero)))
    ∀ σ τ, underTeleF Dom (d.nP+d.k) 0 j (liftRel d.nP d.k ps [] (d.toLfp.accRel φ ps)) σ τ →
      SmallAt (d.w φ) (Dom j σ) := by
  intro d Dom σ τ relation nz
  obtain ⟨X,prior,sized,length,frame,prefixFit⟩ := underTeleFCandidatePrefix d.toLfp φ ps Dom
    c.numFields j (Nat.le_of_lt bound) σ τ relation
  obtain ⟨reading⟩ := candidates X sized
  have small := TeleIn.of_teleEq (reading.telescope injective numParams closed count) (reading.fieldBounds ⟨φ,nz⟩)
  have domain := TeleIn.prefixNth small prior (by omega) prefixFit
  rw [teleNth_teleOfDom _ _ 0 c.numFields [] prior prior.length (by omega) rfl,
    Nat.zero_add,List.nil_append,length] at domain
  rw [frame]
  exact mem_tg_of_mem_univ domain

/-- The whole accessibility telescope of a mutual constructor from its
candidate readings alone. -/
theorem MutualOpening.candidateAccessible {b L i member c cl G names}
    (opening : MutualOpening b L i member c cl G names)
    (injective : Function.Injective names.constant) (distinct : (b.members.map (·.former.index)).Nodup)
    (numParams : L.params.length = b.numParams)
    (closed : (c.toConstant.translate names (familyFormals b.numUniverses)).type.hasFvar = false)
    {V : Type _} [ConLeche.SetTheory V] (M : ConLeche.Name → List Nat → V)
    (normalized : Nat → ConLeche.Expr) (result : ConLeche.Level) (isorts : List (List ConLeche.Level))
    (φ : ConLeche.Name → Nat) (ps : List V) (count : ps.length = b.numParams)
    (candidates : ∀ X, InTupleSpace
      ((BlockData.ofRun M (mutualBlock b names normalized result) isorts).w φ)
      (BlockData.ofRun M (mutualBlock b names normalized result) isorts).toLfp.N
      ((BlockData.ofRun M (mutualBlock b names normalized result) isorts).toLfp.idx φ ps) X →
      Nonempty (MutualCandidateReading opening M normalized result isorts φ ps X))
    (Q : Nat → Nat → Prop)
    (levels : ∀ q arity, Q q arity → q < L.params.length + b.members.length)
    (targets : ∀ t (h : t < b.members.length), Q (L.params.length + t) b.members[t].numIndices)
    (pointFree : let d := BlockData.ofRun M (mutualBlock b names normalized result) isorts
      d.w φ ≠ 0 → PtFreeOnF Q (liftRel d.nP d.k ps [] (d.toLfp.accRel φ ps))) :
    let d := BlockData.ofRun M (mutualBlock b names normalized result) isorts
    let Dom := fun j => evalF M φ (opening.walkedTerm (cl.walked.getD j (.sort .zero)))
    TeleAccF (d.w φ) (opening.selectedBound M φ (d.w φ)) Q Dom (d.nP+d.k) 0 c.numFields
      (liftRel d.nP d.k ps [] (d.toLfp.accRel φ ps)) :=
  opening.candidateWalkedAccessible injective distinct numParams closed M normalized result isorts φ ps count
    candidates Q levels targets pointFree
    (fun _ bound => opening.walkedSmall injective numParams closed M normalized result isorts φ ps count
      candidates bound)

/-- Assemble one accessibility bound for the mutual block datum from all
constructor openings and their sized candidate typing models. -/
theorem mutualFitAcc {b : Block} {L : MutualLayout} {Γ : Context} {names : Names}
    (layouts : ∀ (i : Fin b.members.length) (_ : Fin b.members[i].ctors.length), MutualConstructorLayout)
    (openings : ∀ (i : Fin b.members.length) (j : Fin b.members[i].ctors.length),
      MutualOpening b L i b.members[i] b.members[i].ctors[j] (layouts i j) Γ names)
    (injective : Function.Injective names.constant) (distinct : (b.members.map (·.former.index)).Nodup)
    (numParams : L.params.length = b.numParams)
    (closed : ∀ (i : Fin b.members.length) (j : Fin b.members[i].ctors.length),
      (b.members[i].ctors[j].toConstant.translate names (familyFormals b.numUniverses)).type.hasFvar = false)
    {V : Type _} [ConLeche.SetTheory V] (M : ConLeche.Name → List Nat → V)
    (normalized : Nat → ConLeche.Expr) (result : ConLeche.Level) (isorts : List (List ConLeche.Level))
    (φ : ConLeche.Name → Nat) (ps : List V) (count : ps.length = b.numParams)
    (candidates : ∀ (i : Fin b.members.length) (j : Fin b.members[i].ctors.length) X, InTupleSpace
      ((BlockData.ofRun M (mutualBlock b names normalized result) isorts).w φ)
      (BlockData.ofRun M (mutualBlock b names normalized result) isorts).toLfp.N
      ((BlockData.ofRun M (mutualBlock b names normalized result) isorts).toLfp.idx φ ps) X →
      Nonempty (MutualCandidateReading (openings i j) M normalized result isorts φ ps X)) :
    let d := BlockData.ofRun M (mutualBlock b names normalized result) isorts
    ∃ B, SmallAt (d.w φ) B ∧ d.toLfp.FitAcc φ ps B := by
  intro d
  let D := d.toLfp
  let K := b.members.length
  let P := L.params.length
  have members : D.k = K := mutualBlockData_k M b names normalized result isorts
  have universeCount : D.N = K := members
  have parameters : D.nP = P := numParams.symm
  have constructors (c : Nat) (hc : c < K) : D.nctors c = b.members[c].ctors.length := by
    change (blkMem (mutualBlock b names normalized result) c).ctors.length = _
    rw [mutualBlock_memberAt b names normalized result ⟨c,hc⟩]
    simp
  have ctorAt (c : Fin K) (j : Fin b.members[c].ctors.length) :
      b.members[c].ctors[j.val]? = some b.members[c].ctors[j] := List.getElem?_eq_getElem j.isLt
  let Dom : Nat → Nat → Nat → (Nat → V) → V := fun c j =>
    if hc : c < K then
      if hj : j < b.members[c].ctors.length then fun l =>
        evalF M φ ((openings ⟨c,hc⟩ ⟨j,hj⟩).walkedTerm ((layouts ⟨c,hc⟩ ⟨j,hj⟩).walked.getD l (.sort .zero)))
      else fun _ _ => empty
    else fun _ _ => empty
  let ordinary : Nat → Nat → Nat → Bool := fun c j =>
    if hc : c < K then
      if hj : j < b.members[c].ctors.length then
        ordinaryField (layouts ⟨c,hc⟩ ⟨j,hj⟩).fields (layouts ⟨c,hc⟩ ⟨j,hj⟩).recursiveFields
      else fun _ => true
    else fun _ => true
  let bound : Nat → Nat → Nat → (Nat → V) → V := fun c j =>
    if hc : c < K then
      if hj : j < b.members[c].ctors.length then (openings ⟨c,hc⟩ ⟨j,hj⟩).selectedBound M φ (d.w φ)
      else fun _ _ => empty
    else fun _ _ => empty
  let Q : Nat → Nat → Prop := fun q n => ∃ t, ∃ h : t < K, q = P + t ∧ n = b.members[t].numIndices
  have indexCount (t : Nat) (h : t < K) : D.nIdx t = b.members[t].numIndices :=
    mutualBlockData_nIdx M b names normalized result isorts (List.getElem?_eq_getElem h)
  have admissible : ∀ q n, Q q n → D.nP ≤ q ∧ q < D.nP+D.k ∧ D.MemberQ (q-D.nP) n := by
    intro q n h
    obtain ⟨t,ht,rfl,rfl⟩ := h
    rw [parameters,members,Nat.add_sub_cancel_left]
    exact ⟨Nat.le_add_right _ _,by omega,by rw [members]; exact ht,(indexCount t ht).symm⟩
  have levels : ∀ q n, Q q n → q < P + K := by
    intro q n h
    obtain ⟨t,ht,rfl,_⟩ := h
    omega
  have targets : ∀ t (h : t < K), Q (P + t) b.members[t].numIndices := fun t h => ⟨t,h,rfl,rfl⟩
  have free : d.w φ ≠ 0 → PtFreeOnF Q (liftRel D.nP D.k ps [] (D.accRel φ ps)) := by
    intro nz σ τ relation q values h
    obtain ⟨t,ht,rfl,length⟩ := h
    obtain ⟨hs,hs',related,rfl,rfl⟩ := relation
    have atHole : blockFrame D.nP D.k ps hs [] (P + t) = hs.getD t empty := by
      rw [blockFrame_hole (by rw [parameters]; omega) (by rw [parameters,members]; omega),parameters,
        Nat.add_sub_cancel_left]
    rw [atHole]
    exact D.accRel_ptFree (by omega) nz hs hs' related t values
      ⟨by rw [members]; exact ht,by rw [indexCount t ht]; exact length⟩
  apply fitAccOfRecursiveFrames D (by omega) Dom ?_ ordinary bound ?_ ?_ admissible ?_ ?_
  · intro c hc j hj X sized
    have valid : c < K := universeCount ▸ hc
    have validJ : j < b.members[c].ctors.length := constructors c valid ▸ hj
    obtain ⟨reading⟩ := candidates ⟨c,valid⟩ ⟨j,validJ⟩ X sized
    have same := reading.fields injective distinct numParams (closed ⟨c,valid⟩ ⟨j,validJ⟩) count j
      (ctorAt ⟨c,valid⟩ ⟨j,validJ⟩)
    simpa only [Dom,valid,validJ,↓reduceDIte,evalF,D,BlockData.toLfp,BlockData.pre] using same
  · intro c hc j hj l
    have valid : c < K := universeCount ▸ hc
    have validJ : j < b.members[c].ctors.length := constructors c valid ▸ hj
    simp only [bound,ordinary,valid,validJ,↓reduceDIte,parameters,members]
    exact (openings ⟨c,valid⟩ ⟨j,validJ⟩).selectedBoundInvariant injective M φ (d.w φ) l
  · intro c hc j hj l bit
    have valid : c < K := universeCount ▸ hc
    have validJ : j < b.members[c].ctors.length := constructors c valid ▸ hj
    simp only [ordinary,valid,validJ,↓reduceDIte] at bit
    simp only [Dom,ordinary,valid,validJ,↓reduceDIte,parameters,members]
    exact (openings ⟨c,valid⟩ ⟨j,validJ⟩).selectedDomainInvariant injective M φ l bit
  · intro c hc j hj
    have valid : c < K := universeCount ▸ hc
    have validJ : j < b.members[c].ctors.length := constructors c valid ▸ hj
    simp only [Dom,bound,valid,validJ,↓reduceDIte]
    have nf : D.nF c j = b.members[c].ctors[j].numFields :=
      (openings ⟨c,valid⟩ ⟨j,validJ⟩).candidateFieldCount normalized result j (ctorAt ⟨c,valid⟩ ⟨j,validJ⟩) isorts M
    rw [nf]
    exact (openings ⟨c,valid⟩ ⟨j,validJ⟩).candidateAccessible injective distinct numParams
      (closed ⟨c,valid⟩ ⟨j,validJ⟩) M normalized result isorts φ ps count (candidates ⟨c,valid⟩ ⟨j,validJ⟩)
      Q levels targets free
  · intro c hc j hj X Y _ _ fs _ _
    have valid : c < K := universeCount ▸ hc
    have validJ : j < b.members[c].ctors.length := constructors c valid ▸ hj
    exact (openings ⟨c,valid⟩ ⟨j,validJ⟩).resultInvariant injective distinct numParams
      (closed ⟨c,valid⟩ ⟨j,validJ⟩) normalized result j (ctorAt ⟨c,valid⟩ ⟨j,validJ⟩) M isorts φ ps _ _ fs
      (count.trans numParams.symm)

end VLean.Core.Families
