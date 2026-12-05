import Proof.Families.MutualNormalization
import Proof.Families.SharedPreparedParameters
import Proof.Families.SharedIndexUniverses

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness Locality VLean.TermAdmission ConLeche.Model ConLeche.Sem
open ConLeche.SetModel ConLeche.SetTheory ConLeche.SetTheory.Tower

theorem MutualFamily.shape_k {roles ann Γ b L} (family : MutualFamily roles ann Γ b L) (n : Names) :
    (family.shape n).k = b.members.length := by
  simp [MutualFamily.shape,mutualBlock,ConLeche.BlockShape.k]

theorem mutualBlock_lps (b : Block) (n : Names) (normalized : Nat → ConLeche.Expr)
    (result : ConLeche.Level) (h : 0 < b.members.length) :
    (mutualBlock b n normalized result).lps = familyFormals b.numUniverses := by
  obtain ⟨m,rest,eq⟩ := List.exists_cons_of_length_pos h
  simp only [mutualBlock,ConLeche.BlockShape.lps]
  rw [eq]
  simp [List.zipIdx_cons,Constant.translate]

theorem MutualFamily.shape_lps {roles ann Γ b L} (family : MutualFamily roles ann Γ b L) (n : Names) :
    (family.shape n).lps = familyFormals b.numUniverses :=
  mutualBlock_lps _ _ _ _ (by have := family.several; omega)

theorem MutualFamily.shape_member {roles ann Γ b L} (family : MutualFamily roles ann Γ b L) (n : Names)
    (i : Fin b.members.length) :
    (blkMem (family.shape n) i).cvT.type = preparedFormer b n b.members[i].former.type
        (L.params ++ (family.memberLayout i).indices) (family.memberLayout i).result ∧
      (blkMem (family.shape n) i).nIdx = b.members[i].numIndices := by
  unfold MutualFamily.shape
  rw [mutualBlock_memberAt]
  exact ⟨by simp [MutualFamily.normalized,i.isLt],rfl⟩

section
variable {roles : Roles} {ann : Nat → Option Nat} {Γ : Context} {b : Block} {L : MutualLayout}

private theorem sharedEvidence (family : MutualFamily roles ann Γ b L) {V : Type _} [ConLeche.SetTheory V]
    {n : Names} {E : ConLeche.Env} (model : EnvModel V E) (i : Fin b.members.length)
    (context : BinderContext (declarationNames n b.recFormals) emptyWorld L.params)
    (locals : ∀ φ, SharedLocals model.M φ (declarationNames n b.recFormals) emptyWorld ConLeche.σ₀ L.params) :
    let xs := L.params ++ (family.memberLayout i).indices
    let shared := if i.val = 0 then 0 else L.params.length
    shared ≤ b.numParams ∧
    BinderContext (declarationNames n b.recFormals) emptyWorld (xs.take shared) ∧
    (∀ φ, SharedLocals model.M φ (declarationNames n b.recFormals) emptyWorld ConLeche.σ₀ (xs.take shared)) ∧
    (∀ φ, SharedLocals model.M φ (declarationNames n b.recFormals) emptyWorld ConLeche.σ₀ (xs.take b.numParams)) := by
  intro xs shared
  have np := family.paramsCount
  refine ⟨?_,?_,?_,?_⟩
  · unfold shared; split <;> omega
  · unfold shared; split
    · trivial
    · simpa only [xs,List.take_left] using context
  · intro φ; unfold shared; split
    · trivial
    · simpa only [xs,List.take_left] using locals φ
  · intro φ
    rw [← np]
    simpa only [xs,List.take_left] using locals φ

/-- Every member's parameter telescope in the block datum agrees, along
fits, with the common parameters opened by the first member. -/
theorem MutualFamily.parsFitsParameters (family : MutualFamily roles ann Γ b L)
    (fixed : withColumns Γ b roles = Γ)
    (closed : ∀ member ∈ b.members, Closed b.numUniverses member.former.type)
    {V : Type _} [ConLeche.SetTheory V] {n E} (model : EnvModel V E)
    (ag : CoreSoundness.Agreements Γ.1 Γ.2 n E) (owners : OwnersTyped Γ)
    (scope : Locality.Closed Γ.1 Γ.2 (fun i => (E.find? (n.constant i)).isSome = true))
    (fresh : ∀ e ∈ b.entries, E.find? (n.constant e.constant.index) = none)
    (ordinary : ∀ e ∈ b.entries, roles b e.position = none)
    (isorts : List (List ConLeche.Level)) (i : Fin b.members.length) (φ : ConLeche.Name → Nat)
    (ps : List V) :
    FitsS ((BlockData.ofRun model.M (family.shape n) isorts).pars i φ) ps ↔
      FitsS (parameterTele model.M (restrictLv (familyFormals b.numUniverses) φ)
        (declarationNames n b.recFormals) emptyWorld ConLeche.σ₀ L.params) ps := by
  have check := (family.memberAt i).former
  have mem := List.getElem_mem i.isLt
  obtain ⟨opening,_,_⟩ := family.replay fixed closed model ag owners scope fresh ordinary i
  obtain ⟨context,locals⟩ := family.parameterEvidence fixed closed model ag owners scope fresh ordinary
  obtain ⟨_,prior,_,_⟩ := sharedEvidence family model i context locals
  have eq := indexedPreparedParametersShared (closed _ mem) (family.formed _ mem) check.shift opening n
    model ag φ prior (locals _) (w := (family.memberLayout i).result)
  change FitsS (teleS model.M φ b.numParams (blkMem (family.shape n) i).cvT.type) ps ↔ _
  rw [(family.shape_member n i).1,← family.paramsCount]
  exact eq.fitsS_iff

/-- All members' parameter telescopes have the same fits as member 0's. -/
theorem MutualFamily.parsFit (family : MutualFamily roles ann Γ b L)
    (fixed : withColumns Γ b roles = Γ)
    (closed : ∀ member ∈ b.members, Closed b.numUniverses member.former.type)
    {V : Type _} [ConLeche.SetTheory V] {n E} (model : EnvModel V E)
    (ag : CoreSoundness.Agreements Γ.1 Γ.2 n E) (owners : OwnersTyped Γ)
    (scope : Locality.Closed Γ.1 Γ.2 (fun i => (E.find? (n.constant i)).isSome = true))
    (fresh : ∀ e ∈ b.entries, E.find? (n.constant e.constant.index) = none)
    (ordinary : ∀ e ∈ b.entries, roles b e.position = none)
    (isorts : List (List ConLeche.Level)) :
    let D := BlockData.ofRun model.M (family.shape n) isorts
    ∀ c, c < D.k → ∀ (φ : ConLeche.Name → Nat) (ps : List V),
      FitsS (D.pars c φ) ps ↔ FitsS (D.params φ) ps := by
  intro D c hc φ ps
  have hc' : c < b.members.length := by rw [← family.shape_k n]; exact hc
  have zero : 0 < b.members.length := by have := family.several; omega
  have at_ := family.parsFitsParameters fixed closed model ag owners scope fresh ordinary isorts ⟨c,hc'⟩ φ ps
  have at0 := family.parsFitsParameters fixed closed model ag owners scope fresh ordinary isorts ⟨0,zero⟩ φ ps
  exact at_.trans at0.symm

/-- Index bounds of the block datum, for the index sorts chosen from
explicit per-member grades. -/
theorem MutualFamily.indexBoundsAt (family : MutualFamily roles ann Γ b L)
    (fixed : withColumns Γ b roles = Γ)
    (closed : ∀ member ∈ b.members, Closed b.numUniverses member.former.type)
    {V : Type _} [ConLeche.SetTheory V] {n E} (model : EnvModel V E)
    (ag : CoreSoundness.Agreements Γ.1 Γ.2 n E) (owners : OwnersTyped Γ)
    (scope : Locality.Closed Γ.1 Γ.2 (fun i => (E.find? (n.constant i)).isSome = true))
    (fresh : ∀ e ∈ b.entries, E.find? (n.constant e.constant.index) = none)
    (ordinary : ∀ e ∈ b.entries, roles b e.position = none)
    (grade : Fin b.members.length → Level)
    (graded : ∀ i, ∀ a ∈ (family.memberLayout i).indexDomains, ∃ l, HasSort Γ a l ∧
      ∀ n φ, (level n l).eval φ ≤ (level n (grade i)).eval φ) :
    let isorts := (List.finRange b.members.length).map fun i => [preparedLevel b n (grade i)]
    let D := BlockData.ofRun model.M (family.shape n) isorts
    ∀ (φ : ConLeche.Name → Nat) (ps : List V), FitsS (D.params φ) ps →
      ∀ c, c < D.k → TeleIn (D.u c φ) (D.ids c φ ps) := by
  intro isorts D φ ps fit c hc
  have hc' : c < b.members.length := by rw [← family.shape_k n]; exact hc
  let i : Fin b.members.length := ⟨c,hc'⟩
  have check := (family.memberAt i).former
  have mem := List.getElem_mem i.isLt
  obtain ⟨opening,ending,_⟩ := family.replay fixed closed model ag owners scope fresh ordinary i
  obtain ⟨context,locals⟩ := family.parameterEvidence fixed closed model ag owners scope fresh ordinary
  obtain ⟨le,prior,_,paramLocals⟩ := sharedEvidence family model i context locals
  have count : (L.params ++ (family.memberLayout i).indices).length =
      b.numParams + b.members[i].numIndices := by
    rw [List.length_append,check.paramCount,check.indexCount]
  have bounds : ∀ a ∈ ((family.memberLayout i).paramDomains ++ (family.memberLayout i).indexDomains).drop b.numParams,
      ∃ l, HasSort Γ a l ∧ ∀ n φ, (level n l).eval φ ≤ (level n (grade i)).eval φ := by
    rw [← family.paramsCount,← check.paramDomainCount,List.drop_left]
    exact graded i
  have fits : FitsS ((BlockData.ofRun model.M (family.shape n) isorts).pars c φ) ps :=
    (family.parsFit fixed closed model ag owners scope fresh ordinary isorts c hc φ ps).mpr fit
  change FitsS (teleS model.M φ b.numParams (blkMem (family.shape n) i).cvT.type) ps at fits
  rw [(family.shape_member n i).1] at fits
  have bound := normalizedIndexBoundShared count le (family.formed _ mem) (closed _ mem) check.shift
    opening ending bounds n model ag prior paramLocals φ ps fits
  let formals := familyFormals b.numUniverses
  have restriction : restrictLv formals (restrictLv formals φ) = restrictLv formals φ := by
    funext l; by_cases h : l ∈ formals <;> simp [restrictLv,h]
  have changeGrade : (preparedLevel b n (grade i)).eval (restrictLv formals φ) =
      (preparedLevel b n (grade i)).eval φ := by
    unfold preparedLevel
    rw [formalLevel_eval,formalLevel_eval,restriction]
  have sorts : isorts.getD c [] = [preparedLevel b n (grade i)] := by
    simp [isorts,List.getD_eq_getElem?_getD,hc',i]
  have mono : (preparedLevel b n (grade i)).eval φ ≤ D.u c φ := by
    change _ ≤ idxUniv (restrictLv (family.shape n).lps φ) (isorts.getD c [])
    rw [family.shape_lps n,sorts,← changeGrade]
    exact le_idxUniv (List.mem_singleton_self _)
  change TeleIn _ (evalTele model.M φ ConLeche.σ₀ (blkMem (family.shape n) i).nIdx (pushList ps ConLeche.ρ₀)
    (piBody b.numParams (blkMem (family.shape n) i).cvT.type))
  rw [(family.shape_member n i).1,(family.shape_member n i).2]
  exact TeleIn.mono mono bound

/-- Index bounds of the block datum at index sorts chosen from the
replayed index-domain grades. -/
theorem MutualFamily.indexBounds (family : MutualFamily roles ann Γ b L)
    (fixed : withColumns Γ b roles = Γ)
    (closed : ∀ member ∈ b.members, Closed b.numUniverses member.former.type)
    {V : Type _} [ConLeche.SetTheory V] {n E} (model : EnvModel V E)
    (ag : CoreSoundness.Agreements Γ.1 Γ.2 n E) (owners : OwnersTyped Γ)
    (scope : Locality.Closed Γ.1 Γ.2 (fun i => (E.find? (n.constant i)).isSome = true))
    (fresh : ∀ e ∈ b.entries, E.find? (n.constant e.constant.index) = none)
    (ordinary : ∀ e ∈ b.entries, roles b e.position = none) :
    ∃ isorts : List (List ConLeche.Level), isorts.length = b.members.length ∧
      let D := BlockData.ofRun model.M (family.shape n) isorts
      ∀ (φ : ConLeche.Name → Nat) (ps : List V), FitsS (D.params φ) ps →
        ∀ c, c < D.k → TeleIn (D.u c φ) (D.ids c φ ps) := by
  have graded (i : Fin b.members.length) :=
    (family.replay fixed closed model ag owners scope fresh ordinary i).2.2
  refine ⟨_,by simp,family.indexBoundsAt fixed closed model ag owners scope fresh ordinary
    (fun i => Classical.choose (graded i)) (fun i => Classical.choose_spec (graded i))⟩

end

end VLean.Core.Families
