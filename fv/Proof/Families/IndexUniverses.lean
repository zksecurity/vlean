import Proof.Families.FormerDomainBounds
import Proof.Families.ConstructorFields

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory.Tower

/-- At each universe assignment, the checked index domains give a bound for
the normalized former's index telescope at every fitting parameter prefix. -/
theorem normalizedIndexBound {ann : Nat → Option Nat} {Γ : Context} {b : Block} {member : Member} {shifted terminal : Expr} {xs ds : List Expr}
    {result grade : Level} (count : xs.length = b.numParams + member.numIndices)
    (formed : ∃ u, HasSort Γ member.former.type u) (closed : Closed b.numUniverses member.former.type)
    (shift : LInst member.former.type (universes b.numUniverses b.large.toNat) shifted)
    (opening : Opens ann Γ false 0 shifted xs ds terminal) (ending : Reduces Γ terminal (.sort result))
    (bounds : ∀ a ∈ ds.drop b.numParams, ∃ l, HasSort Γ a l ∧
      ∀ n φ, (level n l).eval φ ≤ (level n grade).eval φ)
    (n : Names) {V : Type _} [ConLeche.SetTheory V] {E : ConLeche.Env} (m : EnvModel V E)
    (ag : CoreSoundness.Agreements Γ.1 Γ.2 n E) (φ : ConLeche.Name → Nat) (ps : List V) :
    let T := preparedFormer b n member.former.type xs result
    FitsS (teleS m.M φ b.numParams T) ps →
    TeleIn ((preparedLevel b n grade).eval φ)
      (evalTele m.M φ ConLeche.σ₀ member.numIndices (pushList ps ConLeche.ρ₀) (piBody b.numParams T)) := by
  intro T fp
  let ns := declarationNames n b.recFormals
  let formals := familyFormals b.numUniverses
  let ψ := restrictLv formals φ
  let raw := (member.former.translate n formals).type
  let domains := binderDomains ns emptyWorld xs
  let opened := ConLeche.closeTelescope domains 0 (.sort (level ns result))
  let selected := if (ConLeche.formerResSort raw).isSome then raw else opened
  have bound (a : Expr) (h : a ∈ ds.drop b.numParams) :
      ∃ l, HasSort Γ a l ∧ (level ns l).eval ψ ≤ (level ns grade).eval ψ := by
    obtain ⟨l,s,le⟩ := bounds a h
    exact ⟨l,s,le ns ψ⟩
  have alive := formedShift closed formed shift n m ag ψ
  have prior := agreementsAtFormals (Γ := Γ) ag b.recFormals
  have size : b.numParams ≤ xs.length := by omega
  have tel : BoundedFields ((level ns grade).eval ψ) b.numParams
      (evalTele m.M ψ ConLeche.σ₀ xs.length ConLeche.ρ₀ selected) := by
    unfold selected
    split
    next visible =>
      obtain ⟨k,u,spine⟩ := visibleSpine _ _ visible
      obtain ⟨_,shiftedSpine⟩ := shiftedFormer spine shift
      have canonical := syntacticOpening ⟨_,_,shiftedSpine⟩ opening
      have small := canonical.rawDomainBounds m prior ψ b.numParams _ size alive bound
      change BoundedFields _ _ (evalTele m.M ψ ConLeche.σ₀ xs.length ConLeche.ρ₀ (term ns id shifted)) at small
      rw [translatedShift b n id shift] at small
      exact small
    next _ =>
      have close : CloseOk ConLeche.closeTelescope 0 domains (.sort (level ns result)) := by
        apply closeOk_closeTelescope_of_scoped _ (ConLeche.ScB.sort _ _)
        intro k a mem
        have fact := opening.domainFrames m prior emptyWorld alive.scope alive.frame k a mem
        exact ⟨fact.1,fact.2.1⟩
      have bounds := opening.openDomainBounds m prior ψ b.numParams _ size alive bound
      change BoundedFields _ _ (openTele m.M ψ ConLeche.ρ₀ ConLeche.σ₀ 0 domains) at bounds
      rw [← (evalTele_closeTelescope ConLeche.ρ₀ domains close).1] at bounds
      have len := opening.binderCount ns emptyWorld
      exact len ▸ bounds
  obtain ⟨_,strip,_,_⟩ := normalizeFormer count formed closed shift opening ending n m ag
  have spine : (T.stripPis (b.numParams + member.numIndices)).isSome = true := by
    change (T.stripPis _).isSome = true
    rw [show T.stripPis _ = _ from strip]
    rfl
  have bounded : BoundedFields ((preparedLevel b n grade).eval φ) b.numParams
      (evalTele m.M φ ConLeche.σ₀ (b.numParams+member.numIndices) ConLeche.ρ₀ T) := by
    change BoundedFields _ _ (evalTele _ _ _ _ _ (formalTerm formals selected))
    rw [formalTerm_tele,← count,show (preparedLevel b n grade).eval φ = (level ns grade).eval ψ from
      formalLevel_eval formals φ (level ns grade)]
    exact tel
  exact bounded.afterParams _ _ T ConLeche.ρ₀ ps _ (Rules.stripPis_mono spine (Nat.le_add_right ..)) fp

theorem indexedDatumBounds {ann : Nat → Option Nat} {Γ : Context} {b : Block} {member : Member}
    {shifted terminal : Expr} {xs ds : List Expr} {result grade : Level}
    (count : xs.length = b.numParams + member.numIndices)
    (formed : ∃ u, HasSort Γ member.former.type u) (closed : Closed b.numUniverses member.former.type)
    (shift : LInst member.former.type (universes b.numUniverses b.large.toNat) shifted)
    (opening : Opens ann Γ false 0 shifted xs ds terminal) (ending : Reduces Γ terminal (.sort result))
    (bounds : ∀ a ∈ ds.drop b.numParams, ∃ l, HasSort Γ a l ∧
      ∀ n φ, (level n l).eval φ ≤ (level n grade).eval φ)
    (n : Names) {V : Type _} [ConLeche.SetTheory V] {E : ConLeche.Env} (m : EnvModel V E)
    (ag : CoreSoundness.Agreements Γ.1 Γ.2 n E) :
    let p := singleBlock b member n (preparedFormer b n member.former.type xs result) (preparedLevel b n result)
    let d := BlockData.ofRun m.M p [[preparedLevel b n grade]]
    ∀ φ ps, FitsS (d.params φ) ps → ∀ c, c < d.k → TeleIn (d.u c φ) (d.ids c φ ps) := by
  intro p d φ ps fit c hc
  change c < 1 at hc
  have zero : c = 0 := by omega
  subst c
  have bound := normalizedIndexBound count formed closed shift opening ending bounds n m ag φ ps fit
  let psNames := familyFormals b.numUniverses
  have restriction : restrictLv psNames (restrictLv psNames φ) = restrictLv psNames φ := by
    funext l; by_cases h : l ∈ psNames <;> simp [restrictLv,h]
  have changeGrade : (preparedLevel b n grade).eval (restrictLv psNames φ) = (preparedLevel b n grade).eval φ := by
    unfold preparedLevel
    rw [formalLevel_eval,formalLevel_eval,restriction]
  have mono : (preparedLevel b n grade).eval φ ≤ d.u 0 φ := by
    change _ ≤ idxUniv (restrictLv psNames φ) [preparedLevel b n grade]
    rw [← changeGrade]
    exact le_idxUniv (List.mem_singleton_self _)
  exact TeleIn.mono mono bound

end VLean.Core.Families
