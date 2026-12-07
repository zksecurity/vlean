import Proof.Families.IndexUniverses
import Proof.Families.SharedFormerNormalization

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.SetTheory.Tower

/-- `OpensWith.sharePrefix` from an opening that already shares a shorter prefix. -/
theorem OpensWith.sharePrefixShared {ann Γ raw shared t xs ds z} (opening : Opens ann Γ raw shared t xs ds z)
    (p : Nat) (le : shared ≤ p) (size : p ≤ xs.length) : Opens ann Γ raw p t xs ds z := by
  induction opening generalizing p with
  | nil _ closed =>
    obtain rfl : p = 0 := Nat.eq_zero_of_le_zero size
    exact .nil _ closed
  | @pi t A X B body z d shared xs ds head strip cv ty fresh scope closed inst tail ih =>
    cases p with
    | zero =>
      obtain rfl : shared = 0 := by omega
      exact .pi head strip cv ty fresh scope closed inst tail
    | succ p =>
      simp only [List.length_cons] at size
      exact .pi (shared := p+1) head (fun h => nomatch h) cv ty fresh scope closed inst
        (ih p (by omega) (by omega))

/-- `OpensWith.openDomainBounds` for an opening with a shared prefix, whose
carried annotations are formed by `SharedLocals`. -/
theorem OpensWith.openDomainBoundsShared {ann Γ raw shared t xs ds z} (opening : Opens ann Γ raw shared t xs ds z)
    {V : Type _} [ConLeche.SetTheory V] {n E} (m : EnvModel V E)
    (ag : CoreSoundness.Agreements Γ.1 Γ.2 n E) (φ : ConLeche.Name → Nat)
    (p bound : Nat) (size : p ≤ xs.length) {w : World} {σ : Nat → V}
    (formed : FormedAt m.M φ n w σ t) (params : SharedLocals m.M φ n w σ (xs.take shared))
    (sorts : ∀ a ∈ ds.drop p, ∃ l, HasSort Γ a l ∧ (level n l).eval φ ≤ bound) :
    BoundedFields bound p (openTele m.M φ ConLeche.ρ₀ σ w.depth (binderDomains n w xs)) := by
  induction opening generalizing w σ p with
  | nil =>
    obtain rfl : p = 0 := Nat.eq_zero_of_le_zero size
    trivial
  | @pi t A X B body z d shared xs ds head strip cv typed fresh scope closed inst tail ih =>
    have pi := formed.reduce m ag (head.imp_right And.right)
    have domain := pi.domain
    have x : FormedAt m.M φ n w σ X ∧ ∀ v, v ∈ˢ eval m.M φ σ ConLeche.ρ₀ (term n w.index X) →
        SharedLocals m.M φ n (w.bind d) (setF σ w.depth v) (xs.take (shared-1)) := by
      cases shared with
      | zero => exact ⟨domain.stripped m ag (strip rfl) cv typed,fun _ _ => by simp [SharedLocals]⟩
      | succ k => simpa [SharedLocals] using params
    obtain ⟨equal,next⟩ := pi.openBody m ag x.1 cv fresh.2 scope.2.2.1 inst
    cases p with
    | zero =>
      obtain ⟨l,check,small⟩ := sorts A List.mem_cons_self
      constructor
      · change eval m.M φ σ ConLeche.ρ₀ (term n w.index X) ∈ˢ _
        rw [← equal]
        exact univ_mono small _
          (check.denotation m ag (⟨w.available,w.index,w.depth,w.below,w.ordered⟩ : Reindexing)
            φ σ domain.scope domain.frame domain.leaves).2
      · intro v hv
        exact ih 0 (Nat.zero_le _) (next v hv) (x.2 v hv)
          (fun a ha => sorts a (List.mem_cons_of_mem _ ha))
    | succ p =>
      intro v hv
      exact ih p (Nat.le_of_succ_le_succ size) (next v hv) (x.2 v hv) sorts

/-- `normalizedIndexBound` for an opening that shares at most the
parameters. The prefix's static context and the parameters' local
formation come from the opening that introduced them. -/
theorem normalizedIndexBoundShared {ann : Nat → Option Nat} {Γ : Context} {b : Block} {member : Member}
    {shifted terminal : Expr} {xs ds : List Expr} {result grade : Level} {shared : Nat}
    (count : xs.length = b.numParams + member.numIndices) (le : shared ≤ b.numParams)
    (formed : ∃ u, HasSort Γ member.former.type u) (closed : Closed b.numUniverses member.former.type)
    (shift : LInst member.former.type (universes b.numUniverses b.large.toNat) shifted)
    (opening : Opens ann Γ false shared shifted xs ds terminal) (ending : Reduces Γ terminal (.sort result))
    (bounds : ∀ a ∈ ds.drop b.numParams, ∃ l, HasSort Γ a l ∧
      ∀ n φ, (level n l).eval φ ≤ (level n grade).eval φ)
    (n : Names) {V : Type _} [ConLeche.SetTheory V] {E : ConLeche.Env} (m : EnvModel V E)
    (ag : CoreSoundness.Agreements Γ.1 Γ.2 n E)
    (context : BinderContext (declarationNames n b.recFormals) emptyWorld (xs.take shared))
    (locals : ∀ φ, SharedLocals m.M φ (declarationNames n b.recFormals) emptyWorld ConLeche.σ₀
      (xs.take b.numParams))
    (φ : ConLeche.Name → Nat) (ps : List V) :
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
  have sharedLocals (χ) : SharedLocals m.M χ ns emptyWorld ConLeche.σ₀ (xs.take shared) := by
    have h := (locals χ).take shared
    rwa [List.take_take,Nat.min_eq_left le] at h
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
      have small := (canonical.sharePrefixShared b.numParams le size).fieldUniverse m prior _ alive
        (locals ψ) bound
      change BoundedFields _ _ (evalTele m.M ψ ConLeche.σ₀ xs.length ConLeche.ρ₀ (term ns id shifted)) at small
      rw [translatedShift b n id shift] at small
      exact small
    next _ =>
      have close : CloseOk ConLeche.closeTelescope 0 domains (.sort (level ns result)) := by
        apply closeOk_closeTelescope_of_scoped _ (ConLeche.ScB.sort _ _)
        intro k a mem
        have fact := opening.domainFramesShared m prior emptyWorld alive.scope alive.frame context k a mem
        exact ⟨fact.1,fact.2.1⟩
      have bounds := opening.openDomainBoundsShared m prior ψ b.numParams _ size alive (sharedLocals ψ) bound
      change BoundedFields _ _ (openTele m.M ψ ConLeche.ρ₀ ConLeche.σ₀ 0 domains) at bounds
      rw [← (evalTele_closeTelescope ConLeche.ρ₀ domains close).1] at bounds
      have len := opening.binderCount ns emptyWorld
      exact len ▸ bounds
  obtain ⟨_,strip,_,_⟩ := normalizeFormerShared count formed closed shift opening ending n m ag
    context sharedLocals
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

end VLean.Core.Families
