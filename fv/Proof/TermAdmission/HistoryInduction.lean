import Proof.TermAdmission.HistoryModel

set_option autoImplicit false
namespace VLean.TermAdmission
open Core Core.Admission CoreSoundness
open ConLeche.Model

private abbrev naming (xs : List Declaration) (base : ConLeche.Env) :=
  historyNames xs (base.consts.map (·.name))

private abbrev Authenticated (prior : List Declaration) (p : Point) :=
  p.name ∈ Reserved.protectedNames → Reserved.pointMatchesWithAutoParam (nestedBlocks prior) (canonical prior) p = true

private theorem currentPoint (prior : List Declaration) (p : Point) :
    canonical (.point p :: prior) p.index =
      if Reserved.pointMatchesWithAutoParam (nestedBlocks prior) (canonical prior) p then some p.name else none := by
  simp [canonical,Declaration.constants,List.lookup]

/-- The noncanonical case is fresh for the model by construction. A canonical
point can also use ordinary installation when its name permits it and its
record is absent from the auxiliary environment. -/
theorem pointOnHistoryWith {V : Type _} [ConLeche.SetTheory V] {xs prior final Γ after p a base}
    {R : Prop}
    (hist : Admits xs final) (suffix : (.point p :: prior) <:+ xs)
    (s : HistoryModel V prior Γ (naming xs base) a base)
    (step : PointStep (Authenticated prior) Γ p after) (prev : Admits prior Γ)
    (real : p.value = .axiomDecl → AxiomMembership s.model.normalize.M (naming xs base) p (a p.index))
    (fromFresh : Nonempty (s.Extension (.point p :: prior) after) → R)
    (special : Reserved.pointMatchesWithAutoParam (nestedBlocks prior) (canonical prior) p = true →
      p.name ∈ Reserved.protectedNames ++ base.consts.map (·.name) →
      (base.find? p.name ≠ none ∨ ¬PointInstallName p.name) → R) : R := by
  have auth : Authenticated prior p := by cases step; assumption
  have fresh : Fresh Γ p.index := by cases step; assumption
  have pinned : PinnedNames (.point p :: prior) (naming xs base) :=
    fun _ _ hit keep => historyNamesOnPrefix hist suffix _ hit (List.mem_append_left _ keep)
  have name (key : p.name ∈ Reserved.protectedNames) : (naming xs base).constant p.index = p.name :=
    pinned _ _ (by rw [currentPoint,auth key]; rfl) key
  let ps := (List.range p.universes).map (ConLeche.Name.num .anonymous)
  have distinct : ps.Nodup := List.Pairwise.map _ (fun x y ne eq => ne (ConLeche.Name.num.inj eq).2) List.nodup_range
  have freshInstall (absent : base.find? ((naming xs base).constant p.index) = none)
      (allowed : PointInstallName ((naming xs base).constant p.index)) :=
    fromFresh (s.pointExtension prev step ((s.scope p.index fresh).trans absent) allowed name pinned real
      ps distinct (by simp [ps]))
  have present : (p.index,p.name) ∈ (Declaration.point p).constants :=
    List.mem_singleton_self _
  rcases historyNameCases hist suffix present (by intro _ eq; cases eq) base with
    ⟨k,hit,keep,id⟩ | ⟨j,num,absent⟩
  · rw [currentPoint] at hit
    split at hit
    next matched =>
      obtain rfl := Option.some.inj hit
      by_cases existsAlready : base.find? p.name = none
      · by_cases allows : PointInstallName p.name
        · exact freshInstall (id ▸ existsAlready) (id ▸ allows)
        · exact special matched keep (.inr allows)
      · exact special matched keep (.inl existsAlready)
    next => contradiction
  · exact freshInstall absent (num ▸ PointInstallName.numeric j)

theorem pointOnHistoryExtension {V : Type _} [ConLeche.SetTheory V] {xs prior final Γ after p a base}
    (hist : Admits xs final) (suffix : (.point p :: prior) <:+ xs)
    (s : HistoryModel V prior Γ (naming xs base) a base)
    (step : PointStep (Authenticated prior) Γ p after) (prev : Admits prior Γ)
    (real : p.value = .axiomDecl → AxiomMembership s.model.normalize.M (naming xs base) p (a p.index))
    (special : Reserved.pointMatchesWithAutoParam (nestedBlocks prior) (canonical prior) p = true →
      p.name ∈ Reserved.protectedNames ++ base.consts.map (·.name) →
      (base.find? p.name ≠ none ∨ ¬PointInstallName p.name) →
      Nonempty (s.Extension (.point p :: prior) after)) :
    Nonempty (s.Extension (.point p :: prior) after) :=
  pointOnHistoryWith hist suffix s step prev real id special

theorem pointOnHistory {V : Type _} [ConLeche.SetTheory V] {xs prior final Γ after p a base}
    (hist : Admits xs final) (suffix : (.point p :: prior) <:+ xs)
    (s : HistoryModel V prior Γ (naming xs base) a base)
    (step : PointStep (Authenticated prior) Γ p after) (prev : Admits prior Γ)
    (real : p.value = .axiomDecl → AxiomMembership s.model.normalize.M (naming xs base) p (a p.index))
    (special : Reserved.pointMatchesWithAutoParam (nestedBlocks prior) (canonical prior) p = true →
      p.name ∈ Reserved.protectedNames ++ base.consts.map (·.name) →
      (base.find? p.name ≠ none ∨ ¬PointInstallName p.name) →
      Nonempty (HistoryModel V (.point p :: prior) after (naming xs base) a base)) :
    Nonempty (HistoryModel V (.point p :: prior) after (naming xs base) a base) :=
  pointOnHistoryWith hist suffix s step prev real HistoryModel.Extension.nonemptyAfter special

/-- The extension lemma supplied by the installer for the family relation. -/
abbrev FamilyExtensions (V : Type _) [ConLeche.SetTheory V] (xs : List Declaration)
    (a : Nat → List Nat → V) (base : ConLeche.Env) : Prop :=
  ∀ {prior before after b}, (.family b :: prior) <:+ xs → Admits prior before →
      (∀ e ∈ b.entries, Fresh before e.constant.index) → NewNames prior (.family b) →
      (∀ e ∈ b.entries, e.constant.name ∈ Reserved.protectedNames → Reserved.blockMatches (canonical prior) b = true) →
      Families.FamilyStep (Reserved.roles (canonical prior)) (Reserved.annotations (canonical prior)) before b after →
      HistoryModel V prior before (naming xs base) a base →
      Nonempty (HistoryModel V (.family b :: prior) after (naming xs base) a base)

/-- The current model folds are only used on histories without a nested step. -/
def NoNested (xs : List Declaration) : Prop :=
  ∀ p, Declaration.nested p ∉ xs

theorem NoNested.unprotected {xs : List Declaration} (h : NoNested xs) : NestedUnprotected xs :=
  fun p mem => (h p mem).elim

theorem NoNested.rejectSuffix {xs prior : List Declaration} {p : Families.Nested.PublicBlock}
    (h : NoNested xs) (suffix : (.nested p :: prior) <:+ xs) : False := by
  obtain ⟨left,rfl⟩ := suffix
  exact h p (List.mem_append_right _ (.head _))

/-- Induction from the empty *source* with one naming and one auxiliary
environment. The quotient case uses only its admission premises. The point
handler is invoked only for authenticated declarations that already have a
record or require con-leche's special installation laws. -/
theorem buildHistory {V : Type _} [ConLeche.SetTheory V] {xs final a base}
    (hist : Admits xs final) (initial : EnvModel V base) (cover : LfpCover initial [])
    (real : Realizers V xs a)
    (points : ∀ {prior before after p}, (.point p :: prior) <:+ xs → Admits prior before →
      PointStep (Authenticated prior) before p after →
      HistoryModel V prior before (naming xs base) a base →
      Reserved.pointMatchesWithAutoParam (nestedBlocks prior) (canonical prior) p = true →
      p.name ∈ Reserved.protectedNames ++ base.consts.map (·.name) →
      (base.find? p.name ≠ none ∨ ¬PointInstallName p.name) →
      Nonempty (HistoryModel V (.point p :: prior) after (naming xs base) a base))
    (families : FamilyExtensions V xs a base) (noNested : NoNested xs) :
    Nonempty (HistoryModel V xs final (naming xs base) a base) := by
  suffices fold : ∀ {prior Γ}, Admits prior Γ → prior <:+ xs →
      Nonempty (HistoryModel V prior Γ (naming xs base) a base) by
    exact fold hist (List.suffix_refl _)
  intro prior Γ reach
  induction reach with
  | empty => intro _; exact ⟨HistoryModel.empty (fun _ _ => historyNamesInjective hist _) a initial cover⟩
  | @point prior before after p prev _ step ih =>
    intro suf
    obtain ⟨s⟩ := ih ((List.suffix_cons _ _).trans suf)
    have reals : p.value = .axiomDecl → AxiomMembership s.model.normalize.M (naming xs base) p (a p.index) := by
      obtain ⟨later,eq⟩ := suf
      intro ax
      exact real later p prior eq.symm ax _ _ _ s.normalizedInterprets
    exact pointOnHistory hist suf s step prev reals (points suf prev step s)
  | quotient prev _ step ih =>
    intro suf
    obtain ⟨s⟩ := ih ((List.suffix_cons _ _).trans suf)
    exact s.quotientAt hist suf prev step
  | family prev fresh names auth step ih =>
    intro suf
    obtain ⟨s⟩ := ih ((List.suffix_cons _ _).trans suf)
    exact families suf prev fresh names auth step s
  | nested =>
    intro suffix
    exact (noNested.rejectSuffix suffix).elim

/-- A fold with no auxiliary declarations is sufficient for ordinary points,
the four binder wrappers and eagerReduce. Quotient installation remains
available at every step where its preceding Eq read is present. -/
theorem pointQuotientModel {V : Type _} [ConLeche.SetTheory V] {xs Γ a}
    (h : Admits xs Γ) (real : Realizers V xs a)
    (points : ∀ p, Declaration.point p ∈ xs → p.name ∈ Reserved.protectedNames → PointInstallName p.name)
    (noFamilies : ∀ b, Declaration.family b ∉ xs) (noNested : NoNested xs) :
    Nonempty (HistoryModel V xs Γ (naming xs ConLeche.Env.empty) a ConLeche.Env.empty) := by
  apply buildHistory h EnvModel.base (lfpCover_empty EnvModel.base_lfpBlocks) real _ _ noNested
  · intro prior before after p suffix _ _ _ _ names blocked
    obtain ⟨left,rfl⟩ := suffix
    have name : p.name ∈ Reserved.protectedNames := by simpa [ConLeche.Env.empty] using names
    exact (blocked.elim (fun h => h rfl) (fun h => h (points p (List.mem_append_right _ (.head _)) name))).elim
  · intro prior before after b suffix
    obtain ⟨left,rfl⟩ := suffix
    exact (noFamilies b (List.mem_append_right _ (.head _))).elim

theorem ordinaryHistorySound {V : Type _} [ConLeche.SetTheory V] {Γ : Families.Context}
    (h : Admitted Γ) (ordinary : ∀ d ∈ h.declarations, ∃ p, d = .point p ∧ p.name ∉ Reserved.protectedNames)
    (a : Nat → List Nat → V) (real : Realizers V h.declarations a) :
    ∃ (n : Names) (E : ConLeche.Env) (m : EnvModel V E),
      Interprets V h.declarations n E m a ∧ PublishedTypes V Γ n E m ∧
      (∀ φ r, CoreSoundness.FullClaims V Γ.1 Γ.2 n E m φ r) ∧
      ∀ e : Expr, e.fvb = 0 → ¬Core.Check Γ.1 Γ.2 e (.pi (.sort .zero) (.bvar 0)) := by
  obtain ⟨s⟩ := pointQuotientModel h.reaches real (fun p mem protectedName => by
    obtain ⟨q,eq,ordinaryName⟩ := ordinary _ mem
    exact (ordinaryName (Declaration.point.inj eq ▸ protectedName)).elim) (fun b mem => by
    obtain ⟨_,eq,_⟩ := ordinary _ mem
    contradiction) (fun b mem => by
    obtain ⟨_,eq,_⟩ := ordinary _ mem
    contradiction)
  exact ⟨_,s.env,s.model,s.interprets,s.claims⟩

end VLean.TermAdmission
