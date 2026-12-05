import Proof.TermAdmission.HistoryModel

set_option autoImplicit false
namespace VLean.TermAdmission
open Core Core.Admission CoreSoundness
open ConLeche.Model

private abbrev naming (xs : List Declaration) (base : ConLeche.Env) :=
  historyNames xs (base.consts.map (·.name))

private abbrev Authenticated (prior : List Declaration) (p : Point) :=
  p.name ∈ Reserved.protectedNames → Reserved.pointMatches (canonical prior) p = true

private theorem currentPoint (prior : List Declaration) (p : Point) :
    canonical (.point p :: prior) p.index =
      if Reserved.pointMatches (canonical prior) p then some p.name else none := by
  simp [canonical,Declaration.constants,List.lookup]

/-- The noncanonical case is fresh for the model by construction. A canonical
point can also use ordinary installation when its name permits it and its
record is absent from the auxiliary environment. -/
theorem pointOnHistory {V : Type _} [ConLeche.SetTheory V] {xs prior final Γ after p a base}
    (hist : Admits xs final) (suffix : (.point p :: prior) <:+ xs)
    (s : HistoryModel V prior Γ (naming xs base) a base)
    (step : PointStep (Authenticated prior) Γ p after) (prev : Admits prior Γ)
    (real : p.value = .axiomDecl → AxiomMembership s.model.normalize.M (naming xs base) p (a p.index))
    (special : Reserved.pointMatches (canonical prior) p = true →
      p.name ∈ Reserved.protectedNames ++ base.consts.map (·.name) →
      (base.find? p.name ≠ none ∨ ¬PointInstallName p.name) →
      Nonempty (HistoryModel V (.point p :: prior) after (naming xs base) a base)) :
    Nonempty (HistoryModel V (.point p :: prior) after (naming xs base) a base) := by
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
    s.point prev step ((s.scope p.index fresh).trans absent) allowed name pinned real
      ps distinct (by simp [ps])
  have present : (p.index,p.name) ∈ historyEntries (.point p :: prior) :=
    List.mem_append_left _ (List.mem_singleton_self _)
  rcases historyNameCases hist suffix present base with ⟨k,hit,keep,id⟩ | ⟨j,num,absent⟩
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

end VLean.TermAdmission
