import Proof.TermAdmission.HistoryInduction

set_option autoImplicit false
namespace VLean.TermAdmission
open Core Core.Admission CoreSoundness
open ConLeche.Model

private theorem prefixSuffix {xs prior rest : List Declaration}
    (order : xs.reverse = prior.reverse ++ rest) : prior <:+ xs :=
  ⟨rest.reverse, by simpa using (congrArg List.reverse order).symm⟩

private theorem unallocated {prior : List Declaration} {before : Families.Context}
    (reaches : Admits prior before) {i : Nat} (fresh : Fresh before i)
    {p : Point} (member : Declaration.point p ∈ prior) : p.index ≠ i := by
  intro eq
  have inHistory : (p.index,p.name) ∈ historyEntries prior :=
    List.mem_flatMap.mpr ⟨.point p,member,List.mem_singleton_self _⟩
  obtain ⟨u,t,q,typed⟩ := (typeInHistory reaches i).mpr ⟨p.name,eq ▸ inHistory⟩
  exact fresh u t q typed

private abbrev namesFor (xs : List Declaration) :=
  historyNames xs (ConLeche.Env.empty.consts.map (·.name))

/-- At each prefix carry both its model and the remaining sequential premise
under exactly the axiom values chosen so far. The family handler receives
that valuation. Quotient installation uses the same handler as the fixed
valuation fold. -/
theorem buildSequentialHistory {V : Type _} [ConLeche.SetTheory V] {xs : List Declaration}
    {final : Families.Context} (hist : Admits xs final)
    (ax : Sequential V xs.reverse [] (fun _ _ => ConLeche.SetTheory.empty))
    (points : ∀ p, Declaration.point p ∈ xs → p.name ∈ Reserved.protectedNames → PointInstallName p.name)
    (families : ∀ a, FamilyExtensions V xs a .empty) (noNested : NoNested xs) :
    ∃ a, Nonempty (HistoryModel V xs final (namesFor xs) a .empty) := by
  suffices fold : ∀ {prior before}, Admits prior before → ∀ {rest}, xs.reverse = prior.reverse ++ rest →
      ∃ (a : Nat → List Nat → V) (_ : HistoryModel V prior before (namesFor xs) a .empty),
        Sequential V rest prior a by
    obtain ⟨a,s,_⟩ := fold hist (rest := []) (by simp)
    exact ⟨a,⟨s⟩⟩
  intro prior before step
  induction step with
  | empty =>
    intro rest order
    have eq : xs.reverse = rest := order
    exact ⟨_,HistoryModel.empty (fun _ _ => historyNamesInjective hist []) _
      EnvModel.base (lfpCover_empty EnvModel.base_lfpBlocks),eq ▸ ax⟩
  | @point prior before after p prev _ step ih =>
    intro rest order
    have suffix := prefixSuffix order
    have prevOrder : xs.reverse = prior.reverse ++ .point p :: rest := by
      simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using order
    obtain ⟨a,s,next⟩ := ih prevOrder
    have advance (v : Nat → List Nat → V) (m : HistoryModel V prior before (namesFor xs) v .empty)
        (real : p.value = .axiomDecl → AxiomMembership m.model.normalize.M (namesFor xs) p (v p.index)) :=
      pointOnHistory (base := .empty) hist suffix m step prev real (by
        intro _ keep blocked
        have protectedName : p.name ∈ Reserved.protectedNames := by simpa [ConLeche.Env.empty] using keep
        have present : Declaration.point p ∈ xs := by
          obtain ⟨older,eq⟩ := suffix
          exact eq ▸ List.mem_append_right _ (.head _)
        exact (blocked.elim (fun h => h rfl) (fun h => h (points p present protectedName))).elim)
    by_cases isAxiom : p.value = .axiomDecl
    · have choose := by simpa only [Sequential, isAxiom, PointValue.body?, Option.isNone, ite_true] using next
      obtain ⟨v,member,remaining⟩ := choose _ _ _ s.normalizedInterprets
      let updated := fun i => if i = p.index then v else a i
      have fresh : Fresh before p.index := by cases step; assumption
      let model := s.withValuation (b := updated) (fun q mem => by
        simp only [updated, ite_eq_right (unallocated prev fresh mem)])
      obtain ⟨installed⟩ := advance updated model (fun _ => by
        simpa only [model, HistoryModel.withValuation, updated, ite_eq_left rfl] using member)
      exact ⟨updated,installed,remaining⟩
    · have bodyPresent : p.value.body?.isNone = false := by cases h : p.value <;> simp_all [PointValue.body?]
      obtain ⟨installed⟩ := advance a s (fun h => (isAxiom h).elim)
      exact ⟨a,installed,by simpa only [Sequential,bodyPresent,Bool.false_eq_true,ite_false] using next⟩
  | @quotient prior before after d prev _ step ih =>
    intro rest order
    have prevOrder : xs.reverse = prior.reverse ++ .quotient d :: rest := by
      simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using order
    obtain ⟨a,s,next⟩ := ih prevOrder
    obtain ⟨installed⟩ := HistoryModel.quotientAt (base := ConLeche.Env.empty) hist (prefixSuffix order) s prev step
    exact ⟨a,installed,by simpa only [Sequential] using next⟩
  | @family prior before after b prev fresh names auth step ih =>
    intro rest order
    have prevOrder : xs.reverse = prior.reverse ++ .family b :: rest := by
      simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using order
    obtain ⟨a,s,next⟩ := ih prevOrder
    obtain ⟨installed⟩ := families a (prefixSuffix order) prev fresh names auth step s
    exact ⟨a,installed,by simpa only [Sequential] using next⟩

  | @nested prior after p c shadow layout aux _ _ _ _ _ _ _ =>
    intro rest order
    exact (noNested.rejectSuffix (prefixSuffix order)).elim

end VLean.TermAdmission
