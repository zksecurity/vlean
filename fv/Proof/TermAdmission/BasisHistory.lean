import Proof.TermAdmission.ReservedCoverage
import Proof.TermAdmission.QuotientSound
import Proof.TermAdmission.ProofReuse

set_option autoImplicit false
namespace VLean.TermAdmission.SmallBasis
open Core Core.Admission CoreSoundness
open ConLeche.Model
open ConLeche.SetTheory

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

def PointNames : List ConLeche.Name :=
  [.str .anonymous "optParam", .str .anonymous "outParam", .str .anonymous "semiOutParam",
    ConLeche.eagerReduceName,ConLeche.quotSoundName]

private theorem pointInstall {k : ConLeche.Name} (member : k ∈ PointNames) (off : k ≠ ConLeche.quotSoundName) :
    PointInstallName k ∧ env.find? k = none := by
  simp only [PointNames,List.mem_cons,List.mem_nil_iff,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | eq
  all_goals first | exact (off eq).elim | exact ⟨PointInstallName.wrapper (by decide),rfl⟩

private theorem pointMatchProtected {h : Reserved.History} {p : Point}
    (ok : Reserved.pointMatches h p = true) : p.name ∈ Reserved.protectedNames := by
  apply Classical.byContradiction
  intro off
  have ne (k : ConLeche.Name) (pin : k ∈ Reserved.protectedNames) : p.name ≠ k := fun eq => off (eq.symm ▸ pin)
  have empty : Reserved.record p.name = none := by
    simp only [Reserved.record,ne (.str .anonymous "optParam") (by decide),ne (.str .anonymous "outParam") (by decide),
      ne (.str .anonymous "semiOutParam") (by decide),ne ConLeche.eagerReduceName (by decide),
      ne ConLeche.quotSoundName (by decide),or_self,ite_false]
  simp [Reserved.pointMatches,empty] at ok

/-- At each prefix carry both its model and the remaining sequential premise
under exactly the axiom values chosen so far. The family handler receives
that valuation. Quotient installation uses the same handler as the fixed
valuation fold. -/
theorem buildSequentialOnBasis {V : Type _} [ConLeche.SetTheory V] {xs : List Declaration}
    {final : Families.Context} (hist : Admits xs final)
    (ax : Sequential V xs.reverse [] (fun _ _ => ConLeche.SetTheory.empty))
    (points : ∀ p, Declaration.point p ∈ xs → p.name ∈ Reserved.protectedNames → p.name ∈ PointNames)
    (families : ∀ a, FamilyExtensions V xs a env) (noNested : NoNested xs) :
    ∃ a, Nonempty (HistoryModel V xs final (basisNames xs) a env) := by
  obtain ⟨initial,initialCover⟩ := modeled V
  suffices fold : ∀ {prior before}, Admits prior before → ∀ {rest}, xs.reverse = prior.reverse ++ rest →
      ∃ (a : Nat → List Nat → V) (_ : HistoryModel V prior before (basisNames xs) a env),
        Sequential V rest prior a by
    obtain ⟨a,s,_⟩ := fold hist (rest := []) (by simp)
    exact ⟨a,⟨s⟩⟩
  intro prior before step
  induction step with
  | empty =>
    intro rest order
    have eq : xs.reverse = rest := order
    exact ⟨_,HistoryModel.empty (fun _ _ => historyNamesInjective hist _) _
      initial initialCover,eq ▸ ax⟩
  | @point prior before after p prev _ step ih =>
    intro rest order
    have suffix := prefixSuffix order
    have prevOrder : xs.reverse = prior.reverse ++ .point p :: rest := by
      simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using order
    obtain ⟨a,s,next⟩ := ih prevOrder
    have advance (v : Nat → List Nat → V) (m : HistoryModel V prior before (basisNames xs) v env)
        (real : p.value = .axiomDecl → AxiomMembership m.model.normalize.M (basisNames xs) p (v p.index)) :
        Nonempty (HistoryModel V (.point p :: prior) after (basisNames xs) v env) := by
      by_cases sound : p.name = ConLeche.quotSoundName
      · have pinned : PinnedNames (.point p :: prior) (basisNames xs) := fun _ _ hit keep =>
          historyNamesOnPrefix hist suffix _ hit (List.mem_append_left _ keep)
        have protectedName : p.name ∈ Reserved.protectedNames := by rw [sound]; decide
        have matched : Reserved.pointMatches (canonical prior) p = true := by
          cases step with | admit _ auth => exact auth protectedName
        have hit : canonical (.point p :: prior) p.index = some p.name := by
          simp [canonical,Declaration.constants,List.lookup,matched]
        have member := pinned _ _ hit protectedName
        have fresh : Fresh before p.index := by cases step; assumption
        have vacant := (m.scope p.index fresh).trans
          (show env.find? ((basisNames xs).constant p.index) = none by rw [member,sound]; rfl)
        obtain ⟨ax,len,ty,pre⟩ := m.quotSoundRecord step sound
        simp only [ConLeche.quotPredsOk,Bool.and_eq_true] at pre
        refine m.quotSound prev step sound member pinned vacant ?_
        intro vs hv
        have value := real ax [ConLeche.BasisDSL.uN] vs (by decide) (by simpa using len.symm) hv
        change v p.index vs ∈ˢ evalS m.model.normalize.M
          (ConLeche.Level.assign [ConLeche.BasisDSL.uN] vs)
          (term (declarationNames (basisNames xs) [ConLeche.BasisDSL.uN]) id p.type) at value
        rw [ty] at value
        exact ConLeche.SetTheory.mem_univ_zero
          (quotSoundInProp m.model.normalize pre.1.1 pre.1.2 pre.2 _) value
      · apply pointOnHistory (base := env) hist suffix m step prev real
        intro matched _ blocked
        have protectedName := pointMatchProtected matched
        have present : Declaration.point p ∈ xs := by
          obtain ⟨older,eq⟩ := suffix
          exact eq ▸ List.mem_append_right _ (.head _)
        obtain ⟨safe,absent⟩ := pointInstall (points p present protectedName) sound
        exact (blocked.elim (fun h => h absent) (fun h => h safe)).elim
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
    obtain ⟨installed⟩ := HistoryModel.quotientAt (base := env) hist (prefixSuffix order) s prev step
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

end VLean.TermAdmission.SmallBasis
