import Proof.TermAdmission.PointStepLift
import Proof.TermAdmission.ReservedPointMatches
import Proof.TermAdmission.BasisHistory
import Proof.TermAdmission.PublicTermModel
import Proof.TermAdmission.PublicHistoryModel
import Proof.TermAdmission.PublicNestedModel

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

private theorem pointInstall {k : ConLeche.Name} (member : k ∈ PointNames) (off : k ≠ ConLeche.quotSoundName) :
    PointInstallName k ∧ env.find? k = none := by
  simp only [PointNames,List.mem_cons,List.mem_nil_iff,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | eq
  all_goals first | exact (off eq).elim | exact ⟨PointInstallName.wrapper (by decide),rfl⟩

/-- The axiom values chosen so far, as `SequentialAxioms` lists them, belong to
the nonstandard axiom points of the prefix: same name, same arity, and the
value read at the point's index of the valuation. -/
def ChosenAt (V : Type _) [ConLeche.SetTheory V] (prior : List Declaration) (a : Nat → List Nat → V)
    (chosen : List (ConLeche.ConstantVal × (List Nat → V))) : Prop :=
  ∀ c ∈ chosen, ∃ p, Declaration.point p ∈ prior ∧ p.value = .axiomDecl ∧
    c.1.name = p.name ∧ c.1.levelParams.length = p.universes ∧ c.2 = a p.index

/-- A prefix model, read at the declared names, takes every chosen value. -/
theorem chosenAgrees {V : Type _} [ConLeche.SetTheory V] {prior Γ n a base}
    (s : HistoryModel V prior Γ n a base) (prev : Admits prior Γ)
    {chosen : List (ConLeche.ConstantVal × (List Nat → V))} (track : ChosenAt V prior a chosen) :
    ∀ c ∈ chosen, ∀ vs, vs.length = c.1.levelParams.length →
      publicValuation V prior n s.model.normalize.M c.1.name vs = c.2 vs := by
  intro c hc vs hv
  obtain ⟨p,mem,isAxiom,name,len,eq⟩ := track c hc
  have key : internalName prior n p.name = n.constant p.index :=
    internalNameAt prev n (List.mem_flatMap.mpr ⟨_,mem,List.mem_singleton_self _⟩)
  obtain ⟨ci,_,_,_,reads⟩ := s.normalizedInterprets.2.2.2.2 p mem
  unfold publicValuation
  rw [name,key,eq]
  have := reads vs (len ▸ hv)
  rw [this]
  simp [isAxiom,PointValue.body?]

/-- A point's type is closed, bounded in its universes and mentions only
earlier constants. -/
theorem pointStepSupported {prior before after p auth} (prev : Admits prior before)
    (step : PointStep auth before p after) :
    Families.Closed p.universes p.type ∧
      References (fun i => ∃ k, (i,k) ∈ historyEntries prior) p.type := by
  cases step with
  | admit _ _ closed _ formed body _ =>
    exact ⟨closed,closedCheckReferences (fun i h => (typeInHistory prev i).mp h)
      formed.choose_spec.1 closed.1⟩

/-- A choice in the public type, read at the public valuation of the prefix,
is a member of the point's type in the prefix model. -/
theorem choiceMembership {V : Type _} [ConLeche.SetTheory V] {prior before after p auth}
    (prev : Admits prior before) (step : PointStep auth before p after) (n : Names)
    (unprotected : NestedUnprotected prior) (pinned : PinnedNames prior n) (M : ConLeche.Name → List Nat → V) (v : List Nat → V)
    (typed : let cv := inputValue (inputNames prior) p.name p.universes p.type
      ∀ vs, vs.length = cv.levelParams.length →
        v vs ∈ˢ ConLeche.Expr.eval (publicValuation V prior n M) (ConLeche.Level.assign cv.levelParams vs)
          ConLeche.σ₀ ConLeche.ρ₀ cv.type) :
    AxiomMembership M n p v := by
  intro ps vs nd len hv
  obtain ⟨closed,refs⟩ := pointStepSupported prev step
  have same := evalInputTerm V prev n unprotected pinned M p.universes ps len nd refs
    (termLevelsDefined _ _ _ (by simpa only [universeNames_length] using closed.2.2)) vs
  change v vs ∈ˢ ConLeche.Expr.eval M (ConLeche.Level.assign ps vs) ConLeche.σ₀ ConLeche.ρ₀
    (term (declarationNames n ps) id p.type)
  rw [← same]
  exact typed vs (by simpa only [inputValue,universeNames_length] using hv)

/-- A family step supplies the newly installed block's readings. The fold
carries every previous block's reading by preservation of the prefix model. -/
def PublicFamilyExtensionsAt (V : Type _) [ConLeche.SetTheory V] (xs : List Declaration)
    (a : Nat → List Nat → V) (base : ConLeche.Env) : Prop :=
  ∀ {prior before after b}, (.family b :: prior) <:+ xs → Admits prior before →
    (∀ e ∈ b.entries, Fresh before e.constant.index) → NewNames prior (.family b) →
    (∀ e ∈ b.entries, e.constant.name ∈ Reserved.protectedNames → Reserved.blockMatches (canonical prior) b = true) →
    Families.FamilyStep (Reserved.roles (canonical prior)) (Reserved.annotations (canonical prior)) before b after →
    ∀ s : HistoryModel V prior before (auxiliaryNames xs base) a base, Keeps base s.env → KeepsTables base s.env →
      ∃ ex : s.Extension (.family b :: prior) after, FamilyIotaReads ex.after.model.normalize (auxiliaryNames xs base) b

abbrev PublicFamilyExtensions (V : Type _) [ConLeche.SetTheory V] (xs : List Declaration)
    (a : Nat → List Nat → V) : Prop := PublicFamilyExtensionsAt V xs a env

/-- The selected auxiliary supplies a point installer. The fold chooses the
axiom values and preserves their readings in each subsequent public prefix. -/
def PublicPointExtensions (V : Type _) [ConLeche.SetTheory V] (xs : List Declaration)
    (base : ConLeche.Env) : Prop :=
  ∀ {prior before after p a}, (.point p :: prior) <:+ xs → Admits prior before →
    PointStep (fun d => d.name ∈ Reserved.protectedNames →
      Reserved.pointMatchesWithAutoParam (nestedBlocks prior) (canonical prior) d = true)
      before p after →
    ∀ s : HistoryModel V prior before (auxiliaryNames xs base) a base,
      (p.name ≠ ConLeche.quotSoundName → p.value = .axiomDecl →
        AxiomMembership s.model.normalize.M (auxiliaryNames xs base) p (a p.index)) →
      (p.name = ConLeche.quotSoundName → ∀ vs, vs.length = p.universes → a p.index vs = ptLeaf V vs) →
      Nonempty (s.Extension (.point p :: prior) after)

/-- The nested installer is independent of the selected auxiliary prelude. -/
def PublicNestedExtensionsAt (V : Type _) [ConLeche.SetTheory V] (xs : List Declaration)
    (a : Nat → List Nat → V) (base : ConLeche.Env) : Prop :=
  ∀ {prior before after p} {src : Families.Nested.PublicCheck.Sources before (sourceGroups prior)}
    {w : Families.Nested.PublicCheck.RelaxedWitness},
    (.nested p :: prior) <:+ xs → Admits prior before →
    Families.Nested.PublicCheck.RelaxedCertificate
      (Reserved.roles (canonical prior)) (Reserved.annotations (canonical prior))
      (sourceGroups prior) before p src w after →
    ∀ s : HistoryModel V prior before (auxiliaryNames xs base) a base,
      Keeps base s.env → s.NestedReady →
    ∃ ex : s.Extension (.nested p :: prior) after,
      StoredNested (auxiliaryNames xs base) ex.after.env p ∧
      NestedIotaReads ex.after.model.normalize (auxiliaryNames xs base) p

abbrev PublicNestedExtensions (V : Type _) [ConLeche.SetTheory V] (xs : List Declaration)
    (a : Nat → List Nat → V) : Prop := PublicNestedExtensionsAt V xs a env

/-- Fold the public axiom premise, starting with a verified auxiliary environment and
carrying the public equation reading from each family installation. -/
theorem buildPublicOnAuxiliaryWithNested {V : Type _} [ConLeche.SetTheory V] {xs : List Declaration}
    {final : Families.Context} (hist : Admits xs final) (ax : AxiomHypothesis V xs)
    {base : ConLeche.Env} (initial : EnvModel V base) (initialCover : LfpCover initial [])
    (points : PublicPointExtensions V xs base)
    (families : ∀ a, PublicFamilyExtensionsAt V xs a base)
    (nested : ∀ a, PublicNestedExtensionsAt V xs a base) (unprotected : NestedUnprotected xs) :
    ∃ (a : Nat → List Nat → V) (s : HistoryModel V xs final (auxiliaryNames xs base) a base), s.Ready ∧ s.NestedReady := by
  suffices fold : ∀ {prior before}, Admits prior before → ∀ {rest}, xs.reverse = prior.reverse ++ rest →
      ∃ (a : Nat → List Nat → V) (chosen : List (ConLeche.ConstantVal × (List Nat → V)))
        (s : HistoryModel V prior before (auxiliaryNames xs base) a base),
        ChosenAt V prior a chosen ∧ SequentialAxioms V rest prior chosen ∧ s.Ready ∧ s.NestedReady ∧ Keeps base s.env ∧ KeepsTables base s.env by
    obtain ⟨a,_,s,_,_,ready,nready,_,_⟩ := fold hist (rest := []) (by simp)
    exact ⟨a,s,ready,nready⟩
  intro prior before step
  induction step with
  | empty =>
    intro rest order
    have eq : xs.reverse = rest := order
    exact ⟨fun _ _ => ConLeche.SetTheory.empty,[],HistoryModel.empty (fun _ _ => historyNamesInjective hist _) _
      initial initialCover,(fun _ h => nomatch h),(by rw [← eq]; exact ax),
      (fun _ h => nomatch h),(fun _ h => nomatch h),(fun _ _ found => found),fun _ _ => rfl⟩
  | @point prior before after p prev _ step ih =>
    intro rest order
    have suffix := prefixSuffix order
    have prevOrder : xs.reverse = prior.reverse ++ .point p :: rest := by
      simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using order
    obtain ⟨a,chosen,s,track,next,ready,nready,basis,keptTables⟩ := ih prevOrder
    have priorSuffix : prior <:+ xs := (List.suffix_cons _ _).trans suffix
    have priorUnprotected : NestedUnprotected prior :=
      fun b mem => unprotected b (priorSuffix.subset mem)
    have publicModel := s.toPublicNested V prev priorUnprotected ready
      (fun q h => (nready q h).1) (fun q h => (nready q h).2)
    have pinnedPrior : PinnedNames prior (auxiliaryNames xs base) := fun _ _ hit keep =>
      historyNamesOnPrefix hist priorSuffix _ hit (List.mem_append_left _ keep)
    -- Write one value at the new index and extend the model, keeping older choices.
    have install (v : List Nat → V)
        (real : p.name ≠ ConLeche.quotSoundName → p.value = .axiomDecl →
          AxiomMembership s.model.normalize.M (auxiliaryNames xs base) p v)
        (soundPt : p.name = ConLeche.quotSoundName → ∀ vs, vs.length = p.universes → v vs = ptLeaf V vs) :
        ∃ a' : Nat → List Nat → V, (∀ q, Declaration.point q ∈ prior → a' q.index = a q.index) ∧
          a' p.index = v ∧ ∃ s' : HistoryModel V (.point p :: prior) after (auxiliaryNames xs base) a' base,
            s'.Ready ∧ s'.NestedReady ∧ Keeps base s'.env ∧ KeepsTables base s'.env := by
      have fresh : Fresh before p.index := by cases step; assumption
      have old (q : Point) (mem : Declaration.point q ∈ prior) :
          (fun i => if i = p.index then v else a i) q.index = a q.index := by
        simp only [ite_eq_right (unallocated prev fresh mem)]
      let model := s.withValuation (b := fun i => if i = p.index then v else a i) (fun q mem => (old q mem).symm)
      refine ⟨fun i => if i = p.index then v else a i,old,by simp,?_⟩
      suffices built : Nonempty (model.Extension (.point p :: prior) after) by
        obtain ⟨ex⟩ := built
        exact ⟨ex.after,ready.cons ex.keep ex.agree (by intro _ impossible; cases impossible),
          nready.cons ex.keep ex.agree (by intro _ impossible; cases impossible),
          (fun k c found => ex.keep k c (basis k c found)),fun k hit => by
        obtain ⟨ci,loc⟩ := Option.isSome_iff_exists.mp hit
        exact (ex.tables k (Option.isSome_iff_exists.mpr ⟨ci,basis k ci loc⟩)).trans (keptTables k hit)⟩
      refine points suffix prev step model ?_ ?_
      · intro sound isAxiom
        simpa only [model,HistoryModel.withValuation,ite_eq_left rfl,ite_true] using real sound isAxiom
      · intro sound vs hv
        simpa only [ite_eq_left rfl,ite_true] using soundPt sound vs hv
    by_cases nonstandard : p.value = .axiomDecl ∧ ¬ StandardAxiom prior p
    · simp only [SequentialAxioms,nonstandard] at next
      have notSound : p.name ≠ ConLeche.quotSoundName := by
        intro sound
        apply nonstandard.2
        have protectedName : p.name ∈ Reserved.protectedNames := by rw [sound]; decide
        have matched : Reserved.pointMatches (canonical prior) p = true := by
          cases step with
          | admit _ auth =>
            exact ReservedPointMatches.old_of_non_auto (by rw [sound]; decide) (auth protectedName)
        exact ⟨nonstandard.1,.inr (.inr ⟨sound,matched⟩)⟩
      obtain ⟨v,typed,remaining⟩ := next _ (publicModel) (chosenAgrees s prev track)
      obtain ⟨a',same,here,installed,reads,nreads,keeps,tables⟩ := install v (fun _ _ => choiceMembership prev step _ priorUnprotected pinnedPrior _ v typed)
        (fun sound => (notSound sound).elim)
      refine ⟨a',_ :: chosen,installed,?_,remaining,reads,nreads,keeps,tables⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl | old
      · exact ⟨p,List.mem_cons_self,nonstandard.1,rfl,by simp [inputValue,universeNames_length],here.symm⟩
      · obtain ⟨q,mem,isAxiom,name,len,eq⟩ := track c old
        exact ⟨q,List.mem_cons_of_mem _ mem,isAxiom,name,len,eq.trans (same q mem).symm⟩
    · have next' : SequentialAxioms V rest (.point p :: prior) chosen := by
        simpa only [SequentialAxioms,nonstandard,ite_false] using next
      by_cases isAxiom : p.value = .axiomDecl
      · have std : StandardAxiom prior p :=
          Classical.byContradiction fun no => nonstandard ⟨isAxiom,no⟩
        by_cases sound : p.name = ConLeche.quotSoundName
        · obtain ⟨a',same,_,installed,reads,nreads,keeps,tables⟩ := install (fun vs => ptLeaf V vs) (fun no => (no sound).elim)
            (fun _ _ _ => rfl)
          refine ⟨a',chosen,installed,?_,next',reads,nreads,keeps,tables⟩
          intro c hc
          obtain ⟨q,mem,ax,name,len,eq⟩ := track c hc
          exact ⟨q,List.mem_cons_of_mem _ mem,ax,name,len,eq.trans (same q mem).symm⟩
        · obtain ⟨v,typed⟩ := PublicStandard.standardAxiom_realizer V _ prior p
            (publicModel) (s.publicEqDenotation V prev priorUnprotected) std sound
          have member := choiceMembership prev step _ priorUnprotected pinnedPrior _ v typed
          obtain ⟨a',same,_,installed,reads,nreads,keeps,tables⟩ := install v (fun _ _ => member) (fun eq => (sound eq).elim)
          refine ⟨a',chosen,installed,?_,next',reads,nreads,keeps,tables⟩
          intro c hc
          obtain ⟨q,mem,ax,name,len,eq⟩ := track c hc
          exact ⟨q,List.mem_cons_of_mem _ mem,ax,name,len,eq.trans (same q mem).symm⟩
      · obtain ⟨a',same,_,installed,reads,nreads,keeps,tables⟩ := install (a p.index) (fun _ h => (isAxiom h).elim)
          (fun sound => (isAxiom (s.quotSoundRecord (step.nonAuto (by rw [sound]; decide)) sound).1).elim)
        refine ⟨a',chosen,installed,?_,next',reads,nreads,keeps,tables⟩
        intro c hc
        obtain ⟨q,mem,ax,name,len,eq⟩ := track c hc
        exact ⟨q,List.mem_cons_of_mem _ mem,ax,name,len,eq.trans (same q mem).symm⟩
  | @quotient prior before after d prev _ step ih =>
    intro rest order
    have prevOrder : xs.reverse = prior.reverse ++ .quotient d :: rest := by
      simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using order
    obtain ⟨a,chosen,s,track,next,ready,nready,basis,keptTables⟩ := ih prevOrder
    obtain ⟨ex⟩ := HistoryModel.quotientAtExtension (base := base) hist (prefixSuffix order) s prev step
    refine ⟨a,chosen,ex.after,?_,(by simpa only [SequentialAxioms] using next),
      ready.cons ex.keep ex.agree (by intro _ impossible; cases impossible),
      nready.cons ex.keep ex.agree (by intro _ impossible; cases impossible),
      (fun k c found => ex.keep k c (basis k c found)),fun k hit => by
        obtain ⟨ci,loc⟩ := Option.isSome_iff_exists.mp hit
        exact (ex.tables k (Option.isSome_iff_exists.mpr ⟨ci,basis k ci loc⟩)).trans (keptTables k hit)⟩
    intro c hc
    obtain ⟨q,mem,ax,name,len,eq⟩ := track c hc
    exact ⟨q,List.mem_cons_of_mem _ mem,ax,name,len,eq⟩
  | @family prior before after b prev fresh names auth step ih =>
    intro rest order
    have prevOrder : xs.reverse = prior.reverse ++ .family b :: rest := by
      simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using order
    obtain ⟨a,chosen,s,track,next,ready,nready,basis,keptTables⟩ := ih prevOrder
    obtain ⟨ex,reading⟩ := families a (prefixSuffix order) prev fresh names auth step s basis keptTables
    refine ⟨a,chosen,ex.after,?_,(by simpa only [SequentialAxioms] using next),
      ready.cons ex.keep ex.agree (fun _ eq => (Declaration.family.inj eq).symm ▸ reading),
      nready.cons ex.keep ex.agree (by intro _ impossible; cases impossible),
      (fun k c found => ex.keep k c (basis k c found)),fun k hit => by
        obtain ⟨ci,loc⟩ := Option.isSome_iff_exists.mp hit
        exact (ex.tables k (Option.isSome_iff_exists.mpr ⟨ci,basis k ci loc⟩)).trans (keptTables k hit)⟩
    intro c hc
    obtain ⟨q,mem,ax,name,len,eq⟩ := track c hc
    exact ⟨q,List.mem_cons_of_mem _ mem,ax,name,len,eq⟩


  | @nested prior before after p src w prev _ _ step ih =>
    intro rest order
    have prevOrder : xs.reverse = prior.reverse ++ .nested p :: rest := by
      simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using order
    obtain ⟨a,chosen,s,track,next,ready,nready,basis,keptTables⟩ := ih prevOrder
    obtain ⟨ex,reading⟩ := nested a (prefixSuffix order) prev step s basis nready
    refine ⟨a,chosen,ex.after,?_,(by simpa only [SequentialAxioms] using next),
      ready.cons ex.keep ex.agree (by intro _ impossible; cases impossible),
      nready.cons ex.keep ex.agree (fun _ eq => (Declaration.nested.inj eq).symm ▸ reading),
      (fun k ci found => ex.keep k ci (basis k ci found)),fun k hit => by
        obtain ⟨ci,loc⟩ := Option.isSome_iff_exists.mp hit
        exact (ex.tables k (Option.isSome_iff_exists.mpr ⟨ci,basis k ci loc⟩)).trans (keptTables k hit)⟩
    intro r hr
    obtain ⟨q,mem,ax,name,len,eq⟩ := track r hr
    exact ⟨q,List.mem_cons_of_mem _ mem,ax,name,len,eq⟩

/-- The auxiliary fold for the currently covered fragment, which excludes nested steps. -/
theorem buildPublicOnAuxiliary {V : Type _} [ConLeche.SetTheory V] {xs : List Declaration}
    {final : Families.Context} (hist : Admits xs final) (ax : AxiomHypothesis V xs)
    {base : ConLeche.Env} (initial : EnvModel V base) (initialCover : LfpCover initial [])
    (points : PublicPointExtensions V xs base)
    (families : ∀ a, PublicFamilyExtensionsAt V xs a base) (noNested : NoNested xs) :
    ∃ (a : Nat → List Nat → V) (s : HistoryModel V xs final (auxiliaryNames xs base) a base), s.Ready := by
  have unused : ∀ a, PublicNestedExtensionsAt V xs a base := by
    intro a prior before after p src w suffix
    exact (noNested.rejectSuffix suffix).elim
  obtain ⟨a,s,ready,_⟩ := buildPublicOnAuxiliaryWithNested hist ax initial initialCover points families unused noNested.unprotected
  exact ⟨a,s,ready⟩

/-- The small-basis instance of the same fold, with a nested installer. -/
theorem buildPublicSequentialWithNested {V : Type _} [ConLeche.SetTheory V] {xs : List Declaration}
    {final : Families.Context} (hist : Admits xs final) (ax : AxiomHypothesis V xs)
    (points : ∀ p, Declaration.point p ∈ xs → p.name ∈ Reserved.protectedNames → p.name ∈ PointNames)
    (families : ∀ a, PublicFamilyExtensions V xs a)
    (nested : ∀ a, PublicNestedExtensions V xs a) (unprotected : NestedUnprotected xs) :
    ∃ (a : Nat → List Nat → V) (s : HistoryModel V xs final (basisNames xs) a env), s.Ready ∧ s.NestedReady := by
  obtain ⟨initial,cover⟩ := modeled V
  apply buildPublicOnAuxiliaryWithNested hist ax initial cover _ families nested unprotected
  intro prior before after p a suffix prev step m real soundPt
  by_cases sound : p.name = ConLeche.quotSoundName
  · have pinned : PinnedNames (.point p :: prior) (basisNames xs) := fun _ _ hit keep =>
      historyNamesOnPrefix hist suffix _ hit (List.mem_append_left _ keep)
    have protectedName : p.name ∈ Reserved.protectedNames := by rw [sound]; decide
    have matched : Reserved.pointMatchesWithAutoParam (nestedBlocks prior) (canonical prior) p = true := by
      cases step with | admit _ auth => exact auth protectedName
    have hit : canonical (.point p :: prior) p.index = some p.name := by
      simp [canonical,Declaration.constants,List.lookup,matched]
    have member := pinned _ _ hit protectedName
    have fresh : Fresh before p.index := by cases step; assumption
    have vacant := (m.scope p.index fresh).trans
      (show env.find? ((basisNames xs).constant p.index) = none by rw [member,sound]; rfl)
    exact m.quotSoundExtension prev (step.nonAuto (by rw [sound]; decide)) sound member pinned vacant (soundPt sound)
  · apply pointOnHistoryExtension (base := env) hist suffix m step prev (real sound)
    intro matched retained blocked
    have protectedName : p.name ∈ Reserved.protectedNames := by
      rcases ReservedPointMatches.cases_of_matches matched with old | auto
      · exact matchedBasisPointProtected old retained
      · rw [ReservedPointMatches.auto_name auto]; decide
    have present : Declaration.point p ∈ xs := by
      obtain ⟨older,eq⟩ := suffix
      exact eq ▸ List.mem_append_right _ (.head _)
    obtain ⟨safe,absent⟩ := pointInstall (points p present protectedName) sound
    exact (blocked.elim (fun h => h absent) (fun h => h safe)).elim

/-- Existing covered histories instantiate the unused nested callback by exclusion. -/
theorem buildPublicSequential {V : Type _} [ConLeche.SetTheory V] {xs : List Declaration}
    {final : Families.Context} (hist : Admits xs final) (ax : AxiomHypothesis V xs)
    (points : ∀ p, Declaration.point p ∈ xs → p.name ∈ Reserved.protectedNames → p.name ∈ PointNames)
    (families : ∀ a, PublicFamilyExtensions V xs a) (noNested : NoNested xs) :
    ∃ (a : Nat → List Nat → V) (s : HistoryModel V xs final (basisNames xs) a env), s.Ready := by
  have unused : ∀ a, PublicNestedExtensions V xs a := by
    intro a prior before after p src w suffix
    exact (noNested.rejectSuffix suffix).elim
  obtain ⟨a,s,ready,_⟩ := buildPublicSequentialWithNested hist ax points families unused noNested.unprotected
  exact ⟨a,s,ready⟩

end VLean.TermAdmission.SmallBasis
