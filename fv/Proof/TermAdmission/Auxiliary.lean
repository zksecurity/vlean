import Proof.TermAdmission.HistoryInduction
import Proof.TermAdmission.ProofReuse
import Proof.TermAdmission.ReservedPointMatches

set_option autoImplicit false
namespace VLean.TermAdmission
open Core Core.Admission CoreSoundness
open ConLeche.Model ConLeche.SetTheory

/-- Only records at which a point can authenticate impose a point-reuse
obligation. The two axioms in the canonical library have proposition types. -/
def PointRecordAt (k : ConLeche.Name) (ci : ConLeche.ConstantInfo) : Prop :=
  match Reserved.record k with
  | some (.defnDecl cv v hint) => ci = .defnInfo cv v hint
  | some (.thmDecl cv _) => ci.toConstantVal = cv
  | some (.axiomDecl cv) => ci = .axiomInfo cv ∧
      (cv.type = ConLeche.propextA.type ∨ cv.type = ConLeche.quotSoundA.toConstantVal.type)
  | some (.opaqueDecl ..) => False
  | none =>
    match Reserved.generatedPoints.lookup k with
    | some (.definitionRecord cv rhs) =>
      match ci with
      | .defnInfo cv' rhs' _ => cv' = cv ∧ rhs' = rhs
      | _ => False
    | some (.theoremRecord cv) => ci.toConstantVal = cv
    | some (.axiomRecord _) | some (.opaqueRecord ..) => False
    | none => k ≠ Reserved.autoParamName
  | _ => True

instance (k : ConLeche.Name) (ci : ConLeche.ConstantInfo) : Decidable (PointRecordAt k ci) := by
  unfold PointRecordAt
  split <;> try infer_instance
  split <;> try infer_instance
  split <;> infer_instance

/-- Finite data comparison for a checker output. Its truth is independent
of both the axiom valuation and the choice of a covered model. -/
def pointRecordsOK (E : ConLeche.Env) : Bool :=
  (E.find? .anonymous).isNone && E.consts.all fun ci =>
    decide (ci.toConstantVal.levelParams.Nodup ∧ PointRecordAt ci.name ci)

/-- Data used when the induction starts in an environment containing
canonical declarations. A matched theorem only needs the original statement. -/
structure CanonicalAuxiliary (V : Type _) [ConLeche.SetTheory V] where
  env : ConLeche.Env
  model : EnvModel V env
  cover : LfpCover model []
  emptyName : env.find? .anonymous = none
  records : ∀ k ci, env.find? k = some ci → ci.toConstantVal.levelParams.Nodup ∧ PointRecordAt k ci

def CanonicalAuxiliary.ofChecks {V : Type _} [ConLeche.SetTheory V] {E : ConLeche.Env}
    (m : EnvModel V E) (cover : LfpCover m []) (ok : pointRecordsOK E) : CanonicalAuxiliary V where
  env := E
  model := m
  cover := cover
  emptyName := Option.isNone_iff_eq_none.mp (Bool.and_eq_true_iff.mp ok).1
  records := by
    intro k ci found
    have facts := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 ci (ConLeche.Env.find?_mem found)
    rw [← ConLeche.Env.find?_name found]
    exact of_decide_eq_true facts

/-- Unprotected points and the closed wrappers can start with the empty
auxiliary model. Their theorem uses the same induction as a reserved basis. -/
noncomputable def CanonicalAuxiliary.empty (V : Type _) [ConLeche.SetTheory V] : CanonicalAuxiliary V :=
  .ofChecks EnvModel.base (lfpCover_empty EnvModel.base_lfpBlocks) rfl

private theorem proofType {V : Type _} [ConLeche.SetTheory V] {E : ConLeche.Env} (m : EnvModel V E)
    {t : ConLeche.Expr} (resolved : t.constsResolve E)
    (shape : t = ConLeche.propextA.type ∨ t = ConLeche.quotSoundA.toConstantVal.type)
    (φ : ConLeche.Name → Nat) : evalS m.M φ t ∈ˢ (ConLeche.SetTheory.univ 0 : V) := by
  rcases shape with rfl | rfl
  · apply propextInProp m _ φ
    have := ConLeche.Expr.constsResolve_getAppFn (ConLeche.Expr.constsResolve_piResult resolved)
    exact this
  · open ConLeche.BasisDSL in
      simp only [ConLeche.quotSoundA,ConLeche.ConstantInfo.toConstantVal,ConLeche.quotRel,
        piI,piA,ap3,ap2,cnst,bv,srt,prop,ConLeche.Expr.constsResolve,
        Bool.and_eq_true,true_and,and_true] at resolved
    exact quotSoundInProp m resolved.1.1.1 resolved.1.1.2 resolved.1.2 φ

/-- Dispatch an authenticated stored point by its original declaration kind.
Fresh points and quotient members are dispatched by the general history fold. -/
theorem CanonicalAuxiliary.storedPointExtension {V : Type _} [ConLeche.SetTheory V] (base : CanonicalAuxiliary V)
    {xs prior final Γ after p a auth} (hist : Admits xs final) (suffix : (.point p :: prior) <:+ xs)
    (prev : Admits prior Γ) (step : PointStep auth Γ p after)
    (s : HistoryModel V prior Γ (historyNames xs (base.env.consts.map (·.name))) a base.env)
    (real : p.value = .axiomDecl → AxiomMembership s.model.M
      (historyNames xs (base.env.consts.map (·.name))) p (a p.index))
    (matched : Reserved.pointMatches (canonical prior) p)
    (retain : p.name ∈ Reserved.protectedNames ++ base.env.consts.map (·.name))
    {ci : ConLeche.ConstantInfo} (hit : base.env.find? p.name = some ci) :
    Nonempty (s.Extension (.point p :: prior) after) := by
  let n := historyNames xs (base.env.consts.map (·.name))
  have pinned : PinnedNames (.point p :: prior) n := fun _ _ h hk =>
    historyNamesOnPrefix hist suffix _ h (List.mem_append_left _ hk)
  have member : n.constant p.index = p.name :=
    historyNamesOnPrefix hist suffix _ (by
      have m' := ReservedPointMatches.of_old (prior := nestedBlocks prior) matched
      simp [canonical,Declaration.constants,List.lookup,m']) retain
  have fresh : Fresh Γ p.index := by cases step; assumption
  have kept : s.env.find? p.name = base.env.find? p.name := member ▸ s.scope p.index fresh
  have found : s.env.find? (n.constant p.index) = some ci := member ▸ kept.trans hit
  have names := fun i k (h : canonical prior i = some k) (hc : (base.env.find? k).isSome = true) =>
    historyNamesAtStored hist ((List.suffix_cons _ _).trans suffix) base.env h hc
  obtain ⟨nd,data⟩ := base.records _ _ hit
  have resolved := (base.model.wf.consts _ (ConLeche.Env.find?_mem hit)).2.2.1
  cases fixture : Reserved.record p.name with
  | none =>
    cases generated : Reserved.generatedPoints.lookup p.name with
    | none =>
      cases v : p.value <;> simp [Reserved.pointMatches,Reserved.generatedPointMatches,fixture,generated,v] at matched
    | some record =>
      cases record with
      | axiomRecord _ | opaqueRecord _ _ => simp [PointRecordAt,fixture,generated] at data
      | theoremRecord cv =>
        have same : ci.toConstantVal = cv := by simpa [PointRecordAt,fixture,generated] using data
        subst cv
        cases v : p.value <;> try (solve |
          simp [Reserved.pointMatches,Reserved.generatedPointMatches,fixture,generated,v] at matched)
        simp only [Reserved.pointMatches,Reserved.generatedPointMatches,fixture,generated,v] at matched
        obtain ⟨len,ty⟩ := matchedTypeReading base.emptyName names resolved matched
        exact s.reuseTheoremExtension prev step v pinned (fun _ => member) found len nd ty
      | definitionRecord cv rhs =>
        cases ci <;> simp only [PointRecordAt,fixture,generated] at data
        case defnInfo cv' rhs' hint =>
          obtain ⟨rfl,rfl⟩ := data
          cases v : p.value <;> try (solve |
            simp [Reserved.pointMatches,Reserved.generatedPointMatches,fixture,generated,v] at matched)
          simp only [Reserved.pointMatches,Reserved.generatedPointMatches,fixture,generated,v,Bool.and_eq_true] at matched
          obtain ⟨ag,val⟩ := reuseMatchedDefinitionFields prev step s.model s.agreements v member matched.1
            (beq_iff_eq.mp matched.2) nd base.model base.emptyName names hit kept
          apply s.reuseExtension step pinned ag (kinded := fun k => by simp [v,PointValue.kind] at k)
          intro ci here vs _
          obtain rfl := Option.some.inj (here.symm.trans found)
          simpa only [v,PointValue.body?,ConLeche.ConstantInfo.toConstantVal] using val vs
  | some rec =>
    cases rec with
    | defnDecl cv rhs hint =>
      have same : ci = .defnInfo cv rhs hint := by simpa [PointRecordAt,fixture] using data
      subst ci
      cases v : p.value <;> try (solve | simp [Reserved.pointMatches,fixture,v] at matched)
      exact s.reusePointExtension prev step v matched member pinned fixture nd base.model base.emptyName names hit kept
    | thmDecl cv proof =>
      have same : ci.toConstantVal = cv := by simpa [PointRecordAt,fixture] using data
      subst cv
      cases v : p.value <;> try (solve | simp [Reserved.pointMatches,fixture,v] at matched)
      obtain ⟨len,ty⟩ := matchedStatement base.emptyName names resolved matched (.inr ⟨_,_,fixture,v⟩)
      exact s.reuseTheoremExtension prev step v pinned (fun _ => member) found len nd ty
    | axiomDecl cv =>
      obtain ⟨stored,shape⟩ : ci = .axiomInfo cv ∧ _ := by simpa [PointRecordAt,fixture] using data
      have same : ci.toConstantVal = cv := by rw [stored]; rfl
      subst cv
      cases v : p.value <;> try (solve | simp [Reserved.pointMatches,fixture,v] at matched)
      obtain ⟨len,ty⟩ := matchedStatement base.emptyName names resolved matched (.inl ⟨fixture,v⟩)
      apply s.reuseProofAxiomExtension prev step v pinned (fun _ => member) found len nd ty _ (real v)
        ⟨_, stored⟩
      intro vs _
      change evalS _ _ _ ∈ˢ _
      rw [← ty]
      exact proofType s.model (s.model.wf.consts _ (ConLeche.Env.find?_mem found)).2.2.1 shape _
    | opaqueDecl cv rhs => simp [PointRecordAt,fixture] at data
    | indDecl cs np | quotDecl k cv => cases v : p.value <;> simp [Reserved.pointMatches,fixture,v] at matched

theorem CanonicalAuxiliary.storedPoint {V : Type _} [ConLeche.SetTheory V] (base : CanonicalAuxiliary V)
    {xs prior final Γ after p a auth} (hist : Admits xs final) (suffix : (.point p :: prior) <:+ xs)
    (prev : Admits prior Γ) (step : PointStep auth Γ p after)
    (real : Realizers V (.point p :: prior) a)
    (s : HistoryModel V prior Γ (historyNames xs (base.env.consts.map (·.name))) a base.env)
    (matched : Reserved.pointMatches (canonical prior) p)
    (retain : p.name ∈ Reserved.protectedNames ++ base.env.consts.map (·.name))
    {ci : ConLeche.ConstantInfo} (hit : base.env.find? p.name = some ci) :
    Nonempty (HistoryModel V (.point p :: prior) after (historyNames xs (base.env.consts.map (·.name))) a base.env) :=
  HistoryModel.Extension.nonemptyAfter (base.storedPointExtension hist suffix prev step s
    (fun ax => real [] p prior rfl ax _ s.env s.model s.interprets) matched retain hit)

/-- The arithmetic replay enters once, in the auxiliary argument. Every
authenticated point is either installable directly or present in that
environment. The remaining extension lemma is the family installer. -/
theorem CanonicalAuxiliary.history {V : Type _} [ConLeche.SetTheory V] (base : CanonicalAuxiliary V)
    {xs final a} (hist : Admits xs final) (real : Realizers V xs a)
    (supported : ∀ p, Declaration.point p ∈ xs → p.name ∈ Reserved.protectedNames →
      PointInstallName p.name ∨ (base.env.find? p.name).isSome)
    (family : FamilyExtensions V xs a base.env) (noNested : NoNested xs) :
    Nonempty (HistoryModel V xs final (historyNames xs (base.env.consts.map (·.name))) a base.env) := by
  apply buildHistory hist base.model base.cover real _ family noNested
  intro prior before after p suffix prev step s matched retain blocked
  have prefixReal : Realizers V (.point p :: prior) a := by
    obtain ⟨later,eq⟩ := suffix
    intro pre p post hp
    exact real (later ++ pre) p post (by rw [← eq,hp,List.append_assoc])
  cases hit : base.env.find? p.name with
  | some ci =>
    rcases ReservedPointMatches.cases_of_matches matched with old | auto
    · exact base.storedPoint hist suffix prev step prefixReal s old retain hit
    · -- an `autoParam` point has no stored record: the auxiliary holds none under that name
      exfalso
      have named := ReservedPointMatches.auto_name auto
      have record := (base.records _ ci hit).2
      simp [PointRecordAt, named, ReservedPointMatches.record_auto,
        ReservedPointMatches.generated_auto] at record
  | none =>
    have prot : p.name ∈ Reserved.protectedNames := by
      rcases List.mem_append.mp retain with h | h
      · exact h
      · obtain ⟨ci,mem,eq⟩ := List.mem_map.mp h
        have absent := List.find?_eq_none.mp hit ci mem
        simp [eq] at absent
    obtain ⟨later,eq⟩ := suffix
    have mem : Declaration.point p ∈ xs := eq ▸ List.mem_append_right _ (.head _)
    rcases supported p mem prot with ok | stored
    · exact (blocked.elim (fun h => h hit) (fun h => h ok)).elim
    · simp [hit] at stored

theorem CanonicalAuxiliary.sound {V : Type _} [ConLeche.SetTheory V] (base : CanonicalAuxiliary V)
    {Γ : Families.Context} (h : Admitted Γ) {a} (real : Realizers V h.declarations a)
    (supported : ∀ p, Declaration.point p ∈ h.declarations → p.name ∈ Reserved.protectedNames →
      PointInstallName p.name ∨ (base.env.find? p.name).isSome)
    (family : FamilyExtensions V h.declarations a base.env) (noNested : NoNested h.declarations) :
    ∃ (n : Names) (E : ConLeche.Env) (m : EnvModel V E),
      Interprets V h.declarations n E m a ∧ PublishedTypes V Γ n E m ∧
      (∀ φ r, CoreSoundness.FullClaims V Γ.1 Γ.2 n E m φ r) ∧
      ∀ e : Expr, e.fvb = 0 → ¬Core.Check Γ.1 Γ.2 e (.pi (.sort .zero) (.bvar 0)) := by
  obtain ⟨s⟩ := base.history h.reaches real supported family noNested
  exact ⟨_,s.env,s.model,s.interprets,s.claims⟩

end VLean.TermAdmission
