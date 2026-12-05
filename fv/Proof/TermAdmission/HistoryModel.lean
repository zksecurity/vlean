import Proof.TermAdmission.PointPrefix
import Proof.TermAdmission.HistoryNames
import ConLeche.Model.Fold

set_option autoImplicit false
namespace VLean.TermAdmission
open Core Core.Admission CoreSoundness
open ConLeche.Model ConLeche.Sem

/-- Opaque declarations and theorem proofs are absent from stored value
lookups. Carry their reference resolution from the step that checked them so
their denotations can be transported along with transparent bodies. -/
def BodyReferences (xs : List Declaration) (n : Names) (E : ConLeche.Env) : Prop :=
  ∀ d, Declaration.point d ∈ xs → ∀ v, d.value.body? = some v → ∀ ps,
    (term (declarationNames n ps) id v).constsResolve E

private def Keeps (E F : ConLeche.Env) : Prop :=
  ∀ k ci, E.find? k = some ci → F.find? k = some ci

private theorem Keeps.references {E F : ConLeche.Env} (h : Keeps E F) {e : ConLeche.Expr}
    (res : e.constsResolve E) : e.constsResolve F :=
  ConLeche.Expr.constsResolve_of_find (fun k hk => by
    obtain ⟨ci,hit⟩ := Option.isSome_iff_exists.mp hk
    exact Option.isSome_iff_exists.mpr ⟨ci,h k ci hit⟩) res

private theorem Keeps.interprets {V : Type _} [ConLeche.SetTheory V] {xs n E F a}
    {m : EnvModel V E} {m' : EnvModel V F} (h : Keeps E F) (agree : AgreeOn E m.M m'.M)
    (refs : BodyReferences xs n E) (old : Interprets V xs n E m a) : Interprets V xs n F m' a := by
  obtain ⟨names,inj,points⟩ := old
  refine ⟨names,inj,?_⟩
  · intro d mem
    obtain ⟨ci,hit,len,ty,value⟩ := points d mem
    refine ⟨ci,h _ _ hit,len,ty,?_⟩
    intro vs hv
    rw [← congrFun (agree _ (Option.isSome_iff_exists.mpr ⟨ci,hit⟩)) vs,value vs hv]
    cases hb : d.value.body? with
    | none => rfl
    | some v => exact eval_congr_M agree _ (refs d mem v hb ci.toConstantVal.levelParams)

/-- Unpublished indices still read exactly the auxiliary environment. This
distinguishes a new name from a canonical declaration installed in advance. -/
def AuxiliaryScope (base E : ConLeche.Env) (Γ : Context) (n : Names) : Prop :=
  ∀ i, Fresh Γ i → E.find? (n.constant i) = base.find? (n.constant i)

private theorem freshBefore {Γ : Context} {j ar ty val kind prim eager elim str quot i}
    (vacant : Fresh (publish Γ j ar ty val kind prim eager elim str quot) i) :
    Fresh Γ i ∧ i ≠ j := by
  refine ⟨fun u t q h => vacant u t q (.inl h),?_⟩
  rintro rfl
  exact vacant ar ty 0 (.inr ⟨rfl,rfl,rfl⟩)

private theorem scopePublish {base E Γ n} (scope : AuxiliaryScope base E Γ n)
    {j ar ty val kind prim eager elim str quot} {F : ConLeche.Env}
    (other : ∀ i, i ≠ j → F.find? (n.constant i) = E.find? (n.constant i)) :
    AuxiliaryScope base F (publish Γ j ar ty val kind prim eager elim str quot) n := by
  intro i vacant
  obtain ⟨old,ne⟩ := freshBefore vacant
  exact (other i ne).trans (scope i old)

private theorem scopeCons {E : ConLeche.Env} {ci : ConLeche.ConstantInfo} {n : Names} {j : Nat}
    (name : ci.name = n.constant j) (inj : ∀ i k, n.constant i = n.constant k → i = k) :
    ∀ i, i ≠ j → (E.consC ci).find? (n.constant i) = E.find? (n.constant i) := by
  intro i ne
  exact find?_consC_ne (fun eq => ne (inj _ _ (eq.symm.trans name)))

/-- Invariant of the model construction, including the semantic facts needed
to apply a realizer to the next axiom. -/
structure HistoryModel (V : Type _) [ConLeche.SetTheory V] (xs : List Declaration)
    (Γ : Context) (n : Names) (a : Nat → List Nat → V) (base : ConLeche.Env) where
  env : ConLeche.Env
  model : EnvModel V env
  cover : LfpCover model []
  agreements : CoreSoundness.Agreements Γ.1 Γ.2 n env
  interprets : Interprets V xs n env model a
  references : BodyReferences xs n env
  scope : AuxiliaryScope base env Γ n

private theorem keepsCons {E : ConLeche.Env} {c : ConLeche.ConstantInfo}
    (vacant : E.find? c.name = none) : Keeps E (E.consC c) := by
  intro k ci hit
  have ne : c.name ≠ k := by rintro rfl; rw [vacant] at hit; contradiction
  exact (find?_consC_ne ne).trans hit

noncomputable def HistoryModel.empty {V : Type _} [ConLeche.SetTheory V] {n : Names}
    (injective : ∀ i j, n.constant i = n.constant j → i = j)
    (a : Nat → List Nat → V) {E : ConLeche.Env} (m : EnvModel V E) (cover : LfpCover m []) :
    HistoryModel V [] Core.Admission.empty n a E := by
  refine ⟨E,m,cover,?_,⟨(fun _ _ h => nomatch h),injective,?_⟩,?_,fun _ _ => rfl⟩
  · refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_⟩,⟨?_⟩,?_,⟨?_⟩,⟨?_,?_,?_,?_⟩,⟨?_⟩,?_,?_,⟨?_⟩⟩
    all_goals first
      | exact noLift (fun _ => rfl)
      | unfold ProjectionBodiesAgree; intros; contradiction
      | unfold RecursorKAgreement; intros; contradiction
      | rintro _ _ _ _ ⟨_,bad⟩; contradiction
      | intros; contradiction
  all_goals first | (unfold BodyReferences; intros; contradiction) | (intros; contradiction)

def PinnedNames (xs : List Declaration) (n : Names) :=
  ∀ i name, canonical xs i = some name → name ∈ Reserved.protectedNames → n.constant i = name

theorem HistoryModel.normalizedInterprets {V : Type _} [ConLeche.SetTheory V] {xs Γ n a base}
    (s : HistoryModel V xs Γ n a base) : Interprets V xs n s.env s.model.normalize a :=
  Keeps.interprets (fun _ _ h => h) s.model.normalize_agree s.references s.interprets

/-- Only indices of earlier point declarations matter to their interpretation. -/
def HistoryModel.withValuation {V : Type _} [ConLeche.SetTheory V] {xs Γ n a b base}
    (s : HistoryModel V xs Γ n a base) (same : ∀ p, Declaration.point p ∈ xs → a p.index = b p.index) :
    HistoryModel V xs Γ n b base where
  env := s.env
  model := s.model
  cover := s.cover
  agreements := s.agreements
  references := s.references
  scope := s.scope
  interprets := ⟨s.interprets.1,s.interprets.2.1,by
    intro p mem
    obtain ⟨ci,hit,len,ty,value⟩ := s.interprets.2.2 p mem
    exact ⟨ci,hit,len,ty,fun vs arity => by simpa only [same p mem] using value vs arity⟩⟩

theorem HistoryModel.point {V : Type _} [ConLeche.SetTheory V] {xs Γ after d auth n a baseEnv}
    (s : HistoryModel V xs Γ n a baseEnv) (earlier : Admits xs Γ) (step : PointStep auth Γ d after)
    (vacant : s.env.find? (n.constant d.index) = none) (install : PointInstallName (n.constant d.index))
    (name : d.name ∈ Reserved.protectedNames → n.constant d.index = d.name)
    (pinned : PinnedNames (.point d :: xs) n)
    (real : d.value = .axiomDecl → AxiomMembership s.model.normalize.M n d (a d.index))
    (ps : List ConLeche.Name) (distinct : ps.Nodup) (len : ps.length = d.universes) :
    Nonempty (HistoryModel V (.point d :: xs) after n a baseEnv) := by
  let tr := term (declarationNames n ps) id
  let cv : ConLeche.ConstantVal := ⟨n.constant d.index,ps,tr d.type⟩
  let b := d.value.body?.getD (.sort .zero)
  let c := pointInfo d.value cv (tr b)
  have hc : c.toConstantVal = cv := by cases h : d.value <;> simp [c,pointInfo,h,ConLeche.ConstantInfo.toConstantVal]
  have cn : c.name = n.constant d.index := congrArg ConLeche.ConstantVal.name hc
  have keep : Keeps s.env (s.env.consC c) := keepsCons (cn ▸ vacant)
  let norm := s.model.normalize
  have normI : Interprets V xs n s.env norm a := s.normalizedInterprets
  obtain ⟨m,agree,_,cover,_,ag,val⟩ := extendAdmittedPoint earlier step norm s.agreements vacant install name
    s.model.normalize_offBase (s.cover.ofLfpBlocks s.model.normalize_lfpBlocks) a real ps distinct len
  have prior := keep.interprets agree s.references normI
  refine ⟨⟨s.env.consC c,m,cover,ag,⟨pinned,prior.2.1,?_⟩,?_,?_⟩⟩
  · intro p hp
    rcases List.mem_cons.mp hp with he | hp
    · obtain rfl := Declaration.point.inj he
      refine ⟨c,cn ▸ s.env.find?_cons_self c,?_,?_,?_⟩
      · rw [hc]; exact len
      · rw [hc]
      · intro vs _; rw [hc]; cases hb : p.value.body? <;> simpa [hb,valueLeaf,evaluate] using val vs
    · exact prior.2.2 p hp
  · intro p hp v hv levels
    apply keep.references
    rcases List.mem_cons.mp hp with he | hp
    · obtain rfl := Declaration.point.inj he
      cases step with
      | admit _ _ _ _ _ body =>
        exact TermAdmission.closedCheckResolves s.model (bindParameters s.agreements levels).environment
          (body v hv).2.choose_spec.1 (body v hv).1.1
    · exact s.references p hp v hv levels
  · cases step
    exact scopePublish s.scope (scopeCons cn s.interprets.2.1)

theorem publishedTypes {V : Type _} [ConLeche.SetTheory V] {Γ : Context} {n E}
    (m : EnvModel V E) (ag : EnvironmentAgreement Γ.1 n E) : PublishedTypes V Γ n E m := by
  intro i u t q ht
  obtain ⟨ci,hit,len,_,ty⟩ := ag.typeLookup _ _ _ _ ht
  refine ⟨ci,hit,len,ty,fun vs h => ?_⟩
  have mem := (m.const_ty _ ci hit vs (h.trans len.symm)).2
  rw [ty] at mem
  exact mem

theorem HistoryModel.claims {V : Type _} [ConLeche.SetTheory V] {xs Γ n a baseEnv}
    (s : HistoryModel V xs Γ n a baseEnv) :
    PublishedTypes V Γ n s.env s.model ∧ (∀ φ r, CoreSoundness.FullClaims V Γ.1 Γ.2 n s.env s.model φ r) ∧
      ∀ e : Expr, e.fvb = 0 → ¬Core.Check Γ.1 Γ.2 e (.pi (.sort .zero) (.bvar 0)) := by
  let ag := s.agreements
  exact ⟨publishedTypes s.model ag.environment,
    fun φ r => CoreSoundness.soundness V _ _ n s.env s.model φ ag r,
    noUniversalRecursiveProof V _ _ n s.env s.model ag⟩

end VLean.TermAdmission
