import Proof.TermAdmission.CanonicalDefinition
import Proof.TermAdmission.QuotientPrefix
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

def Keeps (E F : ConLeche.Env) : Prop :=
  ∀ k ci, E.find? k = some ci → F.find? k = some ci

/-- A new declaration leaves the projection tables of all existing names intact. -/
def KeepsTables (E F : ConLeche.Env) : Prop :=
  ∀ k, (E.find? k).isSome = true → F.findTable? k = E.findTable? k

theorem keepsTablesCons {E : ConLeche.Env} {c : ConLeche.ConstantInfo}
    (keep : Keeps E (E.consC c)) : KeepsTables E (E.consC c) := by
  intro k hk
  obtain ⟨ci,hit⟩ := Option.isSome_iff_exists.mp hk
  simp only [ConLeche.Env.findTable?,keep _ _ hit,hit,Option.isSome_some,ite_true]

theorem Keeps.references {E F : ConLeche.Env} (h : Keeps E F) {e : ConLeche.Expr}
    (res : e.constsResolve E) : e.constsResolve F :=
  ConLeche.Expr.constsResolve_of_find (fun k hk => by
    obtain ⟨ci,hit⟩ := Option.isSome_iff_exists.mp hk
    exact Option.isSome_iff_exists.mpr ⟨ci,h k ci hit⟩) res

theorem Keeps.interprets {V : Type _} [ConLeche.SetTheory V] {xs n E F a}
    {m : EnvModel V E} {m' : EnvModel V F} (h : Keeps E F) (agree : AgreeOn E m.M m'.M)
    (refs : BodyReferences xs n E) (old : Interprets V xs n E m a) : Interprets V xs n F m' a := by
  obtain ⟨names,inj,family,quot,points⟩ := old
  refine ⟨names,inj,?_,?_,?_⟩
  · intro b mem e he
    obtain ⟨ci,hit,data⟩ := family b mem e he
    exact ⟨ci,h _ _ hit,data⟩
  · intro q mem
    obtain ⟨ci,hit,data⟩ := quot q mem
    exact ⟨ci,h _ _ hit,data⟩
  · intro d mem
    obtain ⟨ci,hit,len,ty,value⟩ := points d mem
    refine ⟨ci,h _ _ hit,len,ty,?_⟩
    intro vs hv
    rw [← congrFun (agree _ (Option.isSome_iff_exists.mpr ⟨ci,hit⟩)) vs,value vs hv]
    cases hb : d.value.body? with
    | none => rfl
    | some v => exact eval_congr_M agree _ (refs d mem v hb ci.toConstantVal.levelParams)

/-- An axiom or opaque point is stored as an axiom entry: con-leche stores an opaque declaration as an
axiom entry (`pointInfo`), so its head neither unfolds nor reduces. The agreement between a history's
columns and its environment does not say this, so the model construction carries it. -/
def PointKinds (xs : List Declaration) (n : Names) (E : ConLeche.Env) : Prop :=
  ∀ p, Declaration.point p ∈ xs → (p.value.kind = .axiomSlot ∨ p.value.kind = .opaqueSlot) →
    ∃ cv, E.find? (n.constant p.index) = some (.axiomInfo cv)

theorem PointKinds.keeps {xs : List Declaration} {n : Names} {E F : ConLeche.Env} (h : Keeps E F)
    (old : PointKinds xs n E) : PointKinds xs n F := by
  intro p mem k
  obtain ⟨cv,hit⟩ := old p mem k
  exact ⟨cv,h _ _ hit⟩

theorem PointKinds.empty {n : Names} {E : ConLeche.Env} : PointKinds [] n E :=
  fun _ mem _ => nomatch mem

/-- The kinds of a longer history whose new head is not a point. -/
theorem PointKinds.cons_notPoint {xs : List Declaration} {n : Names} {E F : ConLeche.Env} {d : Declaration}
    (nonPoint : ∀ p, d ≠ .point p) (h : Keeps E F) (old : PointKinds xs n E) : PointKinds (d :: xs) n F := by
  intro p mem k
  rcases List.mem_cons.mp mem with eq | prev
  · exact absurd eq.symm (nonPoint p)
  · exact PointKinds.keeps h old p prev k

/-- A point's value kind is axiom or opaque exactly when the stored entry `pointInfo` builds is an axiom. -/
theorem pointInfo_axiom {v : PointValue} {cv : ConLeche.ConstantVal} {b : ConLeche.Expr}
    (k : v.kind = .axiomSlot ∨ v.kind = .opaqueSlot) : pointInfo v cv b = .axiomInfo cv := by
  cases v <;> simp [PointValue.kind,pointInfo] at k ⊢

/-- Unpublished indices still read exactly the auxiliary environment. This
distinguishes a new name from a canonical declaration installed in advance. -/
def AuxiliaryScope (base E : ConLeche.Env) (Γ : Families.Context) (n : Names) : Prop :=
  ∀ i, Fresh Γ i → E.find? (n.constant i) = base.find? (n.constant i)

private theorem freshBefore {Γ : Families.Context} {j ar ty val kind prim eager elim str quot i}
    (vacant : Fresh (publish Γ j ar ty val kind prim eager elim str quot) i) :
    Fresh Γ i ∧ i ≠ j := by
  refine ⟨fun u t q h => vacant u t q (.inl h),?_⟩
  rintro rfl
  exact vacant ar ty 0 (.inr ⟨rfl,rfl,rfl⟩)

theorem scopePublish {base E Γ n} (scope : AuxiliaryScope base E Γ n)
    {j ar ty val kind prim eager elim str quot} {F : ConLeche.Env}
    (other : ∀ i, i ≠ j → F.find? (n.constant i) = E.find? (n.constant i)) :
    AuxiliaryScope base F (publish Γ j ar ty val kind prim eager elim str quot) n := by
  intro i vacant
  obtain ⟨old,ne⟩ := freshBefore vacant
  exact (other i ne).trans (scope i old)

theorem scopeCons {E : ConLeche.Env} {ci : ConLeche.ConstantInfo} {n : Names} {j : Nat}
    (name : ci.name = n.constant j) (inj : ∀ i k, n.constant i = n.constant k → i = k) :
    ∀ i, i ≠ j → (E.consC ci).find? (n.constant i) = E.find? (n.constant i) := by
  intro i ne
  exact find?_consC_ne (fun eq => ne (inj _ _ (eq.symm.trans name)))

/-- Invariant of the model construction, including the semantic facts needed
to apply a realizer to the next axiom. -/
structure HistoryModel (V : Type _) [ConLeche.SetTheory V] (xs : List Declaration)
    (Γ : Families.Context) (n : Names) (a : Nat → List Nat → V) (base : ConLeche.Env) where
  env : ConLeche.Env
  model : EnvModel V env
  cover : LfpCover model []
  agreements : CoreSoundness.Agreements Γ.1 Γ.2 n env
  interprets : Interprets V xs n env model a
  references : BodyReferences xs n env
  scope : AuxiliaryScope base env Γ n
  pointKinds : PointKinds xs n env

/-- A history model for a longer history over the same naming and valuation,
whose environment and model extend those of `s`. -/
structure HistoryModel.Extension {V : Type _} [ConLeche.SetTheory V] {xs : List Declaration}
    {Γ : Families.Context} {n : Names} {a : Nat → List Nat → V} {base : ConLeche.Env}
    (s : HistoryModel V xs Γ n a base) (xs' : List Declaration) (Γ' : Families.Context) where
  after : HistoryModel V xs' Γ' n a base
  keep : Keeps s.env after.env
  tables : KeepsTables s.env after.env
  agree : AgreeOn s.env s.model.M after.model.M

theorem HistoryModel.Extension.nonemptyAfter {V : Type _} [ConLeche.SetTheory V] {xs : List Declaration}
    {Γ : Families.Context} {n : Names} {a : Nat → List Nat → V} {base : ConLeche.Env}
    {s : HistoryModel V xs Γ n a base} {xs' Γ'} (h : Nonempty (s.Extension xs' Γ')) :
    Nonempty (HistoryModel V xs' Γ' n a base) :=
  let ⟨e⟩ := h; ⟨e.after⟩

theorem keepsCons {E : ConLeche.Env} {c : ConLeche.ConstantInfo}
    (vacant : E.find? c.name = none) : Keeps E (E.consC c) := by
  intro k ci hit
  have ne : c.name ≠ k := by rintro rfl; rw [vacant] at hit; contradiction
  exact (find?_consC_ne ne).trans hit

noncomputable def HistoryModel.empty {V : Type _} [ConLeche.SetTheory V] {n : Names}
    (injective : ∀ i j, n.constant i = n.constant j → i = j)
    (a : Nat → List Nat → V) {E : ConLeche.Env} (m : EnvModel V E) (cover : LfpCover m []) :
    HistoryModel V [] Core.Admission.empty n a E := by
  refine ⟨E,m,cover,?_,⟨(fun _ _ h => nomatch h),injective,?_,?_,?_⟩,?_,fun _ _ => rfl,PointKinds.empty⟩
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
  pointKinds := s.pointKinds
  interprets := ⟨s.interprets.1,s.interprets.2.1,s.interprets.2.2.1,s.interprets.2.2.2.1,by
    intro p mem
    obtain ⟨ci,hit,len,ty,value⟩ := s.interprets.2.2.2.2 p mem
    exact ⟨ci,hit,len,ty,fun vs arity => by simpa only [same p mem] using value vs arity⟩⟩

theorem HistoryModel.pointExtension {V : Type _} [ConLeche.SetTheory V] {xs Γ after d auth n a baseEnv}
    (s : HistoryModel V xs Γ n a baseEnv) (earlier : Admits xs Γ) (step : PointStep auth Γ d after)
    (vacant : s.env.find? (n.constant d.index) = none) (install : PointInstallName (n.constant d.index))
    (name : d.name ∈ Reserved.protectedNames → n.constant d.index = d.name)
    (pinned : PinnedNames (.point d :: xs) n)
    (real : d.value = .axiomDecl → AxiomMembership s.model.normalize.M n d (a d.index))
    (ps : List ConLeche.Name) (distinct : ps.Nodup) (len : ps.length = d.universes) :
    Nonempty (s.Extension (.point d :: xs) after) := by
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
  refine ⟨⟨⟨s.env.consC c,m,cover,ag,⟨pinned,prior.2.1,?_,?_,?_⟩,?_,?_,?_⟩,keep,keepsTablesCons keep,
    fun k hk => (s.model.normalize_agree k hk).trans (agree k hk)⟩⟩
  · intro block mem; exact prior.2.2.1 block ((List.mem_cons.mp mem).resolve_left (by intro h; contradiction))
  · intro q mem; exact prior.2.2.2.1 q ((List.mem_cons.mp mem).resolve_left (by intro h; contradiction))
  · intro p hp
    rcases List.mem_cons.mp hp with he | hp
    · obtain rfl := Declaration.point.inj he
      refine ⟨c,cn ▸ s.env.find?_cons_self c,?_,?_,?_⟩
      · rw [hc]; exact len
      · rw [hc]
      · intro vs _; rw [hc]; cases hb : p.value.body? <;> simpa [hb,valueLeaf,evaluate] using val vs
    · exact prior.2.2.2.2 p hp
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
  · intro p hp k
    rcases List.mem_cons.mp hp with he | prev
    · obtain rfl := Declaration.point.inj he
      have hc' : c = .axiomInfo cv := pointInfo_axiom k
      refine ⟨cv,?_⟩
      have hit := cn ▸ s.env.find?_cons_self c
      exact hit.trans (congrArg some hc')
    · obtain ⟨cv',hit⟩ := s.pointKinds p prev k
      exact ⟨cv',keep _ _ hit⟩

/-- The original name for the model alone. -/
theorem HistoryModel.point {V : Type _} [ConLeche.SetTheory V] {xs Γ after d auth n a baseEnv}
    (s : HistoryModel V xs Γ n a baseEnv) (earlier : Admits xs Γ) (step : PointStep auth Γ d after)
    (vacant : s.env.find? (n.constant d.index) = none) (install : PointInstallName (n.constant d.index))
    (name : d.name ∈ Reserved.protectedNames → n.constant d.index = d.name)
    (pinned : PinnedNames (.point d :: xs) n)
    (real : d.value = .axiomDecl → AxiomMembership s.model.normalize.M n d (a d.index))
    (ps : List ConLeche.Name) (distinct : ps.Nodup) (len : ps.length = d.universes) :
    Nonempty (HistoryModel V (.point d :: xs) after n a baseEnv) :=
  HistoryModel.Extension.nonemptyAfter (s.pointExtension earlier step vacant install name pinned real ps distinct len)

/-- The same induction case handles both a fresh quotient and one already
installed in the auxiliary environment. -/
theorem HistoryModel.quotientExtension {V : Type _} [ConLeche.SetTheory V] {xs Γ after d n a baseEnv}
    (s : HistoryModel V xs Γ n a baseEnv) (earlier : Admits xs Γ) (step : QuotientStep (canonical xs) Γ d after)
    (member : n.constant d.index = (ConLeche.quotPin d.quotKind).name)
    (pinned : PinnedNames (.quotient d :: xs) n) :
    Nonempty (s.Extension (.quotient d :: xs) after) := by
  let ci := ConLeche.quotPin d.quotKind
  have next : ∃ (E : ConLeche.Env) (m : EnvModel V E), Keeps s.env E ∧ KeepsTables s.env E ∧
      AgreeOn s.env s.model.M m.M ∧ LfpCover m [] ∧ CoreSoundness.Agreements after.1 after.2 n E ∧
      (∃ stored, E.find? (n.constant d.index) = some stored ∧
        ConLeche.quotPinHit d.quotKind stored.toConstantVal = true ∧ stored = ConLeche.quotAt d.quotKind stored.toConstantVal) ∧
      (∀ i, i ≠ d.index → E.find? (n.constant i) = s.env.find? (n.constant i)) := by
    cases hit : s.env.find? (n.constant d.index) with
    | none =>
      obtain ⟨m,agree,_,cover,_,ag,_⟩ := extendAdmittedQuotient earlier step s.model s.interprets
        s.agreements member hit s.cover
      refine ⟨_,m,keepsCons (member ▸ hit),keepsTablesCons (keepsCons (member ▸ hit)),agree,cover,ag,
        ⟨ci,member ▸ s.env.find?_cons_self ci,?_,?_⟩,scopeCons member.symm s.interprets.2.1⟩
      all_goals rcases d with ⟨i,k,e,f,mk⟩; cases k <;> rfl
    | some stored =>
      obtain ⟨ag,data⟩ := reuseAdmittedQuotient earlier step s.model s.interprets s.agreements member hit
      exact ⟨_,s.model,fun _ _ h => h,fun _ _ => rfl,fun _ _ => rfl,s.cover,ag,⟨stored,hit,data⟩,fun _ _ => rfl⟩
  obtain ⟨E,m,keep,tables,agree,cover,ag,hit,other⟩ := next
  have old := keep.interprets agree s.references s.interprets
  refine ⟨⟨⟨E,m,cover,ag,⟨pinned,old.2.1,?_,?_,?_⟩,?_,?_,?_⟩,keep,tables,agree⟩⟩
  · intro b h; exact old.2.2.1 b ((List.mem_cons.mp h).resolve_left (by intro eq; contradiction))
  · intro q h
    rcases List.mem_cons.mp h with eq | prev
    · obtain rfl := Declaration.quotient.inj eq
      exact hit
    · exact old.2.2.2.1 q prev
  · intro p h; exact old.2.2.2.2 p ((List.mem_cons.mp h).resolve_left (by intro eq; contradiction))
  · intro p h v hv ps
    exact keep.references (s.references p ((List.mem_cons.mp h).resolve_left (by intro eq; contradiction)) v hv ps)

  · cases step
    rcases d with ⟨i,k,eq,f,mk⟩
    cases k <;> exact scopePublish s.scope other
  · intro p h k
    obtain ⟨cv,hit⟩ := s.pointKinds p ((List.mem_cons.mp h).resolve_left (by intro eq; contradiction)) k
    exact ⟨cv,keep _ _ hit⟩

theorem HistoryModel.quotient {V : Type _} [ConLeche.SetTheory V] {xs Γ after d n a baseEnv}
    (s : HistoryModel V xs Γ n a baseEnv) (earlier : Admits xs Γ) (step : QuotientStep (canonical xs) Γ d after)
    (member : n.constant d.index = (ConLeche.quotPin d.quotKind).name)
    (pinned : PinnedNames (.quotient d :: xs) n) :
    Nonempty (HistoryModel V (.quotient d :: xs) after n a baseEnv) :=
  HistoryModel.Extension.nonemptyAfter (s.quotientExtension earlier step member pinned)

/-- The quotient case for the fixed naming of a whole history. Reachability
identifies the member at its own index, and the incoming model determines
whether to install the pin or reuse it at the stored universe parameters. -/
theorem HistoryModel.quotientAtExtension {V : Type _} [ConLeche.SetTheory V] {xs prior final Γ after d a base}
    (history : Admits xs final) (suffix : (.quotient d :: prior) <:+ xs)
    (s : HistoryModel V prior Γ (historyNames xs (base.consts.map (·.name))) a base)
    (earlier : Admits prior Γ) (step : QuotientStep (canonical prior) Γ d after) :
    Nonempty (s.Extension (.quotient d :: prior) after) := by
  apply s.quotientExtension earlier step
  · have hit : canonical (.quotient d :: prior) d.index = some (ConLeche.quotPin d.quotKind).name := by
      rcases d with ⟨i,k,e,q,mk⟩
      cases k <;> simp [canonical,Declaration.constants,QuotientEntry.quotKind] <;> rfl
    apply historyNamesOnPrefix history suffix _ hit (List.mem_append_left _ ?_)
    rcases d with ⟨_,k,_,_,_⟩
    cases k <;> dsimp only [QuotientEntry.quotKind] <;> decide
  · exact fun _ _ hit kept => historyNamesOnPrefix history suffix _ hit (List.mem_append_left _ kept)

theorem HistoryModel.quotientAt {V : Type _} [ConLeche.SetTheory V] {xs prior final Γ after d a base}
    (history : Admits xs final) (suffix : (.quotient d :: prior) <:+ xs)
    (s : HistoryModel V prior Γ (historyNames xs (base.consts.map (·.name))) a base)
    (earlier : Admits prior Γ) (step : QuotientStep (canonical prior) Γ d after) :
    Nonempty (HistoryModel V (.quotient d :: prior) after
      (historyNames xs (base.consts.map (·.name))) a base) :=
  HistoryModel.Extension.nonemptyAfter (s.quotientAtExtension history suffix earlier step)

/-- Reusing a stored point consists of establishing its lookup agreements
and the interpretation of its body or axiom at the new index. -/
theorem HistoryModel.reuseExtension {V : Type _} [ConLeche.SetTheory V] {xs Γ after d auth n a base}
    (s : HistoryModel V xs Γ n a base) (step : PointStep auth Γ d after)
    (pinned : PinnedNames (.point d :: xs) n) (ag : CoreSoundness.Agreements after.1 after.2 n s.env)
    (value : ∀ ci, s.env.find? (n.constant d.index) = some ci → ∀ vs, vs.length = d.universes →
      s.model.M (n.constant d.index) vs = match d.value.body? with
        | none => a d.index vs
        | some v => evaluate V s.model.M n ci.toConstantVal.levelParams vs v)
    (kinded : (d.value.kind = .axiomSlot ∨ d.value.kind = .opaqueSlot) →
      ∃ cv, s.env.find? (n.constant d.index) = some (.axiomInfo cv)) :
    Nonempty (s.Extension (.point d :: xs) after) := by
  have old := s.interprets
  refine ⟨⟨⟨s.env,s.model,s.cover,ag,⟨pinned,old.2.1,?_,?_,?_⟩,?_,?_,?_⟩,
    fun _ _ hit => hit,fun _ _ => rfl,fun _ _ => rfl⟩⟩
  · intro b h; exact old.2.2.1 b ((List.mem_cons.mp h).resolve_left (by intro eq; contradiction))
  · intro q h; exact old.2.2.2.1 q ((List.mem_cons.mp h).resolve_left (by intro eq; contradiction))
  · intro p hp
    rcases List.mem_cons.mp hp with he | prev
    · obtain rfl := Declaration.point.inj he
      have typed : after.1.constType p.index p.universes p.type 0 := by
        cases step; exact .inr ⟨rfl,rfl,rfl⟩
      obtain ⟨ci,hit,len,_,ty⟩ := ag.environment.typeLookup _ _ _ _ typed
      exact ⟨ci,hit,len,ty,value _ hit⟩
    · exact old.2.2.2.2 p prev
  · intro p hp w hw ps
    rcases List.mem_cons.mp hp with he | prev
    · obtain rfl := Declaration.point.inj he
      cases step with
      | admit _ _ _ _ _ formation =>
        exact TermAdmission.closedCheckResolves s.model (bindParameters s.agreements ps).environment
          (formation w hw).2.choose_spec.1 (formation w hw).1.1
    · exact s.references p prev w hw ps

  · cases step
    exact scopePublish s.scope (fun _ _ => rfl)
  · intro p hp k
    rcases List.mem_cons.mp hp with he | prev
    · obtain rfl := Declaration.point.inj he
      exact kinded k
    · exact s.pointKinds p prev k

theorem HistoryModel.reuse {V : Type _} [ConLeche.SetTheory V] {xs Γ after d auth n a base}
    (s : HistoryModel V xs Γ n a base) (step : PointStep auth Γ d after)
    (pinned : PinnedNames (.point d :: xs) n) (ag : CoreSoundness.Agreements after.1 after.2 n s.env)
    (value : ∀ ci, s.env.find? (n.constant d.index) = some ci → ∀ vs, vs.length = d.universes →
      s.model.M (n.constant d.index) vs = match d.value.body? with
        | none => a d.index vs
        | some v => evaluate V s.model.M n ci.toConstantVal.levelParams vs v)
    (kinded : (d.value.kind = .axiomSlot ∨ d.value.kind = .opaqueSlot) →
      ∃ cv, s.env.find? (n.constant d.index) = some (.axiomInfo cv)) :
    Nonempty (HistoryModel V (.point d :: xs) after n a base) :=
  HistoryModel.Extension.nonemptyAfter (s.reuseExtension step pinned ag value kinded)

/-- A stored definition with the authenticated type and value supplies the
entire point case, including every interpretation assumed by later axioms.
The auxiliary and current environments may use different models. -/
theorem HistoryModel.reusePointExtension {V : Type _} [ConLeche.SetTheory V] {xs Γ after d auth n a baseEnv}
    (s : HistoryModel V xs Γ n a baseEnv) (earlier : Admits xs Γ) (step : PointStep auth Γ d after)
    {v : Expr} (body : d.value = .definition v)
    (matched : Reserved.pointMatches (canonical xs) d = true)
    (member : n.constant d.index = d.name) (pinned : PinnedNames (.point d :: xs) n)
    {cv : ConLeche.ConstantVal} {rhs : ConLeche.Expr} {hint : ConLeche.ReducibilityHint}
    (fixture : Reserved.record d.name = some (.defnDecl cv rhs hint))
    (distinct : cv.levelParams.Nodup)
    {base : ConLeche.Env} (bm : EnvModel V base) (emptyName : base.find? .anonymous = none)
    (names : ∀ i k, canonical xs i = some k → (base.find? k).isSome = true → n.constant i = k)
    (stored : base.find? d.name = some (.defnInfo cv rhs hint))
    (kept : s.env.find? d.name = base.find? d.name) :
    Nonempty (s.Extension (.point d :: xs) after) := by
  obtain ⟨ag,val⟩ := reuseMatchedDefinition earlier step s.model s.agreements body matched member
    fixture distinct bm emptyName names stored kept
  have found : s.env.find? (n.constant d.index) = some (.defnInfo cv rhs hint) := member ▸ kept.trans stored
  apply s.reuseExtension step pinned ag
  · intro ci hit vs _
    obtain rfl := Option.some.inj (hit.symm.trans found)
    simpa only [body,PointValue.body?,ConLeche.ConstantInfo.toConstantVal] using val vs
  · intro k; simp [body,PointValue.kind] at k

theorem HistoryModel.reusePoint {V : Type _} [ConLeche.SetTheory V] {xs Γ after d auth n a baseEnv}
    (s : HistoryModel V xs Γ n a baseEnv) (earlier : Admits xs Γ) (step : PointStep auth Γ d after)
    {v : Expr} (body : d.value = .definition v)
    (matched : Reserved.pointMatches (canonical xs) d = true)
    (member : n.constant d.index = d.name) (pinned : PinnedNames (.point d :: xs) n)
    {cv : ConLeche.ConstantVal} {rhs : ConLeche.Expr} {hint : ConLeche.ReducibilityHint}
    (fixture : Reserved.record d.name = some (.defnDecl cv rhs hint))
    (distinct : cv.levelParams.Nodup)
    {base : ConLeche.Env} (bm : EnvModel V base) (emptyName : base.find? .anonymous = none)
    (names : ∀ i k, canonical xs i = some k → (base.find? k).isSome = true → n.constant i = k)
    (stored : base.find? d.name = some (.defnInfo cv rhs hint))
    (kept : s.env.find? d.name = base.find? d.name) :
    Nonempty (HistoryModel V (.point d :: xs) after n a baseEnv) :=
  HistoryModel.Extension.nonemptyAfter (s.reusePointExtension earlier step body matched member pinned fixture distinct bm
    emptyName names stored kept)

/-- The family installer supplies its records, agreements and fixed-point
coverage. Point and quotient predecessors are carried through its model
extension, including denotations of opaque and theorem bodies. -/
private theorem HistoryModel.familyNext {V : Type _} [ConLeche.SetTheory V] {xs Γ after b n a baseEnv}
    (s : HistoryModel V xs Γ n a baseEnv) {E : ConLeche.Env} (m : EnvModel V E)
    (preserve : ∀ k ci, s.env.find? k = some ci → E.find? k = some ci)
    (agree : AgreeOn s.env s.model.M m.M) (cover : LfpCover m [])
    (ag : CoreSoundness.Agreements after.1 after.2 n E) (family : StoresFamily n E b)
    (unpublished : ∀ i, Fresh after i → Fresh Γ i ∧ E.find? (n.constant i) = s.env.find? (n.constant i))
    (pinned : PinnedNames (.family b :: xs) n) :
    ∃ next : HistoryModel V (.family b :: xs) after n a baseEnv, next.env = E ∧ HEq next.model m := by
  have keep : Keeps s.env E := preserve
  have old := keep.interprets agree s.references s.interprets
  refine ⟨⟨E,m,cover,ag,⟨pinned,old.2.1,?_,?_,?_⟩,?_,?_,?_⟩,rfl,HEq.rfl⟩
  · intro d h
    rcases List.mem_cons.mp h with he | prev
    · exact Declaration.family.inj he ▸ family
    · exact old.2.2.1 d prev
  · intro q h; exact old.2.2.2.1 q ((List.mem_cons.mp h).resolve_left (by intro eq; contradiction))
  · intro p h; exact old.2.2.2.2 p ((List.mem_cons.mp h).resolve_left (by intro eq; contradiction))
  · intro p h v hv ps
    exact keep.references (s.references p ((List.mem_cons.mp h).resolve_left (by intro eq; contradiction)) v hv ps)

  · intro i fresh
    obtain ⟨old,eq⟩ := unpublished i fresh
    exact eq.trans (s.scope i old)
  · intro p h k
    obtain ⟨cv,hit⟩ := s.pointKinds p ((List.mem_cons.mp h).resolve_left (by intro eq; contradiction)) k
    exact ⟨cv,keep _ _ hit⟩

theorem HistoryModel.familyExtension {V : Type _} [ConLeche.SetTheory V] {xs Γ after b n a baseEnv}
    (s : HistoryModel V xs Γ n a baseEnv) {E : ConLeche.Env} (m : EnvModel V E)
    (preserve : ∀ k ci, s.env.find? k = some ci → E.find? k = some ci)
    (tables : KeepsTables s.env E)
    (agree : AgreeOn s.env s.model.M m.M) (cover : LfpCover m [])
    (ag : CoreSoundness.Agreements after.1 after.2 n E) (family : StoresFamily n E b)
    (unpublished : ∀ i, Fresh after i → Fresh Γ i ∧ E.find? (n.constant i) = s.env.find? (n.constant i))
    (pinned : PinnedNames (.family b :: xs) n) :
    ∃ ex : s.Extension (.family b :: xs) after, ex.after.env = E ∧ HEq ex.after.model m := by
  obtain ⟨next,h,hm⟩ := s.familyNext m preserve agree cover ag family unpublished pinned
  exact ⟨⟨next,h ▸ preserve,h ▸ tables,(by cases h; cases hm; exact agree)⟩,h,hm⟩

theorem HistoryModel.family {V : Type _} [ConLeche.SetTheory V] {xs Γ after b n a baseEnv}
    (s : HistoryModel V xs Γ n a baseEnv) {E : ConLeche.Env} (m : EnvModel V E)
    (preserve : ∀ k ci, s.env.find? k = some ci → E.find? k = some ci)
    (agree : AgreeOn s.env s.model.M m.M) (cover : LfpCover m [])
    (ag : CoreSoundness.Agreements after.1 after.2 n E) (family : StoresFamily n E b)
    (unpublished : ∀ i, Fresh after i → Fresh Γ i ∧ E.find? (n.constant i) = s.env.find? (n.constant i))
    (pinned : PinnedNames (.family b :: xs) n) :
    Nonempty (HistoryModel V (.family b :: xs) after n a baseEnv) := by
  obtain ⟨next,_,_⟩ := s.familyNext m preserve agree cover ag family unpublished pinned
  exact ⟨next⟩

theorem publishedTypes {V : Type _} [ConLeche.SetTheory V] {Γ : Families.Context} {n E}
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
