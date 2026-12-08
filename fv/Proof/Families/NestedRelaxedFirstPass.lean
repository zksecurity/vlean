import Proof.Families.NestedRelaxedConstantGuards
import Proof.Families.NestedRelaxedLeaves
import Proof.Families.NestedRelaxedStagedTypes
import Proof.Families.NestedPublicSelectionBridge
import Proof.Families.NestedPublicClassesRename
import Proof.Families.NestedPublicRootRename
import Proof.Families.NestedWalkedTypedBlock

/-!
# The relaxed certificate's first pass, at the target's typed judgments

The first pass of `checkBlock` (`PassCertWalkedTyped`) is assembled from the relaxed certificate
(`RelaxedCertificate`) renamed to the target's declared names: the formers, the constructors
(`CtorTyped`), the classes (`ClassesCertTyped`), the root frame (`RootCertTyped`) and the outside seeds
(`SeedCertTyped`), at the finite judgments `TermInfer RunCmp`, `RunNF` and `FamilyKeyTyped`.

Every leaf is produced from the raw derivations by a typed callback (`BundleCallback`) of its stage
bundle. No leaf is a checker verdict; the callbacks, the lookup transports (`FamilyLookups`,
`QuotAvoid`, `ConstructorsResolve`, `NatAvoid`, `AliasLookups`) and the vacancy and root facts of the
history are hypotheses of the theorems.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace VLean.FamilySoundness.NestedRelaxedFirstPass
open VLean.Core VLean.Core.Families VLean.Core.Families.Nested VLean.CoreSoundness
open VLean.TermAdmission.PublicRename (renameExpr renameConstantVal renameExpr_getAppFn
  renameExpr_getAppArgs renameExpr_stripPis)
open VLean.FamilySoundness.NestedLiteralRename (InstRenamedLookups renameLevel_id renameLevels_id)
open VLean.FamilySoundness.NestedLiteralInference (ConstantSyntax)
open VLean.FamilySoundness.NestedTermInference (TermInfer)
open VLean.FamilySoundness.NestedInferredStages (CtorTyped FieldsTyped)
open VLean.FamilySoundness.NestedRelaxedConstantGuards VLean.FamilySoundness.NestedStagedTypes
open VLean.TermAdmission (rootNumber HistoryModel)
open VLean.Core.Admission (Declaration)
open VLean.FamilySoundness.NestedPublicWalkRun (RunNF)
open VLean.FamilySoundness.NestedPublicInferenceRun (RunCmp)
open VLean.FamilySoundness.NestedGeneratorRename (renameExpr_openPisAtFvars)
open VLean.FamilySoundness.NestedPublicRootRename (fieldsAt_rename)
open VLean.FamilySoundness.NestedPublicRowsRename (renameBlockShape renameMemberShape renameBlockShape_lps
  renameBlockShape_k renameClassRead canonParams_rename)
open VLean.FamilySoundness.NestedGeneratorRename (renameClassKey renameTargetMajor)
open VLean.FamilySoundness.NestedPublicGeneratorRename (classes_rename)
open VLean.FamilySoundness.NestedPublicClassesRename (majorLiteral_rename classRead_rename_of_majors)
open VLean.FamilySoundness.NestedRelaxedLeaves (LeafAgreement)
open VLean.FamilySoundness.NestedPublicWalkRun (spineAt_translate)
open VLean.FamilySoundness.NestedWalkContexts (FamilyLookups ConstructorsResolve)
open VLean.FamilySoundness.NestedLiteralWalkRename (QuotAvoid)
open VLean.FamilySoundness.NestedTypedPass (ClassesCertTyped PinsTyped)
open VLean.FamilySoundness.NestedLiteralStream (Pairs)
open VLean.FamilySoundness.NestedLiteralRename (formerDefHeaded_rename renameExpr_instantiateLevelParams)

/-! ## One constructor -/

/-- **A relaxed constructor certificate is a typed constructor of the target.** The guards and the
typing of the renamed constructor type come from the stage's typed callback (`relaxed_ctors_guards`);
the readings rename; constants resolve by the guards; the fields' sorts rename through the callback. -/
theorem ctorCertAt_typed {source : VLean.Core.Environment} {b : PublicCheck.StageBundle}
    {T : ConLeche.Env} {r : ConLeche.Name → ConLeche.Name}
    (cb : BundleCallback source b RunCmp T r)
    (inj : Function.Injective r) {sh : ConLeche.BlockShape} {ms : ConLeche.MemberShape}
    {cvC : ConLeche.ConstantVal} {nF : Nat}
    (h : PublicCheck.CtorCertAt source b sh ms cvC nF)
    (guards : ConstantSyntax T (renameConstantVal r id cvC))
    (typed : ∃ u, TermInfer RunCmp T 0 (renameConstantVal r id cvC).type (.sort u)) :
    CtorTyped (TermInfer RunCmp) T T (r ms.cvT.name) sh.lps sh.nP ms.nIdx sh.resSort sh.isProp
      sh.large (renameConstantVal r id ms.cvT) (renameConstantVal r id cvC) nF := by
  obtain ⟨-, ⟨pre, cbody, hs, hfn, hlen, htake⟩, ps, rest, tbody, xs, resid, o1, o2, o3, rfn, rtake,
    rlen, fields⟩ := h
  have o1' : ConLeche.openPisAtFvars sh.nP (renameConstantVal r id cvC).type 0 =
      some (ps.map (renameExpr r id), renameExpr r id rest) := by
    rw [show (renameConstantVal r id cvC).type = renameExpr r id cvC.type from rfl,
      ← renameExpr_openPisAtFvars, o1]; rfl
  have o2' : ConLeche.openPisAtFvars sh.nP (renameConstantVal r id ms.cvT).type 0 =
      some (ps.map (renameExpr r id), renameExpr r id tbody) := by
    rw [show (renameConstantVal r id ms.cvT).type = renameExpr r id ms.cvT.type from rfl,
      ← renameExpr_openPisAtFvars, o2]; rfl
  have o3' : ConLeche.openPisAtFvars nF (renameExpr r id rest) sh.nP =
      some (xs.map (renameExpr r id), renameExpr r id resid) := by
    rw [← renameExpr_openPisAtFvars, o3]; rfl
  obtain ⟨hfv, hres, hargs⟩ := ctorOpened_resolve guards.resolves o1' o3'
  refine ⟨guards, typed, ?_, ?_⟩
  · refine ⟨pre.map (renameExpr r id), renameExpr r id cbody, ?_, ?_, ?_, ?_⟩
    · rw [show (renameConstantVal r id cvC).type = renameExpr r id cvC.type from rfl, renameExpr_stripPis, hs]
      rfl
    · rw [renameExpr_getAppFn, hfn]
      simp [renameExpr, renameLevels_id, List.map_map, Function.comp_def, renameLevel_id]
    · rw [renameExpr_getAppArgs, List.length_map]; exact hlen
    · rw [renameExpr_getAppArgs, ← List.map_take, htake]
      simp [ConLeche.structPsAt, renameExpr]
  · refine ⟨ps.map (renameExpr r id), renameExpr r id rest, renameExpr r id tbody,
      xs.map (renameExpr r id), renameExpr r id resid, o1', o2', o3', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [renameExpr_getAppFn, rfn]
      simp [renameExpr, renameLevels_id, List.map_map, Function.comp_def, renameLevel_id]
    · rw [renameExpr_getAppArgs, ← List.map_take, rtake]
    · rw [renameExpr_getAppArgs, List.length_map]; exact rlen
    · intro x hx
      exact hfv x (List.mem_append_right _ hx)
    · intro e he
      exact hargs e (List.mem_of_mem_drop he)
    · rw [renameExpr_getAppArgs, ← List.map_drop]
      exact fieldsAt_rename inj cb fields

/-! ## The block's constructors -/

theorem renameConstantVal_encode (r : ConLeche.Name → ConLeche.Name) (n : Names)
    (hr : ∀ c, r (PublicCheck.indexNames.constant c) = n.constant c) (ps : List ConLeche.Name)
    (c : Constant) :
    renameConstantVal r id (PublicCheck.encodeConstant ps c) = c.translate n ps := by
  have rt := fun (ps : List ConLeche.Name) (t : Expr) =>
    VLean.FamilySoundness.NestedSourceEnv.rename_term r PublicCheck.indexNames n hr ps t
  simp [renameConstantVal, PublicCheck.encodeConstant, PublicCheck.encode, Constant.translate, hr, rt]

section Block
variable {before : Context} {groups : List SourceGroup} {p : PublicBlock}
  {roles : Roles} {annotations : Nat → Option Nat} {src : PublicCheck.Sources before groups}
  {w : PublicCheck.RelaxedWitness} {after : Context}
  (cert : PublicCheck.RelaxedCertificate roles annotations groups before p src w after)
  (n : Names) (inj : ∀ i j, n.constant i = n.constant j → i = j)
  (r : ConLeche.Name → ConLeche.Name) (hr : ∀ i, r (PublicCheck.indexNames.constant i) = n.constant i)

include cert inj hr in
/-- **The block's constructors are typed constructors of the target**, at an environment `T` against
the former bundle: the first pass's `ctors` field at the renamed shape. -/
theorem relaxed_ctorsTyped (rinj : Function.Injective r) (T : ConLeche.Env)
    (cb : BundleCallback before.1 (PublicCheck.formerBundle roles src p) RunCmp T r)
    (root : ∀ c ∈ p.constants, rootNumber (n.constant c.index) ≠ 0)
    (fresh : ∀ c ∈ Cc p, T.find? (n.constant c.index) = none) :
    ∀ m ∈ (renameBlockShape r (PublicCheck.shape p w.sort)).members, ∀ c ∈ m.ctors,
      CtorTyped (TermInfer RunCmp) T T m.cvT.name (renameBlockShape r (PublicCheck.shape p w.sort)).lps
        (renameBlockShape r (PublicCheck.shape p w.sort)).nP m.nIdx w.sort
        ((renameBlockShape r (PublicCheck.shape p w.sort)).withSort w.sort).isProp
        (renameBlockShape r (PublicCheck.shape p w.sort)).large m.cvT c.1 c.2 := by
  intro m hm c hc
  obtain ⟨m0, hm0, rfl⟩ := List.mem_map.mp hm
  obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
  have hgm0 := hm0
  simp only [PublicCheck.shape] at hgm0
  obtain ⟨mp, hmp, rfl⟩ := List.mem_map.mp hgm0
  simp only [List.mem_map] at hc0
  obtain ⟨k, hk, rfl⟩ := hc0
  have flat : k.toConstant ∈ Cc p := by
    unfold Cc
    rw [ctors_const]
    exact List.mem_flatMap.mpr ⟨mp, hmp, List.mem_map.mpr ⟨k, hk, rfl⟩⟩
  obtain ⟨g, t⟩ := relaxed_ctors_guards cert n inj r hr root T cb fresh _ flat
  rw [← renameConstantVal_encode r n hr] at g t
  have := ctorCertAt_typed cb rinj (cert.ctors _ hm0 _ (List.mem_map.mpr ⟨k, hk, rfl⟩)) g t
  rw [renameBlockShape_lps]
  exact this

end Block

/-! ## The classes -/

/-- Indexed pairs are `Pairs`. -/
theorem pairs_of_index {α β : Type} (R : α → β → Prop) :
    ∀ (ks : List α) (ms : List β), ks.length = ms.length →
      (∀ (i : Nat) (k : α) (m : β), ks[i]? = some k → ms[i]? = some m → R k m) → Pairs R ks ms
  | [], [], _, _ => .nil
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | k :: ks, m :: ms, h, hR => .cons (hR 0 k m rfl rfl)
      (pairs_of_index R ks ms (by simpa using h) fun i k' m' hk hm => hR (i + 1) k' m' hk hm)

/-- `Pairs` is carried by maps. -/
theorem pairs_map {α β α' β' : Type} {R : α → β → Prop} {R' : α' → β' → Prop} (f : α → α')
    (g : β → β') (hf : ∀ a b, R a b → R' (f a) (g b)) :
    ∀ {as : List α} {bs : List β}, Pairs R as bs → Pairs R' (as.map f) (bs.map g)
  | _, _, .nil => .nil
  | _, _, .cons h t => .cons (hf _ _ h) (pairs_map f g hf t)

section Classes
variable {V : Type _} [ConLeche.SetTheory V] {source : VLean.Core.Environment}
  {n : Names} {r : ConLeche.Name → ConLeche.Name}

/-- **A raw pin certificate is a typed one at the target.** -/
theorem pinsAt_typed {b : PublicCheck.StageBundle} {fe fe' : ConLeche.FEnv} {oldEnv : ConLeche.Env}
    (A : LeafAgreement source b.stage b.formals b.view r n fe'.env)
    (model : ConLeche.Model.EnvModel V oldEnv) (agree : EnvironmentAgreement source n oldEnv)
    (keep : ∀ c ci, oldEnv.find? c = some ci → fe'.env.find? c = some ci)
    (hF : FamilyLookups r fe.find? fe'.find?) {d : Nat} {M : ConLeche.TargetMajor}
    (h : PublicCheck.PinsAt source b fe d M) :
    PinsTyped (TermInfer RunCmp) RunCmp fe' d (renameTargetMajor r id M) := by
  intro hm
  have hm0 : M.member = none := hm
  obtain ⟨typed, cv, caps, stored, arity, literal, spine⟩ := h hm0
  obtain ⟨caps', hstored, -, -, -⟩ := hF.former M.ind cv caps stored
  refine ⟨?_, renameConstantVal r id cv, caps', hstored, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨a0, ha0, rfl⟩ := List.mem_map.mp ha
    obtain ⟨ty, hty⟩ := typed a0 ha0
    exact ⟨_, A.termInfer model agree keep hty⟩
  · simpa [renameTargetMajor, renameConstantVal] using arity
  · rw [formerDefHeaded_rename]; exact literal
  · have := spineAt_translate model agree keep A.names A.types A.definitions A.notZero
      (fun _ h d => A.rigid h d) A.inert spine
    simpa [renameTargetMajor, renameConstantVal, renameLevels_id,
      renameExpr_instantiateLevelParams] using this

end Classes

section ClassesBlock
variable {before : Context} {groups : List SourceGroup} {p : PublicBlock}
  {roles : Roles} {annotations : Nat → Option Nat} {src : PublicCheck.Sources before groups}
  {w : PublicCheck.RelaxedWitness} {after : Context}
  (cert : PublicCheck.RelaxedCertificate roles annotations groups before p src w after)
  {n : Names} {r : ConLeche.Name → ConLeche.Name}
  {V : Type _} [ConLeche.SetTheory V] {oldEnv : ConLeche.Env}

include cert in
/-- **The classes' certificate at the target**: the class reading, the scopes, every class's
resolution and pins, and the member classes, at the renamed shape. The lookups of the container
families are transported by the premises `hF`, `hR`, `hQ`. -/
theorem relaxed_classesTyped (rinj : Function.Injective r) (T : ConLeche.Env)
    (A : LeafAgreement before.1 (PublicCheck.formerBundle roles src p).stage
      (PublicCheck.formerBundle roles src p).formals (PublicCheck.formerBundle roles src p).view r n T)
    (model : ConLeche.Model.EnvModel V oldEnv) (agree : EnvironmentAgreement before.1 n oldEnv)
    (keep : ∀ c ci, oldEnv.find? c = some ci → T.find? c = some ci)
    (hF : FamilyLookups r (ConLeche.mkFEnv src.environment).find? (ConLeche.mkFEnv T).find?)
    (hR : ConstructorsResolve (ConLeche.mkFEnv src.environment).find?)
    (hQ : QuotAvoid r (ConLeche.mkFEnv src.environment).find?) :
    ClassesCertTyped (TermInfer RunCmp) RunCmp T
      ((renameBlockShape r (PublicCheck.shape p w.sort)).withSort w.sort)
      (w.params.map (renameExpr r id)) (renameClassRead r w.read)
      (w.classes.map (renameTargetMajor r id)) := by
  have majors : ∀ key ∈ w.read.classes, ∃ key' M, key'.ind = key.ind ∧
      PublicCheck.MajorLiteral (ConLeche.mkFEnv src.environment) (PublicCheck.shape p w.sort)
        w.params key' M := by
    intro key hk
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hk
    have hlt : i < w.classes.length := by
      have := (List.getElem?_eq_some_iff.mp hi).1
      rw [← cert.classCount]; exact this
    obtain ⟨hML, -⟩ := cert.classes i key w.classes[i] hi (List.getElem?_eq_getElem hlt)
    exact ⟨ConLeche.classKeyCanon w.params key, _, rfl, hML⟩
  have hread := classRead_rename_of_majors r rinj hF cert.classRead majors
  have hcl : (renameClassRead r w.read).classes = w.read.classes.map (renameClassKey r id) :=
    classes_rename r w.read
  have hcanon : ∀ k, ConLeche.classKeyCanon (w.params.map (renameExpr r id)) (renameClassKey r id k) =
      renameClassKey r id (ConLeche.classKeyCanon w.params k) := fun k => by
    simp [ConLeche.classKeyCanon, renameClassKey, List.map_map, Function.comp_def, canonParams_rename]
  refine ⟨hread, ?_, ?_, ?_⟩
  · intro key hk
    rw [hcl] at hk
    obtain ⟨k0, hk0, rfl⟩ := List.mem_map.mp hk
    rw [hcanon]
    have := cert.classScopes k0 hk0
    simpa [renameClassKey, List.all_map, Function.comp_def, renameBlockShape, VLean.FamilySoundness.NestedLiteralWalkRename.bvarB_rename,
      VLean.FamilySoundness.NestedLiteralWalkRename.fvarB_rename] using this
  · have base : Pairs (fun key M =>
        PublicCheck.MajorLiteral (ConLeche.mkFEnv src.environment) (PublicCheck.shape p w.sort) w.params key M ∧
        PublicCheck.PinsAt before.1 (PublicCheck.formerBundle roles src p) (ConLeche.mkFEnv src.environment)
          (PublicCheck.shape p w.sort).nP M)
        (w.read.classes.map (ConLeche.classKeyCanon w.params)) w.classes := by
      refine pairs_of_index _ _ _ (by simpa using cert.classCount) ?_
      intro i k m hk hm
      rw [List.getElem?_map] at hk
      obtain ⟨k0, hk0, rfl⟩ := Option.map_eq_some_iff.mp hk
      exact cert.classes i k0 m hk0 hm
    have mapped := pairs_map (R' := fun key M =>
        VLean.FamilySoundness.NestedLiteralMajors.MajorLiteral (ConLeche.mkFEnv T)
          (renameBlockShape r (PublicCheck.shape p w.sort)) (w.params.map (renameExpr r id)) key M ∧
        PinsTyped (TermInfer RunCmp) RunCmp (ConLeche.mkFEnv T)
          (renameBlockShape r (PublicCheck.shape p w.sort)).nP M)
      (renameClassKey r id) (renameTargetMajor r id) (fun a b hab =>
      ⟨majorLiteral_rename r rinj hF hR hQ hab.1, pinsAt_typed A model agree keep hF hab.2⟩) base
    rw [hcl, List.map_map]
    simp only [Function.comp_def, hcanon, List.map_map] at mapped ⊢
    exact mapped
  · have h := cert.memberClasses
    simpa [List.filter_map, Function.comp_def, renameTargetMajor, ConLeche.BlockShape.k,
      renameBlockShape] using h

end ClassesBlock

/-! ## The seeds -/

section Seeds
open VLean.FamilySoundness.NestedWalkNames (replaceApps_rename canonSub_rename replaceFVars_rename)
open VLean.FamilySoundness.NestedWalkContexts (renameCtx renameKey)

/-- **A class's seed renames**: the seed of the renamed class at the renamed context is the renamed
seed. -/
theorem nestSeedOf_rename (c : ConLeche.Name → ConLeche.Name) (inj : Function.Injective c)
    (find' : ConLeche.Name → Option ConLeche.ConstantInfo) (ctx : ConLeche.NestCtx)
    (holes : List ConLeche.Expr) (I : ConLeche.Name) (us : List ConLeche.Level)
    (ds : List ConLeche.Expr) (nPc : Nat) :
    ConLeche.nestSeedOf (renameCtx c find' ctx) (holes.map (renameExpr c id)) (c I) us
        (ds.map (renameExpr c id)) nPc =
      (renameKey c (ConLeche.nestSeedOf ctx holes I us ds nPc).1,
        (ConLeche.nestSeedOf ctx holes I us ds nPc).2) := by
  simp only [ConLeche.nestSeedOf, renameKey, renameCtx, List.map_map, Function.comp_def, Prod.mk.injEq,
    true_and, and_true]
  congr 1
  apply List.map_congr_left
  intro x _
  have hx := replaceApps_rename c (ConLeche.nestCanonSub ctx.names (ctx.lps.map .param) ctx.nP)
    (ConLeche.nestCanonSub (ctx.names.map c) (ctx.lps.map .param) ctx.nP)
    (canonSub_rename c inj ctx.names (ctx.lps.map .param) ctx.nP) 0 ctx.nP x
  rw [replaceFVars_rename, ← hx]
  congr 1
  funext i
  simp [ConLeche.nestKeyMap]
  split <;> rfl

/-- **The class seeds rename**: the seeds of the renamed classes at the renamed context are the
renamed seeds, in order. -/
theorem classSeeds_rename (c : ConLeche.Name → ConLeche.Name) (inj : Function.Injective c)
    (find' : ConLeche.Name → Option ConLeche.ConstantInfo) (ctx : ConLeche.NestCtx)
    (holes : List ConLeche.Expr) :
    ∀ Ms : List ConLeche.TargetMajor,
      ConLeche.classSeeds (renameCtx c find' ctx) (holes.map (renameExpr c id))
          (Ms.map (renameTargetMajor c id)) =
        (ConLeche.classSeeds ctx holes Ms).map fun sd => (renameKey c sd.1, sd.2)
  | [] => rfl
  | M :: Ms => by
    have ih := classSeeds_rename c inj find' ctx holes Ms
    simp only [List.map_cons, ConLeche.classSeeds, List.filterMap_cons] at ih ⊢
    rw [ih]
    cases hm : M.member with
    | some t => simp [renameTargetMajor, hm]
    | none =>
      simp only [renameTargetMajor, hm, Option.isNone_none, ite_true, List.map_cons, renameLevels_id]
      rw [nestSeedOf_rename c inj find' ctx holes M.ind M.lvls M.ds M.nPc]

end Seeds

/-! ## The formers -/

section Formers
open VLean.FamilySoundness.NestedTypedPass (FormerCertTyped)
open VLean.FamilySoundness.NestedLiteralWalkRename (QuotAvoid)
variable {before : Context} {groups : List SourceGroup} {p : PublicBlock}
  {roles : Roles} {annotations : Nat → Option Nat} {src : PublicCheck.Sources before groups}
  {w : PublicCheck.RelaxedWitness} {after : Context}
  (cert : PublicCheck.RelaxedCertificate roles annotations groups before p src w after)
  (n : Names) (inj : ∀ i j, n.constant i = n.constant j → i = j)
  {V : Type _} [ConLeche.SetTheory V] {prior : List Declaration}
  {a : Nat → List Nat → V} {base : ConLeche.Env}
  (s : HistoryModel V prior before n a base) (r : ConLeche.Name → ConLeche.Name)
  (hr : ∀ i, r (PublicCheck.indexNames.constant i) = n.constant i)

include cert inj hr in
/-- **The formers' certificate at the target**: the guards and typing at the history's environment,
the sort telescopes, the parameters and their opening, at the renamed shape. -/
theorem relaxed_formersTyped
    (vacant : ∀ c ∈ p.constants, s.env.find? (n.constant c.index) = none)
    (root : ∀ c ∈ p.constants, rootNumber (n.constant c.index) ≠ 0)
    (cb : BundleCallback before.1 (PublicCheck.beforeBundle src p) RunCmp s.env r) :
    FormerCertTyped (TermInfer RunCmp) s.env (renameBlockShape r (PublicCheck.shape p w.sort)) w.sort
      (w.params.map (renameExpr r id)) := by
  have gd := relaxed_formers_guards cert n inj s r hr vacant root cb
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [renameBlockShape, PublicCheck.shape, ne_eq, List.map_eq_nil_iff]
    exact cert.originals
  · intro m hm
    obtain ⟨m0, hm0, rfl⟩ := List.mem_map.mp hm
    simp only [PublicCheck.shape] at hm0
    obtain ⟨mp, hmp, rfl⟩ := List.mem_map.mp hm0
    have mem : mp.former ∈ Fc p := by
      unfold Fc; rw [formers_const]; exact List.mem_map.mpr ⟨mp, hmp, rfl⟩
    have := (gd _ mem).1
    show ConstantSyntax s.env (renameConstantVal r id
      (PublicCheck.encodeConstant (PublicCheck.formals p.original.numUniverses) mp.former))
    rw [renameConstantVal_encode r n hr]
    exact this
  · intro m hm
    obtain ⟨m0, hm0, rfl⟩ := List.mem_map.mp hm
    simp only [PublicCheck.shape] at hm0
    obtain ⟨mp, hmp, rfl⟩ := List.mem_map.mp hm0
    have mem : mp.former ∈ Fc p := by
      unfold Fc; rw [formers_const]; exact List.mem_map.mpr ⟨mp, hmp, rfl⟩
    obtain ⟨u, hu⟩ := (gd _ mem).2
    refine ⟨u, ?_⟩
    show TermInfer RunCmp s.env 0 (renameConstantVal r id
      (PublicCheck.encodeConstant (PublicCheck.formals p.original.numUniverses) mp.former)).type _
    rw [renameConstantVal_encode r n hr]
    exact hu
  · intro m hm
    obtain ⟨m0, hm0, rfl⟩ := List.mem_map.mp hm
    obtain ⟨ds, hds⟩ := cert.formersSort m0 hm0
    refine ⟨ds.map (renameExpr r id), ?_⟩
    have h2 : (renameExpr r id m0.cvT.type).stripPis ((PublicCheck.shape p w.sort).nP + m0.nIdx) =
        some (ds.map (renameExpr r id), .sort w.sort) := by
      rw [renameExpr_stripPis, hds]
      simp [renameExpr, renameLevel_id]
    exact h2
  · simpa [renameBlockShape] using cert.parameters
  · intro m hm
    obtain ⟨m0, hm0, rfl⟩ := List.mem_map.mp hm
    obtain ⟨body, hb⟩ := cert.opened m0 hm0
    refine ⟨renameExpr r id body, ?_⟩
    show ConLeche.openPisAtFvars (PublicCheck.shape p w.sort).nP (renameExpr r id m0.cvT.type) 0 = _
    rw [← renameExpr_openPisAtFvars, hb]; rfl

end Formers

end VLean.FamilySoundness.NestedRelaxedFirstPass
