import Proof.Families.NestedTypedRoot
import Proof.Families.NestedTypedSeeds
import Proof.Families.NestedTypedKeys
import Proof.Families.NestedLiteralPass
import Proof.Families.NestedLiteralRules

/-!
# The first pass from typed certificates

`pass_of_literal` assembles the actual `checkBlockPass` from the finite literal certificates of the
formers, constructors, classes, root and seeds. Here each typed judgment is generic: the stage
typings are `Ty`, the walk's heads normalize by `NF`, the family keys are typed by `SpineBy Ty cmp`.
The class pins (`PinsTyped`) type each argument by `Ty` and each key by `SpineBy`; the class readings
(`MajorLiteral`) are unchanged. The run interfaces `TypingRun Ty`, `NormalizationRun NF` and
`CmpSound .verified cmp` are proof-side hypotheses about the chosen judgments; no certificate field is
a run of a checker operation. The strict modules are unchanged.
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedTypedPass
open ConLeche VLean.FamilySoundness.NestedInferredStages VLean.FamilySoundness.NestedRelaxedInference
  VLean.FamilySoundness.NestedTypedWalk VLean.FamilySoundness.NestedTypedKeys
  VLean.FamilySoundness.NestedLiteralInference VLean.FamilySoundness.NestedLiteralFormers
  VLean.FamilySoundness.NestedLiteralCtors VLean.FamilySoundness.NestedLiteralMajors
  VLean.FamilySoundness.NestedLiteralStream VLean.FamilySoundness.NestedLiteralPass
  VLean.Families.NestedTypedRoot VLean.Families.NestedTypedSeeds
  VLean.Families.NestedLiteralWalkRows

/-! ## The classes -/

/-- **A class's pins, typed**: an outside class's parameters are typed by `Ty` and its family is a
typed key. -/
def PinsTyped (Ty : Typing) (cmp : Cmp) (fe : FEnv) (d : Nat) (M : TargetMajor) : Prop :=
  M.member = none →
    (∀ a ∈ M.ds, ∃ ty, Ty fe.env d a ty) ∧
    ∃ cv caps, fe.find? M.ind = some (.indInfo cv caps) ∧
      M.lvls.length = cv.levelParams.length ∧ formerDefHeaded cv = false ∧
      SpineBy Ty cmp fe.env d (cv.type.instantiateLevelParams cv.levelParams M.lvls) M.ds

theorem pinTys_of_typed {Ty : Typing} (typed : TypingRun Ty) {env : Env} {d : Nat} :
    ∀ ds : List ConLeche.Expr, (∀ a ∈ ds, ∃ ty, Ty env d a ty) →
      targetPinTys (pureOps .verified) env d ds = .ok ()
  | [], _ => rfl
  | a :: ds, h => by
    obtain ⟨ty, hty⟩ := h a (List.mem_cons_self ..)
    have tail := pinTys_of_typed typed ds (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have inference : (pureOps .verified).inferType env d a = .ok ty := typed _ _ _ _ hty
    simp only [targetPinTys, inference, bind, Except.bind]
    exact tail

theorem PinsTyped.run {Ty : Typing} {cmp : Cmp} (typed : TypingRun Ty) (sound : CmpSound .verified cmp)
    {fe : FEnv} {d : Nat} {M : TargetMajor} (h : PinsTyped Ty cmp fe d M) :
    targetMajorPins (pureOps .verified) fe d M = .ok () := by
  cases hm : M.member with
  | some t => simp [targetMajorPins, hm, pure, Except.pure]
  | none =>
    obtain ⟨args, cv, caps, stored, arity, literal, spine⟩ := h hm
    have pins := pinTys_of_typed typed M.ds args
    have key := familyKeyCheck_typed typed sound
      (ctx := ⟨[], [], 0, [], [], .zero, fe.find?, []⟩) (env := fe.env) (d := d) (c := M.ind)
      (us := M.lvls) (ds := M.ds) ⟨cv, caps, stored, arity, literal, spine⟩
    simp [targetMajorPins, hm, pins, bind, Except.bind]
    exact key


theorem classMajors_of_typed {Ty : Typing} {cmp : Cmp} (typed : TypingRun Ty)
    (sound : CmpSound .verified cmp) {fe : FEnv} {p : BlockShape} {params : List ConLeche.Expr}
    {keys : List ClassKey} {Ms : List TargetMajor}
    (h : Pairs (fun key M => MajorLiteral fe p params key M ∧ PinsTyped Ty cmp fe p.nP M) keys Ms) :
    classMajors (pureOps .verified) fe p params keys = .ok Ms := by
  induction h with
  | nil => rfl
  | cons h _ ih =>
    simp [classMajors, h.1.run, h.2.run typed sound, ih, bind, Except.bind, pure, Except.pure]

/-- **The classes' certificate at a typed judgment**: the class pre-pass's reading, the keys' scope,
the majors' readings (`MajorLiteral`, unchanged) with typed pins, and one class per member. -/
structure ClassesCertTyped (Ty : Typing) (cmp : Cmp) (env : Env) (p : BlockShape)
    (params : List ConLeche.Expr) (rd : ClassRead) (Ms : List TargetMajor) : Prop where
  read : classRead p.nP (classNPcOf p (mkFEnv env)) p.recs = some rd
  scopeKeys : ∀ key ∈ rd.classes, ((classKeyCanon params key).ds.all
    (fun x => x.bvarB == 0 && x.fvarB ≤ p.nP)) = true
  majors : Pairs (fun key M => MajorLiteral (mkFEnv env) p params key M ∧
    PinsTyped Ty cmp (mkFEnv env) p.nP M) (rd.classes.map (classKeyCanon params)) Ms
  members : (List.range p.k).all (fun t => (Ms.filter (·.member == some t)).length == 1) = true

theorem ClassesCertTyped.run {Ty : Typing} {cmp : Cmp} (typed : TypingRun Ty)
    (sound : CmpSound .verified cmp) {env : Env} {p : BlockShape} {params : List ConLeche.Expr}
    {rd : ClassRead} {Ms : List TargetMajor} (h : ClassesCertTyped Ty cmp env p params rd Ms) :
    checkBlockClasses (pureOps .verified) (mkFEnv env) p params = .ok (rd, Ms) := by
  have keys := classKeys_of_literal (np := p.nP) (params := params) rd.classes h.scopeKeys
  have resolved := classMajors_of_typed typed sound h.majors
  simp [checkBlockClasses, h.read, unwrapOr, keys, resolved, h.members, bind, Except.bind, pure,
    Except.pure]

/-- A strict classes certificate is a typed one (reflexive comparison, literal judgment). -/
theorem PinsLiteral.toTyped {fe : FEnv} {d : Nat} {M : TargetMajor} (h : PinsLiteral fe d M) :
    PinsTyped (fun env d e ty => LiteralInfer env d e ty) (fun _ _ x y => x = y) fe d M := by
  intro hm
  obtain ⟨args, cv, caps, stored, arity, literal, spine⟩ := h hm
  exact ⟨args, cv, caps, stored, arity, literal, SpineBy.ofSpineTyped spine⟩

/-! ## The formers -/

/-- **The formers' certificate at a typed judgment.** -/
structure FormerCertTyped (Ty : Typing) (env : Env) (p : BlockShape) (s : ConLeche.Level)
    (params : List ConLeche.Expr) : Prop where
  nonempty : p.members ≠ []
  guards : ∀ m ∈ p.members, ConstantSyntax env m.cvT
  typed : ∀ m ∈ p.members, ∃ u, Ty env 0 m.cvT.type (.sort u)
  telescopes : ∀ m ∈ p.members, ∃ ds, m.cvT.type.stripPis (p.nP + m.nIdx) = some (ds, .sort s)
  parameters : params.length = p.nP
  opened : ∀ m ∈ p.members, ∃ body, openPisAtFvars p.nP m.cvT.type 0 = some (params, body)

theorem FormerCertTyped.run {Ty : Typing} (run : TypingRun Ty) {env : Env} {p : BlockShape}
    {s : ConLeche.Level} {params : List ConLeche.Expr} (h : FormerCertTyped Ty env p s params)
    (isRec : Bool) :
    checkBlockInds (pureOps .verified) env p isRec = .ok (formerEnv env p s isRec, p.withSort s) := by
  obtain ⟨m, rest, hm⟩ : ∃ m rest, p.members = m :: rest := by
    cases he : p.members with
    | nil => exact (h.nonempty he).elim
    | cons m rest => exact ⟨m, rest, rfl⟩
  exact checkBlockInds_of_typed run hm h.guards h.typed h.telescopes h.parameters h.opened

/-! ## The first pass -/

/-- **The actual first pass runs on typed certificates.** Formers (`FormerCertTyped`), constructors
(`CtorTyped`), classes (`ClassesCertTyped`), root (`RootCertTyped`) and seeds (`SeedCertTyped`, at the
typed family keys `FamilyKeyTyped Ty cmp`): `checkBlockPass` succeeds, with the formers' environment,
the sorted block, the parameters and the classes the certificates fix, and every row of its table
satisfies `P`. -/
theorem pass_of_typed {Ty : Typing} {NF : Normalization} {cmp : Cmp}
    (typed : TypingRun Ty) (normal : NormalizationRun NF) (sound : CmpSound .verified cmp)
    {P : NestCtorNf → Prop} {env : Env} {p : BlockShape} {s : ConLeche.Level}
    {params holes : List ConLeche.Expr} {rd : ClassRead} {Ms : List TargetMajor} (isRec : Bool)
    (formers : FormerCertTyped Ty env p s params)
    (ctors : ∀ m ∈ p.members, ∀ c ∈ m.ctors,
      CtorTyped Ty (formerEnv env p s isRec) (formerEnv env p s isRec) m.cvT.name p.lps p.nP m.nIdx s
        (p.withSort s).isProp p.large m.cvT c.1 c.2)
    (classes : ClassesCertTyped Ty cmp (formerEnv env p s isRec) (p.withSort s) params rd Ms)
    (root : RootCertTyped Ty NF (FamilyKeyTyped Ty cmp) P (formerEnv env p s isRec) (p.withSort s)
      params holes)
    (seeds : ∀ seed ∈ classSeeds ((p.withSort s).nestCtx params (formerEnv env p s isRec).find?) holes Ms,
      SeedCertTyped Ty NF (FamilyKeyTyped Ty cmp) P (formerEnv env p s isRec)
        ((p.withSort s).nestCtx params (formerEnv env p s isRec).find?) seed) :
    ∃ q, checkBlockPass (pureOps .verified) env p isRec = .ok q ∧
      q.env₁ = formerEnv env p s isRec ∧ q.p = p.withSort s ∧ q.params = params ∧
      q.rd = rd ∧ q.cls = Ms ∧ ∀ e ∈ q.tbl.toList, P e := by
  have keys := keyTypingRun_of_spineBy typed sound
  have formerRun := formers.run typed isRec
  have ctorRun := checkBlockCtors_of_typed typed (p := p.withSort s) (env₀ := formerEnv env p s isRec)
    (env := formerEnv env p s isRec) p.members ctors
  have classRun := classes.run typed sound
  have ctxRun := root.context
  obtain ⟨outs, pos, rootRun, inv⟩ := root.run typed normal keys
  obtain ⟨st, seedRun, stInv⟩ := nestSeeds_typedRows typed normal keys _ pos inv seeds
  refine ⟨⟨formerEnv env p s isRec, p.withSort s, nestOutKinds outs, params, rd, Ms, st.ctorNfs⟩, ?_,
    rfl, rfl, rfl, rfl, rfl, stInv.2⟩
  have membersEq : (p.withSort s).members = p.members := rfl
  have ctxParams : ((p.withSort s).nestCtx params (formerEnv env p s isRec).find?).params = params := rfl
  simp only [checkBlockPass, formerRun, membersEq, ctorRun, ctxRun, ctxParams, classRun, rootRun,
    seedRun, bind, Except.bind, pure, Except.pure]


/-! ## The strict certificates embed -/

theorem pairs_mono {α β : Type} {R R' : α → β → Prop} (h : ∀ a b, R a b → R' a b) :
    ∀ {as : List α} {bs : List β}, Pairs R as bs → Pairs R' as bs
  | _, _, .nil => .nil
  | _, _, .cons hd tl => .cons (h _ _ hd) (pairs_mono h tl)

/-- A strict former certificate is a typed one at the strict judgment. -/
theorem FormerCert.toTyped {env : Env} {p : BlockShape} {s : ConLeche.Level} {params : List ConLeche.Expr}
    (h : FormerCert env p s params) :
    FormerCertTyped (fun env d e ty => LiteralInfer env d e ty) env p s params :=
  ⟨h.nonempty, h.guards, h.typed, h.telescopes, h.parameters, h.opened⟩

/-- A strict classes certificate is a typed one at the strict judgment and the equality comparison. -/
theorem ClassesCert.toTyped {env : Env} {p : BlockShape} {params : List ConLeche.Expr}
    {rd : ClassRead} {Ms : List TargetMajor} (h : ClassesCert env p params rd Ms) :
    ClassesCertTyped (fun env d e ty => LiteralInfer env d e ty) (fun _ _ x y => x = y) env p params rd Ms :=
  ⟨h.read, h.scopeKeys, pairs_mono (fun _ _ hh => ⟨hh.1, PinsLiteral.toTyped hh.2⟩) h.majors, h.members⟩

end VLean.FamilySoundness.NestedTypedPass
