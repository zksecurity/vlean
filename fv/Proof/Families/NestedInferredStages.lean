import Proof.Families.NestedLevelInference
import Proof.Families.NestedLiteralCtors
import Proof.Families.NestedLiteralRules

/-!
# The block stages from a positive typing judgment

The constant, formers', constructors' and index-sorts stages of a block's installation, with the
literal typing of the earlier files replaced by an arbitrary positive judgment `Ty`, run by the actual
pure checker (`TypingRun Ty`). The relaxed `InferWith cmp` is the instance at a sound comparison
(`inferWith_run`). The syntactic telescope, parameter and field-sort readings are unchanged; only the
inference of a type (a constant's, a field domain's, an index binder's) is read from the judgment.
`TypingRun Ty` is a hypothesis of the bridge lemmas, a proof-side fact about the finite derivation
shape and not a premise of any admission step; every strict certificate embeds (`CtorLiteral.toTyped`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace VLean.FamilySoundness.NestedInferredStages
open ConLeche VLean.FamilySoundness.NestedRelaxedInference
open VLean.FamilySoundness.NestedLiteralInference (ConstantSyntax)
open VLean.FamilySoundness.NestedLiteralFormers (defeq_self checkBlockAgree_of_literal reduceMembers_of_literal)
open VLean.FamilySoundness.NestedLiteralCtors (FieldSortOk checkStructDomsAt_self)

/-- A positive typing judgment of the stages. -/
abbrev Typing := Env → Nat → ConLeche.Expr → ConLeche.Expr → Prop

/-- The judgment is run by the actual pure checker's inference. A proof-side fact about the chosen
finite derivation shape, not an admission premise. -/
def TypingRun (Ty : Typing) : Prop :=
  ∀ env d e ty, Ty env d e ty → inferTypeCore .verified false env d e = .ok ty

/-- A run comparison makes the relaxed judgment run. -/
theorem inferWith_run {cmp : Cmp} (sound : CmpSound .verified cmp) : TypingRun (InferWith cmp) :=
  fun _ _ _ _ h => h.run sound false

private theorem nodup_names {ns : List ConLeche.Name} (h : ns.Nodup) : ConLeche.Name.nodup ns = true := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    simp only [List.nodup_cons] at h
    simp [ConLeche.Name.nodup, h.1, ih h.2]

/-! ## The constant stage -/

/-- **A constant passes its check** from its guards and a relaxed derivation of its type being a sort,
for any comparison run for the checker's definitional equality. -/
theorem checkConstantValF_of_typed {Ty : Typing} (run : TypingRun Ty) {env : Env}
    {cv : ConstantVal} {u : ConLeche.Level} (guards : ConstantSyntax env cv)
    (typing : Ty env 0 cv.type (.sort u)) :
    checkConstantValF (pureOps .verified) (mkFEnv env) cv = .ok () := by
  have inference := run _ _ _ _ typing
  have reduce : cv.name ∉ reduceOpNames := by simpa using guards.reduceOp
  simp [checkConstantValF, mkFEnv_find?, guards.fresh, guards.natOp,
    reduce, guards.sorryAx, guards.literal, nodup_names guards.universes, guards.bvars, guards.fvars,
    guards.params, constsResolveF_eq, pureOps, inference, guards.resolves,
    mkFEnv_env, ensureSortCore_eq, whnf_sort, bind, Except.bind, pure, Except.pure]

theorem checkConstantVal_of_typed {Ty : Typing} (run : TypingRun Ty) {env : Env}
    {cv : ConstantVal} {u : ConLeche.Level} (guards : ConstantSyntax env cv)
    (typing : Ty env 0 cv.type (.sort u)) :
    checkConstantVal (pureOps .verified) env cv = .ok () := by
  rw [← checkConstantValF_eq]
  exact checkConstantValF_of_typed run guards typing

/-! ## The formers' stage -/

theorem checkBlockTele_of_typed {Ty : Typing} (run : TypingRun Ty) {env : Env} {nP : Nat}
    {ms : MemberShape} {s u : ConLeche.Level} (guards : ConstantSyntax env ms.cvT)
    (typed : Ty env 0 ms.cvT.type (.sort u))
    (strip : ∃ ds, ms.cvT.type.stripPis (nP + ms.nIdx) = some (ds, .sort s)) :
    checkBlockTele (pureOps .verified) env nP ms = .ok (ms.cvT, s) := by
  have constant := checkConstantVal_of_typed run guards typed
  obtain ⟨ds, hs⟩ := strip
  simp [checkBlockTele, constant, checkSumTele, hs, unwrapOr, bind, Except.bind, pure, Except.pure]

theorem checkBlockTeles_of_typed {Ty : Typing} (run : TypingRun Ty) {env : Env} {nP : Nat}
    {s : ConLeche.Level} :
    ∀ (ms : List MemberShape),
      (∀ m ∈ ms, ConstantSyntax env m.cvT) →
      (∀ m ∈ ms, ∃ u, Ty env 0 m.cvT.type (.sort u)) →
      (∀ m ∈ ms, ∃ ds, m.cvT.type.stripPis (nP + m.nIdx) = some (ds, .sort s)) →
      checkBlockTeles (pureOps .verified) env nP ms = .ok (ms.map fun m => (m.cvT, s))
  | [], _, _, _ => rfl
  | m :: rest, g, t, st => by
    obtain ⟨u, hu⟩ := t m (List.mem_cons_self ..)
    have head := checkBlockTele_of_typed run (g m (List.mem_cons_self ..)) hu
      (st m (List.mem_cons_self ..))
    have tail := checkBlockTeles_of_typed run rest (fun x hx => g x (List.mem_cons_of_mem _ hx))
      (fun x hx => t x (List.mem_cons_of_mem _ hx)) (fun x hx => st x (List.mem_cons_of_mem _ hx))
    simp [checkBlockTeles, head, tail, bind, Except.bind, pure, Except.pure]

/-- **The formers' stage from relaxed typing**: the same shape as the literal stage. -/
theorem checkBlockInds_of_typed {Ty : Typing} (run : TypingRun Ty) {env : Env}
    {p : BlockShape} {isRec : Bool} {s : ConLeche.Level}
    {ms0 : MemberShape} {rest : List MemberShape} (hmem : p.members = ms0 :: rest)
    (guards : ∀ ms ∈ p.members, ConstantSyntax env ms.cvT)
    (typed : ∀ ms ∈ p.members, ∃ u, Ty env 0 ms.cvT.type (.sort u))
    (strip : ∀ ms ∈ p.members, ∃ ds, ms.cvT.type.stripPis (p.nP + ms.nIdx) = some (ds, .sort s))
    {ps : List ConLeche.Expr} (hps : ps.length = p.nP)
    (opens : ∀ ms ∈ p.members, ∃ body, openPisAtFvars p.nP ms.cvT.type 0 = some (ps, body)) :
    checkBlockInds (pureOps .verified) env p isRec =
      .ok (consBlockInds (p.withSort s) isRec (p.members.map (·.declared)) 0 env, p.withSort s) := by
  have sub : ∀ ms ∈ rest, ms ∈ p.members := fun ms h => hmem ▸ List.mem_cons_of_mem _ h
  have head := checkBlockTele_of_typed (nP := p.nP) run (guards ms0 (hmem ▸ List.mem_cons_self ..))
    (typed ms0 (hmem ▸ List.mem_cons_self ..)).choose_spec (strip ms0 (hmem ▸ List.mem_cons_self ..))
  have tail := checkBlockTeles_of_typed (env := env) (nP := p.nP) (s := s) run rest
    (fun m h => guards m (sub m h)) (fun m h => typed m (sub m h)) (fun m h => strip m (sub m h))
  obtain ⟨body0, open0⟩ := opens ms0 (hmem ▸ List.mem_cons_self ..)
  have agree : checkBlockAgree (pureOps .verified) env p.nP ms0.cvT s
      (rest.map fun m => (m.cvT, s)) = .ok () := by
    have := checkBlockAgree_of_literal (env := env) (s := s) hps open0 (rest.map (·.cvT))
      (fun cv h => by
        obtain ⟨m, hm, rfl⟩ := List.mem_map.mp h
        exact opens m (sub m hm))
    simpa [List.map_map, Function.comp_def] using this
  unfold checkBlockInds
  rw [hmem]
  simp only [head, tail, bind, Except.bind, agree, pure, Except.pure]

/-! ## The constructors' stage -/

/-- Relaxed typing of each field domain, with its sort fact. -/
def FieldsTyped (Ty : Typing) (env : Env) (isProp large : Bool) (s : ConLeche.Level) (nP : Nat)
    (fvs idxArgs : List ConLeche.Expr) : Prop :=
  ∀ k fv, fvs[k]? = some fv → ∃ u, Ty env (nP + k) fv.fvarTypeD (.sort u) ∧
    FieldSortOk isProp large s idxArgs fv u

theorem checkStructFieldSortsI_of_typed {Ty : Typing} (run : TypingRun Ty) {env : Env}
    {isProp large : Bool} {s : ConLeche.Level} {nP : Nat} {fvs idxArgs : List ConLeche.Expr}
    (h : FieldsTyped Ty env isProp large s nP fvs idxArgs) :
    ∀ j, j ≤ fvs.length →
      checkStructFieldSortsI (pureOps .verified) env isProp large s nP fvs idxArgs j = .ok ()
  | 0, _ => rfl
  | j + 1, hj => by
    have hjl : j < fvs.length := hj
    have ih := checkStructFieldSortsI_of_typed run h j (by omega)
    obtain ⟨u, lit, hu0, hu1⟩ := h j fvs[j] (List.getElem?_eq_getElem hjl)
    have inf : (pureOps .verified).inferType env (nP + j) fvs[j].fvarTypeD = .ok (.sort u) :=
      run _ _ _ _ lit
    have ens : (pureOps .verified).ensureSort env (nP + j) (.sort u) = .ok u := by
      show ensureSortCore .verified false env (nP + j) (.sort u) = .ok u
      simp [ensureSortCore_eq, whnf_sort, bind, Except.bind, pure, Except.pure]
    unfold checkStructFieldSortsI
    simp only [unwrapOr, List.getElem?_eq_getElem hjl, bind, Except.bind, pure, Except.pure, inf, ens]
    cases hp : isProp
    · subst hp
      have := hu0 rfl
      simp [liftFueled, this, ih, bind, Except.bind, pure, Except.pure]
    · subst hp
      cases hl : large
      · subst hl
        simp [ih]
      · subst hl
        have := hu1 rfl rfl
        simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at this
        simp [this, ih, bind, Except.bind, pure, Except.pure]

/-- **One constructor's certificate with relaxed typing.** -/
structure CtorTyped (Ty : Typing) (env₀ env : Env) (T : ConLeche.Name) (lps : List ConLeche.Name) (nP nIdx : Nat)
    (resSort : ConLeche.Level) (isProp large : Bool) (cvTa cvC : ConstantVal) (nF : Nat) : Prop where
  guards : ConstantSyntax env cvC
  typed : ∃ u, Ty env 0 cvC.type (.sort u)
  strip : ∃ pre cbody, cvC.type.stripPis (nP + nF) = some (pre, cbody) ∧
    cbody.getAppFn = .const T (lps.map .param) ∧ cbody.getAppArgs.length = nP + nIdx ∧
    cbody.getAppArgs.take nP = structPsAt nF nP
  opened : ∃ ps rest tbody xs resid,
    openPisAtFvars nP cvC.type 0 = some (ps, rest) ∧ openPisAtFvars nP cvTa.type 0 = some (ps, tbody) ∧
    openPisAtFvars nF rest nP = some (xs, resid) ∧
    resid.getAppFn = .const T (lps.map .param) ∧ resid.getAppArgs.take nP = ps ∧
    resid.getAppArgs.length = nP + nIdx ∧
    (∀ x ∈ xs, x.fvarTypeD.constsResolve env₀ = true) ∧
    (∀ e ∈ resid.getAppArgs.drop nP, e.constsResolve env₀ = true) ∧
    FieldsTyped Ty env isProp large resSort nP xs (resid.getAppArgs.drop nP)

theorem checkSumCtor_of_typed {Ty : Typing} (run : TypingRun Ty) {env₀ env : Env} {T : ConLeche.Name}
    {lps : List ConLeche.Name} {nP nIdx : Nat} {resSort : ConLeche.Level} {isProp large : Bool}
    {cvTa cvC : ConstantVal} {nF : Nat}
    (h : CtorTyped Ty env₀ env T lps nP nIdx resSort isProp large cvTa cvC nF) :
    checkSumCtor (pureOps .verified) env₀ env T lps nP nIdx resSort isProp large cvC nF cvTa = .ok () := by
  have constant := checkConstantVal_of_typed run h.guards h.typed.choose_spec
  obtain ⟨pre, cbody, hs, hfn, hlen, htake⟩ := h.strip
  obtain ⟨ps, rest, tbody, xs, resid, hc, ht, hx, rfn, rtake, rlen, rres, ridx, rfields⟩ := h.opened
  have hpsl : ps.length = nP := Verify.openPisAtFvars_length nP hc
  have hxl : xs.length = nF := Verify.openPisAtFvars_length nF hx
  have doms := checkStructDomsAt_self (env := env) (off := 0) ps nP (by omega)
  have fields := checkStructFieldSortsI_of_typed run rfields nF (by omega)
  have resOk : structCtorResidOk T lps nP nF nIdx cbody = true := by
    simp [structCtorResidOk, hfn, hlen, htake]
  simp only [checkSumCtor, constant, unwrapOr, hs, resOk, hc, ht, doms, hx, rfn, rtake, rlen,
    bind, Except.bind, pure, Except.pure]
  have r1 : xs.all (fun x => x.fvarTypeD.constsResolve env₀) = true := List.all_eq_true.mpr rres
  have r2 : (resid.getAppArgs.drop nP).all (fun e => e.constsResolve env₀) = true :=
    List.all_eq_true.mpr ridx
  simp [r1, r2, fields, bind, Except.bind, pure, Except.pure]

theorem checkSumCtors_of_typed {Ty : Typing} (run : TypingRun Ty) {env₀ env : Env}
    {T : ConLeche.Name} {lps : List ConLeche.Name} {nP nIdx : Nat} {resSort : ConLeche.Level} {isProp large : Bool}
    {cvTa : ConstantVal} :
    ∀ cs : List (ConstantVal × Nat),
      (∀ c ∈ cs, CtorTyped Ty env₀ env T lps nP nIdx resSort isProp large cvTa c.1 c.2) →
      checkSumCtors (pureOps .verified) env₀ env T lps nP nIdx resSort isProp large cvTa cs = .ok ()
  | [], _ => rfl
  | c :: cs, h => by
    have head := checkSumCtor_of_typed run (h c (List.mem_cons_self ..))
    have tail := checkSumCtors_of_typed run cs (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp [checkSumCtors, head, tail, bind, Except.bind, pure, Except.pure]

/-- **The constructors' stage from relaxed typing.** -/
theorem checkBlockCtors_of_typed {Ty : Typing} (run : TypingRun Ty) {env₀ env : Env}
    {p : BlockShape} :
    ∀ l : List MemberShape,
      (∀ ms ∈ l, ∀ c ∈ ms.ctors, CtorTyped Ty env₀ env ms.cvT.name p.lps p.nP ms.nIdx p.resSort
        p.isProp p.large ms.cvT c.1 c.2) →
      checkBlockCtors (pureOps .verified) env₀ env p l = .ok ()
  | [], _ => rfl
  | ms :: rest, h => by
    have head := checkSumCtors_of_typed run ms.ctors (fun c hc => h ms (List.mem_cons_self ..) c hc)
    have tail := checkBlockCtors_of_typed run rest (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp [checkBlockCtors, head, tail, bind, Except.bind, pure, Except.pure]

/-! ## The index-sorts stage -/

/-- Relaxed typing of the index binders of a former's telescope. -/
def IndicesTyped (Ty : Typing) (env : Env) (nP : Nat) (fvs : List ConLeche.Expr) : Prop :=
  ∀ k fv, (fvs.drop nP)[k]? = some fv → ∃ u, Ty env (nP + k) fv.fvarTypeD (.sort u)

theorem checkBlockIdxSorts_of_typed {Ty : Typing} (run : TypingRun Ty) {env₁ : Env}
    {p : BlockShape} :
    ∀ l : List MemberShape,
      (∀ ms ∈ l, ∃ tfvs trest, openPisAtFvars (p.nP + ms.nIdx) ms.cvT.type 0 = some (tfvs, trest) ∧
        IndicesTyped Ty env₁ p.nP tfvs) →
      checkBlockIdxSorts (pureOps .verified) env₁ p l = .ok ()
  | [], _ => rfl
  | ms :: rest, h => by
    obtain ⟨tfvs, trest, hop, lit⟩ := h ms (List.mem_cons_self ..)
    have tail := checkBlockIdxSorts_of_typed run rest (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have hl : tfvs.length = p.nP + ms.nIdx := Verify.openPisAtFvars_length _ hop
    have fields : checkStructFieldSortsI (pureOps .verified) env₁ true false p.resSort p.nP
        (tfvs.drop p.nP) [] ms.nIdx = .ok () := by
      refine checkStructFieldSortsI_of_typed run ?_ ms.nIdx (by simp [hl])
      intro k fv hk
      obtain ⟨u, hu⟩ := lit k fv hk
      exact ⟨u, hu, ⟨fun h => absurd h (by decide), fun _ h => absurd h (by decide)⟩⟩
    simp [checkBlockIdxSorts, unwrapOr, hop, fields, tail, bind, Except.bind, pure, Except.pure]

/-! ## The strict certificates embed -/

theorem FieldsLiteral.toTyped {Ty : Typing}
    (emb : ∀ env d e ty, VLean.FamilySoundness.NestedLiteralInference.LiteralInfer env d e ty →
      Ty env d e ty) {env : Env}
    {isProp large : Bool} {s : ConLeche.Level} {nP : Nat} {fvs idxArgs : List ConLeche.Expr}
    (h : VLean.FamilySoundness.NestedLiteralCtors.FieldsLiteral env isProp large s nP fvs idxArgs) :
    FieldsTyped Ty env isProp large s nP fvs idxArgs := by
  intro k fv hk
  obtain ⟨u, lit, ok⟩ := h k fv hk
  exact ⟨u, emb _ _ _ _ lit, ok⟩

theorem CtorLiteral.toTyped {Ty : Typing}
    (emb : ∀ env d e ty, VLean.FamilySoundness.NestedLiteralInference.LiteralInfer env d e ty →
      Ty env d e ty) {env₀ env : Env} {T : ConLeche.Name}
    {lps : List ConLeche.Name} {nP nIdx : Nat} {resSort : ConLeche.Level} {isProp large : Bool}
    {cvTa cvC : ConstantVal} {nF : Nat}
    (h : VLean.FamilySoundness.NestedLiteralCtors.CtorLiteral env₀ env T lps nP nIdx resSort isProp
      large cvTa cvC nF) : CtorTyped Ty env₀ env T lps nP nIdx resSort isProp large cvTa cvC nF :=
  ⟨h.guards, ⟨h.typed.choose, emb _ _ _ _ h.typed.choose_spec⟩, h.strip, by
    obtain ⟨ps, rest, tbody, xs, resid, a, b, c, d, e, f, g, i, fields⟩ := h.opened
    exact ⟨ps, rest, tbody, xs, resid, a, b, c, d, e, f, g, i, FieldsLiteral.toTyped emb fields⟩⟩

/-! ## The relaxed specialization -/

/-- The literal judgment embeds into every reflexive relaxed one. -/
theorem literal_emb {cmp : Cmp} (refl : ∀ env d x, cmp env d x x) :
    ∀ env d e ty, VLean.FamilySoundness.NestedLiteralInference.LiteralInfer env d e ty →
      InferWith cmp env d e ty :=
  fun _ _ _ _ h => InferWith.ofLiteral refl h

/-- A constructor certificate for the relaxed judgment at a sound comparison. -/
abbrev CtorWith (cmp : Cmp) := CtorTyped (InferWith cmp)

/-- The formers' stage at a sound comparison. -/
theorem checkBlockInds_of_with {cmp : Cmp} (sound : CmpSound .verified cmp) {env : Env}
    {p : BlockShape} {isRec : Bool} {s : ConLeche.Level} {ms0 : MemberShape}
    {rest : List MemberShape} (hmem : p.members = ms0 :: rest)
    (guards : ∀ ms ∈ p.members, ConstantSyntax env ms.cvT)
    (typed : ∀ ms ∈ p.members, ∃ u, InferWith cmp env 0 ms.cvT.type (.sort u))
    (strip : ∀ ms ∈ p.members, ∃ ds, ms.cvT.type.stripPis (p.nP + ms.nIdx) = some (ds, .sort s))
    {ps : List ConLeche.Expr} (hps : ps.length = p.nP)
    (opens : ∀ ms ∈ p.members, ∃ body, openPisAtFvars p.nP ms.cvT.type 0 = some (ps, body)) :
    checkBlockInds (pureOps .verified) env p isRec =
      .ok (consBlockInds (p.withSort s) isRec (p.members.map (·.declared)) 0 env, p.withSort s) :=
  checkBlockInds_of_typed (inferWith_run sound) hmem guards typed strip hps opens

/-- The constructors' stage at a sound comparison. -/
theorem checkBlockCtors_of_with {cmp : Cmp} (sound : CmpSound .verified cmp) {env₀ env : Env}
    {p : BlockShape} (l : List MemberShape)
    (h : ∀ ms ∈ l, ∀ c ∈ ms.ctors, CtorWith cmp env₀ env ms.cvT.name p.lps p.nP ms.nIdx p.resSort
      p.isProp p.large ms.cvT c.1 c.2) :
    checkBlockCtors (pureOps .verified) env₀ env p l = .ok () :=
  checkBlockCtors_of_typed (inferWith_run sound) l h

/-- The index-sorts stage at a sound comparison. -/
theorem checkBlockIdxSorts_of_with {cmp : Cmp} (sound : CmpSound .verified cmp) {env₁ : Env}
    {p : BlockShape} (l : List MemberShape)
    (h : ∀ ms ∈ l, ∃ tfvs trest, openPisAtFvars (p.nP + ms.nIdx) ms.cvT.type 0 = some (tfvs, trest) ∧
      IndicesTyped (InferWith cmp) env₁ p.nP tfvs) :
    checkBlockIdxSorts (pureOps .verified) env₁ p l = .ok () :=
  checkBlockIdxSorts_of_typed (inferWith_run sound) l h

end VLean.FamilySoundness.NestedInferredStages
