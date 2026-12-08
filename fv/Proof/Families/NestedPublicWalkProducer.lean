import Proof.Families.NestedPublicWalkDecide
import Proof.Families.NestedPublicStageCertificate
import Proof.Families.NestedPublicNormalCertificate

/-!
# The finite producer of the public positive walk

`fieldP`, `teleP`, `ctorsP` and `frameP` are con-leche's positivity walk as pure functions over
finite certificates: each returns the walk judgment's outputs (a field's kind and normal form, a
telescope's kinds, walked fields and result) and the constructor rows it meets, in the order the
derivation records them. The stage's judgments are read by the finite producers `normAt`, `headNormAt`,
`inferAtTypeG` and `keyAtB` of the stage certificates; the structural conditions by
`NestedPublicWalkDecide`. No checker operation is evaluated.

Termination is by an explicit gas `g`, spent at every call; the `WalkAt` fuel index `n` is a separate
argument, decreasing exactly where `WalkAt` requires it (a pi and a container instance). Soundness:
a successful run, whose rows satisfy `P`, is a `WalkAt` derivation of the same judgment at index `n`.
The caller supplies `HeadSupport` and the literal slots' entries.
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedPublicWalkProducer
open VLean.Core VLean.Core.Families VLean.Core.Families.Nested.PublicCheck
open VLean.FamilySoundness.NestedPublicWalkDecide VLean.FamilySoundness.NestedPublicNormalCertificate
  VLean.FamilySoundness.NestedPublicStageCertificate VLean.FamilySoundness.NestedDecodeView
  VLean.FamilySoundness.NestedPublicInferCertificate VLean.FamilySoundness.NestedViewCertificate

/-- The walk's configuration: the literal slots, the stage and its view, the stage's universe names,
the producers' fuels and the positivity context. -/
structure Cfg where
  natSlot : Option Nat
  strSlot : Option Nat
  stage : Context
  view : ConLeche.Env
  ps : List ConLeche.Name
  nfuel : Nat
  ifuel : Nat
  wfuel : Nat
  ctx : ConLeche.NestCtx

variable (C : Cfg)

/-! ## The leaf cases -/

def fieldConst (prog : List ConLeche.NestHole) (e : ConLeche.Expr) :
    Option (ConLeche.NestFieldKind × ConLeche.Expr) :=
  match normAt C.stage C.view C.ps C.wfuel e with
  | some w =>
    if w.nestOcc C.ctx.names C.ctx.nP (C.ctx.hiAt prog.length) = false then
      some (.ordinary, if e.nestOcc C.ctx.names C.ctx.nP (C.ctx.hiAt prog.length) then w else e)
    else none
  | none => none

theorem fieldConst_sound {source : Environment} (heads : HeadSupport C.stage C.view)
    (P : ConLeche.NestCtorNf → Prop) {prog : List ConLeche.NestHole} {e : ConLeche.Expr}
    {k : ConLeche.NestFieldKind} {nb : ConLeche.Expr} (h : fieldConst C prog e = some (k, nb))
    (n : Nat) (act : List ConLeche.NestKey) (dep kb : Nat) :
    WalkAt source C.stage C.ps C.view P C.ctx (n + 1) (.field act prog dep kb e k nb) := by
  unfold fieldConst at h
  cases hn : normAt C.stage C.view C.ps C.wfuel e with
  | none => simp [hn] at h
  | some w =>
    simp only [hn] at h
    split at h
    · rename_i hocc
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact .const (normAt_sound heads hn) hocc
    · simp at h

def piPre (prog : List ConLeche.NestHole) (e : ConLeche.Expr) : Option (ConLeche.Expr × ConLeche.Expr) :=
  match e with
  | .forallE a b =>
    if headNormAt C.stage C.view C.ps C.wfuel e == some e &&
        e.nestOcc C.ctx.names C.ctx.nP (C.ctx.hiAt prog.length) &&
        !a.nestOcc C.ctx.names C.ctx.nP (C.ctx.hiAt prog.length) then some (a, b) else none
  | _ => none

theorem piPre_sound (heads : HeadSupport C.stage C.view) {prog : List ConLeche.NestHole}
    {e a b : ConLeche.Expr} (h : piPre C prog e = some (a, b)) :
    e = .forallE a b ∧ HeadNormalAt C.stage C.ps e (.forallE a b) ∧
      (ConLeche.Expr.forallE a b).nestOcc C.ctx.names C.ctx.nP (C.ctx.hiAt prog.length) = true ∧
      a.nestOcc C.ctx.names C.ctx.nP (C.ctx.hiAt prog.length) = false := by
  cases e <;> simp only [piPre] at h <;> try (simp at h; done)
  case forallE a0 b0 =>
    split at h
    · rename_i c
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at c
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, headNormAt_sound heads c.1.1, c.1.2, c.2⟩
    · simp at h

def holePre (kb : Nat) (prog : List ConLeche.NestHole) (e : ConLeche.Expr) :
    Option (ConLeche.NestFieldKind × ConLeche.Expr) :=
  match headNormAt C.stage C.view C.ps C.wfuel e with
  | some w =>
    match w.getAppFn with
    | .fvar i _ =>
      if w.nestOcc C.ctx.names C.ctx.nP (C.ctx.hiAt prog.length) = true ∧ C.ctx.nP ≤ i ∧
          i < C.ctx.hiAt 0 ∧ w.getAppArgs.length = C.ctx.nIdxs.getD (i - C.ctx.nP) 0 ∧
          (w.getAppArgs.all fun x => !x.nestOcc C.ctx.names C.ctx.nP (C.ctx.hiAt prog.length)) = true then
        some ((if kb = 0 then .recursive (i - C.ctx.nP) else .reflexive (i - C.ctx.nP)), w)
      else none
    | _ => none
  | none => none

theorem holePre_sound {source : Environment} (heads : HeadSupport C.stage C.view)
    (P : ConLeche.NestCtorNf → Prop) {kb : Nat} {prog : List ConLeche.NestHole} {e : ConLeche.Expr}
    {k : ConLeche.NestFieldKind} {nb : ConLeche.Expr} (h : holePre C kb prog e = some (k, nb))
    (n : Nat) (act : List ConLeche.NestKey) (dep : Nat) :
    WalkAt source C.stage C.ps C.view P C.ctx (n + 1) (.field act prog dep kb e k nb) := by
  unfold holePre at h
  cases hn : headNormAt C.stage C.view C.ps C.wfuel e with
  | none => simp [hn] at h
  | some w =>
    simp only [hn] at h
    cases hf : w.getAppFn with
    | fvar i ty =>
      simp only [hf] at h
      split at h
      · rename_i c
        obtain ⟨c1, c2, c3, c4, c5⟩ := c
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact .hole (headNormAt_sound heads hn) c1 hf c2 c3 c4 (fun x hx => by
          simpa using List.all_eq_true.mp c5 x hx)
      · simp at h
    | _ => simp [hf] at h

def frameHolePre (prog : List ConLeche.NestHole) (e : ConLeche.Expr) :
    Option (ConLeche.NestFieldKind × ConLeche.Expr) :=
  match headNormAt C.stage C.view C.ps C.wfuel e with
  | some w =>
    match w.getAppFn with
    | .fvar i _ =>
      match prog.reverse[i - C.ctx.hiAt 0]? with
      | some h =>
        if w.nestOcc C.ctx.names C.ctx.nP (C.ctx.hiAt prog.length) = true ∧ C.ctx.hiAt 0 ≤ i ∧
            i < C.ctx.hiAt prog.length ∧
            (w.getAppArgs.all fun x => !x.nestOcc C.ctx.names C.ctx.nP (C.ctx.hiAt prog.length)) = true ∧
            w.getAppArgs.length = h.nIdx then some (.inProgress, w) else none
      | none => none
    | _ => none
  | none => none

theorem frameHolePre_sound {source : Environment} (heads : HeadSupport C.stage C.view)
    (P : ConLeche.NestCtorNf → Prop) {prog : List ConLeche.NestHole} {e : ConLeche.Expr}
    {k : ConLeche.NestFieldKind} {nb : ConLeche.Expr} (h : frameHolePre C prog e = some (k, nb))
    (n : Nat) (act : List ConLeche.NestKey) (dep kb : Nat) :
    WalkAt source C.stage C.ps C.view P C.ctx (n + 1) (.field act prog dep kb e k nb) := by
  unfold frameHolePre at h
  cases hn : headNormAt C.stage C.view C.ps C.wfuel e with
  | none => simp [hn] at h
  | some w =>
    simp only [hn] at h
    cases hf : w.getAppFn with
    | fvar i ty =>
      simp only [hf] at h
      cases hk : prog.reverse[i - C.ctx.hiAt 0]? with
      | none => simp [hk] at h
      | some hh =>
        simp only [hk] at h
        split at h
        · rename_i c
          obtain ⟨c1, c2, c3, c4, c5⟩ := c
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact .frameHole (headNormAt_sound heads hn) c1 hf c2 c3 hk
            (fun x hx => by simpa using List.all_eq_true.mp c4 x hx) c5
        · simp at h
    | _ => simp [hf] at h

/-! ## The container case -/

/-- The group's types: each named container's instance type at the key `(us, ds)`. -/
def grpTypes (ctx : ConLeche.NestCtx) (hi : Nat) (us : List ConLeche.Level) (ds : List ConLeche.Expr) :
    List ConLeche.Name → Option (List (ConLeche.Name × ConLeche.Expr))
  | [] => some []
  | c :: cs =>
    match instLitOf ctx hi ⟨c, us, ds⟩ with
    | some q =>
      match grpTypes ctx hi us ds cs with
      | some rest => some ((c, q.2) :: rest)
      | none => none
    | none => none

theorem grpTypes_names {ctx : ConLeche.NestCtx} {hi : Nat} {us : List ConLeche.Level}
    {ds : List ConLeche.Expr} :
    ∀ {names : List ConLeche.Name} {grp : List (ConLeche.Name × ConLeche.Expr)},
      grpTypes ctx hi us ds names = some grp → grp.map (·.1) = names
  | [], grp, h => by simp [grpTypes] at h; subst h; rfl
  | c :: cs, grp, h => by
    simp only [grpTypes] at h
    cases hq : instLitOf ctx hi ⟨c, us, ds⟩ with
    | none => simp [hq] at h
    | some q =>
      cases hr : grpTypes ctx hi us ds cs with
      | none => simp [hq, hr] at h
      | some rest =>
        simp only [hq, hr, Option.some.injEq] at h
        subst h
        simp [grpTypes_names hr]

/-- The container head a field exposes literally, or at a root constructor (`act = []`) through the identity
`let` whose value has a literal container head. -/
def contHead (act : List ConLeche.NestKey) (e : ConLeche.Expr) : Option (ConLeche.Name × List ConLeche.Level) :=
  match e.getAppFn with
  | .const c us => some (c, us)
  | _ =>
    match act, e with
    | [], .letE _ v (.bvar 0) =>
      match v.getAppFn with
      | .const c us => some (c, us)
      | _ => none
    | _, _ => none

theorem contHead_spec {act : List ConLeche.NestKey} {e : ConLeche.Expr} {c : ConLeche.Name}
    {us : List ConLeche.Level} (h : contHead act e = some (c, us)) :
    e.getAppFn = .const c us ∨
      (act = [] ∧ ∃ ty v, e = .letE ty v (.bvar 0) ∧ v.getAppFn = .const c us) := by
  unfold contHead at h
  cases hf : e.getAppFn with
  | const c' us' =>
    rw [hf] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact Or.inl rfl
  | _ =>
    rw [hf] at h
    right
    cases act with
    | cons a as => simp at h
    | nil =>
      cases e with
      | letE ty v b =>
        cases b with
        | bvar i =>
          cases i with
          | zero =>
            simp only at h
            cases hv : v.getAppFn <;> simp [hv] at h
            rename_i c' us'
            obtain ⟨rfl, rfl⟩ := h
            exact ⟨rfl, ty, v, rfl, hv⟩
          | succ _ => simp at h
        | _ => simp at h
      | _ => simp at h

def contPre (act : List ConLeche.NestKey) (prog : List ConLeche.NestHole) (e : ConLeche.Expr) :
    Option (ConLeche.Expr × List ConLeche.Level × List ConLeche.Expr ×
      List (ConLeche.Name × ConLeche.Expr)) :=
  match contHead act e with
  | some (c, us) =>
    match headNormAt C.stage C.view C.ps C.wfuel e with
    | some w =>
      match ConLeche.nestContainer C.ctx c with
      | some (nPc, _) =>
        match instLitOf C.ctx (C.ctx.hiAt prog.length) ⟨c, us, w.getAppArgs.take nPc⟩ with
        | some (nI, _) =>
          if w.getAppFn == .const c us &&
              w.nestOcc C.ctx.names C.ctx.nP (C.ctx.hiAt prog.length) &&
              C.ctx.names.contains c == false && c != ConLeche.quotName &&
              w.getAppArgs.length == nPc + nI &&
              (w.getAppArgs.drop nPc).all (fun x =>
                !x.nestOcc C.ctx.names C.ctx.nP (C.ctx.hiAt prog.length)) &&
              (w.getAppArgs.take nPc).all (fun x =>
                x.bvarB == 0 && decide (x.fvarB ≤ C.ctx.hiAt prog.length)) &&
              (w.getAppArgs.take nPc).all (wScopedB (C.ctx.hiAt prog.length)) &&
              progScopedB C.ctx prog &&
              decide (({ cname := c, lvls := us, ds := w.getAppArgs.take nPc } : ConLeche.NestKey) ∉ act)
          then
            (grpTypes C.ctx
              (C.ctx.hiAt (ConLeche.nestWalkStack C.ctx prog (w.getAppArgs.take nPc)).length) us
              (w.getAppArgs.take nPc) (c :: ConLeche.nestFrameMates C.ctx c)).map
              fun grp => (w, us, w.getAppArgs.take nPc, grp)
          else none
        | none => none
      | none => none
    | none => none
  | none => none

theorem contPre_sound {source : Environment} (heads : HeadSupport C.stage C.view)
    (P : ConLeche.NestCtorNf → Prop) {act : List ConLeche.NestKey} {prog : List ConLeche.NestHole}
    {e w : ConLeche.Expr} {us : List ConLeche.Level} {ds : List ConLeche.Expr}
    {grp : List (ConLeche.Name × ConLeche.Expr)} (h : contPre C act prog e = some (w, us, ds, grp))
    {n m : Nat} (dep kb : Nat) (hm : m < n)
    (hfr : WalkAt source C.stage C.ps C.view P C.ctx m
      (.frame act (ConLeche.nestWalkStack C.ctx prog ds) us ds grp)) :
    WalkAt source C.stage C.ps C.view P C.ctx n (.field act prog dep kb e (.nested (kb != 0)) w) := by
  unfold contPre at h
  cases hf : contHead act e with
  | some q0 =>
    obtain ⟨c, us'⟩ := q0
    simp only [hf] at h
    cases hn : headNormAt C.stage C.view C.ps C.wfuel e with
    | none => simp [hn] at h
    | some w' =>
      simp only [hn] at h
      cases hc : ConLeche.nestContainer C.ctx c with
      | none => simp [hc] at h
      | some q =>
        obtain ⟨nPc, L⟩ := q
        simp only [hc] at h
        cases hi : instLitOf C.ctx (C.ctx.hiAt prog.length) ⟨c, us', w'.getAppArgs.take nPc⟩ with
        | none => simp [hi] at h
        | some q =>
          obtain ⟨nI, cty⟩ := q
          simp only [hi] at h
          split at h
          · rename_i c0
            simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq] at c0
            obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩, c8⟩, c9⟩, c10⟩ := c0
            cases hg : grpTypes C.ctx
                (C.ctx.hiAt (ConLeche.nestWalkStack C.ctx prog (w'.getAppArgs.take nPc)).length) us'
                (w'.getAppArgs.take nPc) (c :: ConLeche.nestFrameMates C.ctx c) with
            | none => simp [hg] at h
            | some g0 =>
              simp only [hg, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl, rfl⟩ := h
              have names := grpTypes_names hg
              have hhead : (g0.headD default).1 = c := by
                cases g0 with
                | nil => simp at names
                | cons a r => simpa using (List.cons.inj names).1
              exact .cont (c := c) (us := us') (L := L) (nPc := nPc) (nI := nI) (cty := cty) (grp := g0)
                (contHead_spec hf) (headNormAt_sound heads hn) c2 c1 c3 hc c5 c4
                (fun x hx => by simpa using List.all_eq_true.mp c6 x hx)
                (fun x hx => by simpa using List.all_eq_true.mp c7 x hx)
                (fun x hx => wScopedB_sound x _ (List.all_eq_true.mp c8 x hx))
                (progScopedB_sound c9) (instLitOf_sound hi) c10 hhead hm hfr
          · simp at h
  | none => simp [hf] at h

/-! ## The walk -/

open ConLeche (NestKey NestHole NestFieldKind NestCtorNf) in
mutual

/-- **A field's walk**: its kind, normal form and the constructor rows its container frames record. -/
def fieldP : Nat → Nat → List NestKey → List NestHole → Nat → Nat → ConLeche.Expr →
    Option (NestFieldKind × ConLeche.Expr × List NestCtorNf)
  | 0, _, _, _, _, _, _ => none
  | _ + 1, 0, _, _, _, _, _ => none
  | g + 1, n + 1, act, prog, dep, kb, e =>
    match fieldConst C prog e with
    | some (k, nb) => some (k, nb, [])
    | none =>
    match piPre C prog e with
    | some (a, b) =>
      (fieldP g n act prog (dep + 1) (kb + 1) (b.instantiate1 (.fvar dep a))).map
        fun q => (q.1, .forallE a (q.2.1.abstract1 dep), q.2.2)
    | none =>
    match holePre C kb prog e with
    | some (k, nb) => some (k, nb, [])
    | none =>
    match frameHolePre C prog e with
    | some (k, nb) => some (k, nb, [])
    | none =>
    match contPre C act prog e with
    | some (w, us, ds, grp) =>
      (frameP g n act (ConLeche.nestWalkStack C.ctx prog ds) us ds grp).map
        fun rows => (.nested (kb != 0), w, rows)
    | none => none

/-- **A constructor's field telescope**: the fields' kinds, walked forms, the result and the rows. -/
def teleP : Nat → Nat → List NestKey → List NestHole → Nat → Nat → Nat → ConLeche.Expr →
    Option (List NestFieldKind × List ConLeche.Expr × ConLeche.Expr × List NestCtorNf)
  | 0, _, _, _, _, _, _, _ => none
  | _ + 1, _, _, _, _, 0, _, cur => some ([], [], cur, [])
  | g + 1, n, act, prog, base, nF + 1, j, .forallE a b =>
    match fieldP g n act prog (base + j) 0 a with
    | some (k, nd, r1) =>
      match teleP g n act prog base nF (j + 1) (b.instantiate1 (.fvar (base + j) a)) with
      | some (ks, nds, res, r2) => some (k :: ks, nd :: nds, res, r1 ++ r2)
      | none => none
    | none => none
  | _ + 1, _, _, _, _, _ + 1, _, _ => none

/-- **A frame's constructors**: every constructor's crest typed, its fields walked, its row. -/
def ctorsP : Nat → Nat → List NestKey → List NestHole → Nat → List ConLeche.Level →
    List ConLeche.Expr → List ConLeche.Name → List ConLeche.Expr →
    List (ConLeche.ConstantVal × Nat) → Option (List NestCtorNf)
  | 0, _, _, _, _, _, _, _, _, _ => none
  | _ + 1, _, _, _, _, _, _, _, _, [] => some []
  | g + 1, n, act, prog, hi, us, ds, names, holes, (cv, nF) :: cs =>
    if ConLeche.Name.nodup cv.levelParams = true then
      match ConLeche.nestCrest names us ds holes (cv.type.instantiateLevelParams cv.levelParams us) with
      | some crest =>
        match inferAtTypeG C.natSlot C.strSlot C.stage C.view C.ps C.nfuel C.ifuel hi crest with
        | some (.sort _) =>
          match teleP g n act prog hi nF 0 crest with
          | some (ks, nds, cur, r1) =>
            if ((List.range nF).any fun i => ks.getD i .ordinary != .ordinary &&
                  ConLeche.structUsedLater (ConLeche.closeTelescope nds hi cur) 0 i) = false ∧
                ConLeche.nestResHead cur = true ∧
                (cur.getAppArgs.all fun x => !x.nestOcc C.ctx.names C.ctx.nP hi) = true then
              match ctorsP g n act prog hi us ds names holes cs with
              | some r2 => some (r1 ++ ConLeche.nestCtorNf C.ctx prog hi us ds cv nds cur :: r2)
              | none => none
            else none
          | none => none
        | _ => none
      | none => none
    else none

/-- **A frame's walk**: the group's conditions, every member's family key, the constructors. -/
def frameP : Nat → Nat → List NestKey → List NestHole → List ConLeche.Level → List ConLeche.Expr →
    List (ConLeche.Name × ConLeche.Expr) → Option (List NestCtorNf)
  | 0, _, _, _, _, _, _ => none
  | g + 1, n, act, prog, us, ds, grp =>
    match frameCtorsOf C.ctx (C.ctx.hiAt prog.length) us ds grp with
    | some ctors =>
      if (grp.all fun p => keyAtB C.natSlot C.strSlot C.stage C.view C.ps C.nfuel C.ifuel C.ctx
          (C.ctx.hiAt prog.length) p.1 us ds) = true then
        ctorsP g n (ConLeche.grpKeys us ds grp ++ act)
          ((ConLeche.grpNews us ds (C.ctx.hiAt prog.length) grp).reverse ++ prog)
          (C.ctx.hiAt prog.length + grp.length) us ds (grp.map (·.1))
          (ConLeche.grpHoles (C.ctx.hiAt prog.length) grp) ctors
      else none
    | none => none

end

/-! ## Soundness -/

section Sound
variable {source : Environment}
  (natEntry : ∀ s, C.natSlot = some s → ∃ x : NatEntry source, x.slot = s)
  (strEntry : ∀ s, C.strSlot = some s → ∃ x : StringEntry source, x.slot = s)
  (heads : HeadSupport C.stage C.view) (P : ConLeche.NestCtorNf → Prop)

include natEntry strEntry heads in
theorem walkP_sound : ∀ g : Nat,
    (∀ n act prog dep kb e k nb rows, fieldP C g n act prog dep kb e = some (k, nb, rows) →
      (∀ r ∈ rows, P r) →
      WalkAt source C.stage C.ps C.view P C.ctx n (.field act prog dep kb e k nb)) ∧
    (∀ n act prog base nF j cur ks nds res rows,
      teleP C g n act prog base nF j cur = some (ks, nds, res, rows) → (∀ r ∈ rows, P r) →
      WalkAt source C.stage C.ps C.view P C.ctx n (.tele act prog base nF j cur ks nds res)) ∧
    (∀ n act prog hi us ds names holes cs rows,
      ctorsP C g n act prog hi us ds names holes cs = some rows → (∀ r ∈ rows, P r) →
      WalkAt source C.stage C.ps C.view P C.ctx n (.ctors act prog hi us ds names holes cs)) ∧
    (∀ n act prog us ds grp rows, frameP C g n act prog us ds grp = some rows → (∀ r ∈ rows, P r) →
      WalkAt source C.stage C.ps C.view P C.ctx n (.frame act prog us ds grp)) := by
  intro g
  induction g with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro n act prog dep kb e k nb rows h; simp [fieldP] at h
    · intro n act prog base nF j cur ks nds res rows h; simp [teleP] at h
    · intro n act prog hi us ds names holes cs rows h; simp [ctorsP] at h
    · intro n act prog us ds grp rows h; simp [frameP] at h
  | succ g ih =>
    obtain ⟨ihf, iht, ihc, ihr⟩ := ih
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro n act prog dep kb e k nb rows h hr
      cases n with
      | zero => simp [fieldP] at h
      | succ n =>
        simp only [fieldP] at h
        cases hc : fieldConst C prog e with
        | some q =>
          obtain ⟨k0, nb0⟩ := q
          simp only [hc, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact fieldConst_sound C heads P hc n act dep kb
        | none =>
          simp only [hc] at h
          cases hp : piPre C prog e with
          | some q =>
            obtain ⟨a, b⟩ := q
            simp only [hp] at h
            cases hf : fieldP C g n act prog (dep + 1) (kb + 1) (b.instantiate1 (.fvar dep a)) with
            | none => simp [hf] at h
            | some q2 =>
              obtain ⟨k2, nb2, rows2⟩ := q2
              simp only [hf, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              obtain ⟨lit, hw, hocc, ha⟩ := piPre_sound C heads hp
              exact .pi lit hw hocc ha (Nat.lt_succ_self n)
                (ihf n act prog (dep + 1) (kb + 1) _ k2 nb2 rows2 hf hr)
          | none =>
            simp only [hp] at h
            cases hh : holePre C kb prog e with
            | some q =>
              obtain ⟨k0, nb0⟩ := q
              simp only [hh, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              exact holePre_sound C heads P hh n act dep
            | none =>
              simp only [hh] at h
              cases hfh : frameHolePre C prog e with
              | some q =>
                obtain ⟨k0, nb0⟩ := q
                simp only [hfh, Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl, rfl⟩ := h
                exact frameHolePre_sound C heads P hfh n act dep kb
              | none =>
                simp only [hfh] at h
                cases hct : contPre C act prog e with
                | none => simp [hct] at h
                | some q =>
                  obtain ⟨w, us, ds, grp⟩ := q
                  simp only [hct] at h
                  cases hfr : frameP C g n act (ConLeche.nestWalkStack C.ctx prog ds) us ds grp with
                  | none => simp [hfr] at h
                  | some rows2 =>
                    simp only [hfr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
                    obtain ⟨rfl, rfl, rfl⟩ := h
                    exact contPre_sound C heads P hct dep kb (Nat.lt_succ_self n)
                      (ihr n act _ us ds grp rows2 hfr hr)
    · intro n act prog base nF j cur ks nds res rows h hr
      cases nF with
      | zero =>
        simp only [teleP, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        exact .teleNil
      | succ nF =>
        cases cur with
        | forallE a b =>
          simp only [teleP] at h
          cases hf : fieldP C g n act prog (base + j) 0 a with
          | none => simp [hf] at h
          | some q =>
            obtain ⟨k, nd, r1⟩ := q
            simp only [hf] at h
            cases ht : teleP C g n act prog base nF (j + 1) (b.instantiate1 (.fvar (base + j) a)) with
            | none => simp [ht] at h
            | some q2 =>
              obtain ⟨ks', nds', res', r2⟩ := q2
              simp only [ht, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl, rfl⟩ := h
              exact .teleCons (Nat.le_refl n)
                (ihf n act prog (base + j) 0 a k nd r1 hf
                  (fun r hr1 => hr r (List.mem_append_left _ hr1)))
                (Nat.le_refl n)
                (iht n act prog base nF (j + 1) _ ks' nds' res' r2 ht
                  (fun r hr1 => hr r (List.mem_append_right _ hr1)))
        | _ => simp [teleP] at h
    · intro n act prog hi us ds names holes cs rows h hr
      cases cs with
      | nil =>
        simp only [ctorsP, Option.some.injEq] at h
        subst h
        exact .ctorsNil
      | cons q cs' =>
        obtain ⟨cv, nF⟩ := q
        simp only [ctorsP] at h
        split at h
        · rename_i hnd
          cases hcr : ConLeche.nestCrest names us ds holes
              (cv.type.instantiateLevelParams cv.levelParams us) with
          | none => simp [hcr] at h
          | some crest =>
            simp only [hcr] at h
            cases hty : inferAtTypeG C.natSlot C.strSlot C.stage C.view C.ps C.nfuel C.ifuel hi crest with
            | none => simp [hty] at h
            | some ty =>
              cases ty with
              | sort sv =>
                simp only [hty] at h
                cases ht : teleP C g n act prog hi nF 0 crest with
                | none => simp [ht] at h
                | some q =>
                  obtain ⟨ks, nds, cur, r1⟩ := q
                  simp only [ht] at h
                  split at h
                  · rename_i hc3
                    obtain ⟨u4, res, idx⟩ := hc3
                    cases hr2 : ctorsP C g n act prog hi us ds names holes cs' with
                    | none => simp [hr2] at h
                    | some r2 =>
                      simp only [hr2, Option.some.injEq] at h
                      subst h
                      exact .ctorsCons hnd hcr
                        (inferAtTypeG_sound C.natSlot C.strSlot natEntry strEntry heads C.nfuel C.ifuel
                          _ _ _ hty)
                        (hr _ (List.mem_append_right _ (List.mem_cons_self ..))) (Nat.le_refl n)
                        (iht n act prog hi nF 0 crest ks nds cur r1 ht
                          (fun r hr1 => hr r (List.mem_append_left _ hr1)))
                        u4 res idx (Nat.le_refl n)
                        (ihc n act prog hi us ds names holes cs' r2 hr2
                          (fun r hr1 => hr r (List.mem_append_right _ (List.mem_cons_of_mem _ hr1))))
                  · simp at h
              | _ => simp [hty] at h
        · simp at h
    · intro n act prog us ds grp rows h hr
      simp only [frameP] at h
      cases hfc : frameCtorsOf C.ctx (C.ctx.hiAt prog.length) us ds grp with
      | none => simp [hfc] at h
      | some ctors =>
        simp only [hfc] at h
        split at h
        · rename_i hk
          obtain ⟨hne, hhd, hhdC, hnd, hinst, hblk, hgrp, hctors⟩ := frameCtorsOf_sound hfc
          exact .frame hne hhd hhdC hnd hinst hblk hgrp hctors
            (fun p hp => keyAtB_sound C.natSlot C.strSlot natEntry strEntry heads C.nfuel C.ifuel
              (List.all_eq_true.mp hk p hp)) (Nat.le_refl n)
            (ihc n _ _ _ _ _ _ _ ctors rows h hr)
        · simp at h

end Sound

end VLean.FamilySoundness.NestedPublicWalkProducer
