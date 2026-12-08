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

def contPre (act : List ConLeche.NestKey) (prog : List ConLeche.NestHole) (e : ConLeche.Expr) :
    Option (ConLeche.Expr × List ConLeche.Level × List ConLeche.Expr ×
      List (ConLeche.Name × ConLeche.Expr)) :=
  match e.getAppFn with
  | .const c us =>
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
  | _ => none

theorem contPre_sound {source : Environment} (heads : HeadSupport C.stage C.view)
    (P : ConLeche.NestCtorNf → Prop) {act : List ConLeche.NestKey} {prog : List ConLeche.NestHole}
    {e w : ConLeche.Expr} {us : List ConLeche.Level} {ds : List ConLeche.Expr}
    {grp : List (ConLeche.Name × ConLeche.Expr)} (h : contPre C act prog e = some (w, us, ds, grp))
    {n m : Nat} (dep kb : Nat) (hm : m < n)
    (hfr : WalkAt source C.stage C.ps C.view P C.ctx m
      (.frame act (ConLeche.nestWalkStack C.ctx prog ds) us ds grp)) :
    WalkAt source C.stage C.ps C.view P C.ctx n (.field act prog dep kb e (.nested (kb != 0)) w) := by
  unfold contPre at h
  cases hf : e.getAppFn with
  | const c us' =>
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
                (by rw [hf]) (headNormAt_sound heads hn) c2 c1 c3 hc c5 c4
                (fun x hx => by simpa using List.all_eq_true.mp c6 x hx)
                (fun x hx => by simpa using List.all_eq_true.mp c7 x hx)
                (fun x hx => wScopedB_sound x _ (List.all_eq_true.mp c8 x hx))
                (progScopedB_sound c9) (instLitOf_sound hi) c10 hhead hm hfr
          · simp at h
  | _ => simp [hf] at h

end VLean.FamilySoundness.NestedPublicWalkProducer
