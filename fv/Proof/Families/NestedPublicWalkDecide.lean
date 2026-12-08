import Proof.Families.NestedPublicStageCertificate
import Spec.Rules.Families.NestedPublicPositiveWalk

/-!
# Boolean readings of the public walk's structural side conditions

The side conditions of `WalkAt` that do not read the stage (scoping of the frame stack and of the
container parameters, the container instance's type `InstLit`, and the frame's group conditions) as
pure decision functions with soundness theorems. Nothing here runs a checker operation; each reads
the walk context's lookup (`ctx.find?`) and the walk's own terms.
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedPublicWalkDecide
open VLean.Core.Families.Nested.PublicCheck

/-! ## Scoping -/

def wScopedB : Nat → ConLeche.Expr → Bool
  | d, .fvar idx ty => decide (idx < d) && wScopedB idx ty
  | d, .app f a => wScopedB d f && wScopedB d a
  | d, .lam ty b => wScopedB d ty && wScopedB d b
  | d, .forallE ty b => wScopedB d ty && wScopedB d b
  | d, .letE ty v b => wScopedB d ty && wScopedB d v && wScopedB d b
  | d, .proj _ _ e => wScopedB d e
  | _, .bvar _ => true
  | _, .sort _ => true
  | _, .const .. => true
  | _, .lit _ => true

theorem wScopedB_sound : ∀ (e : ConLeche.Expr) (d : Nat), wScopedB d e = true →
    ConLeche.Expr.WScoped d e
  | .fvar idx ty, d, h => by
    simp only [wScopedB, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [ConLeche.Expr.WScoped]
    exact ⟨h.1, wScopedB_sound ty idx h.2⟩
  | .app f a, d, h => by
    simp only [wScopedB, Bool.and_eq_true] at h
    rw [ConLeche.Expr.WScoped]
    exact ⟨wScopedB_sound f d h.1, wScopedB_sound a d h.2⟩
  | .lam t b, d, h => by
    simp only [wScopedB, Bool.and_eq_true] at h
    rw [ConLeche.Expr.WScoped]
    exact ⟨wScopedB_sound t d h.1, wScopedB_sound b d h.2⟩
  | .forallE t b, d, h => by
    simp only [wScopedB, Bool.and_eq_true] at h
    rw [ConLeche.Expr.WScoped]
    exact ⟨wScopedB_sound t d h.1, wScopedB_sound b d h.2⟩
  | .letE t v b, d, h => by
    simp only [wScopedB, Bool.and_eq_true] at h
    rw [ConLeche.Expr.WScoped]
    exact ⟨wScopedB_sound t d h.1.1, wScopedB_sound v d h.1.2, wScopedB_sound b d h.2⟩
  | .proj s i e, d, h => by
    simp only [wScopedB] at h
    rw [ConLeche.Expr.WScoped]
    exact wScopedB_sound e d h
  | .bvar _, d, _ => by rw [ConLeche.Expr.WScoped]; trivial
  | .sort _, d, _ => by rw [ConLeche.Expr.WScoped]; trivial
  | .const .., d, _ => by rw [ConLeche.Expr.WScoped]; trivial
  | .lit _, d, _ => by rw [ConLeche.Expr.WScoped]; trivial

def progScopedB (ctx : ConLeche.NestCtx) (prog : List ConLeche.NestHole) : Bool :=
  prog.reverse.all fun hk => hk.key.ds.all (wScopedB (ctx.hiAt prog.length))

theorem progScopedB_sound {ctx : ConLeche.NestCtx} {prog : List ConLeche.NestHole}
    (h : progScopedB ctx prog = true) : ConLeche.ProgScoped ctx prog := by
  intro i hk hget x hx
  have mem : hk ∈ prog.reverse := List.mem_of_getElem? hget
  have := List.all_eq_true.mp h hk mem
  exact wScopedB_sound x _ (List.all_eq_true.mp this x hx)

/-! ## The container instance's type -/

def instLitOf (ctx : ConLeche.NestCtx) (hi : Nat) (key : ConLeche.NestKey) :
    Option (Nat × ConLeche.Expr) :=
  match ctx.find? key.cname with
  | some (.indInfo cvC _) =>
    if key.lvls.length = cvC.levelParams.length ∧ ConLeche.formerDefHeaded cvC = false ∧
        (cvC.type.stripPis key.ds.length).isSome = true then
      match ConLeche.instPisWith key.ds (cvC.type.instantiateLevelParams cvC.levelParams key.lvls) with
      | some cty =>
        match cty.piBinders.2 with
        | .sort s =>
          if (cty.piBinders.1.any fun b => b.nestOcc ctx.names ctx.nP hi) = false ∧
              ConLeche.Level.isEquiv s ctx.sort = some true then
            some (cty.piBinders.1.length, cty)
          else none
        | _ => none
      | none => none
    else none
  | _ => none

theorem instLitOf_sound {ctx : ConLeche.NestCtx} {hi : Nat} {key : ConLeche.NestKey} {nI : Nat}
    {cty : ConLeche.Expr} (h : instLitOf ctx hi key = some (nI, cty)) : InstLit ctx hi key nI cty := by
  unfold instLitOf at h
  cases hf : ctx.find? key.cname with
  | none => simp [hf] at h
  | some ci =>
    cases ci <;> simp only [hf] at h <;> try (simp at h; done)
    case indInfo cvC caps =>
      split at h
      · rename_i c1
        cases hi' : ConLeche.instPisWith key.ds
            (cvC.type.instantiateLevelParams cvC.levelParams key.lvls) with
        | none => simp [hi'] at h
        | some cty' =>
          simp only [hi'] at h
          cases hs : cty'.piBinders.2 with
          | sort s =>
            simp only [hs] at h
            split at h
            · rename_i c2
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              exact ⟨cvC, caps, s, hf, c1.1, c1.2.1, c1.2.2, hi', hs, c2.1, c2.2, rfl⟩
            · simp at h
          | _ => simp [hs] at h
      · simp at h

/-! ## A frame's group -/

/-- **The frame's group conditions**, as a reading: the group's constructors when the group is a
nonempty list of container formers at one instantiation, headed by a non-member non-`Quot` container
at the instantiation's parameter count, distinct, each with its instance type, the head's recorded
block holding the rest, and the group exactly the head and its mates. -/
def frameCtorsOf (ctx : ConLeche.NestCtx) (hi : Nat) (us : List ConLeche.Level)
    (ds : List ConLeche.Expr) (grp : List (ConLeche.Name × ConLeche.Expr)) :
    Option (List (ConLeche.ConstantVal × Nat)) :=
  match grp with
  | [] => none
  | hd :: tl =>
    if ctx.names.contains hd.1 = false ∧ hd.1 ≠ ConLeche.quotName ∧ (grp.map (·.1)).Nodup ∧
        (grp.all fun p => (instLitOf ctx hi ⟨p.1, us, ds⟩).map (·.2) == some p.2) = true ∧
        (tl.all fun p => (ConLeche.nestBlockOf ctx hd.1).contains p.1) = true ∧
        grp.map (·.1) = hd.1 :: ConLeche.nestFrameMates ctx hd.1 then
      match ConLeche.nestContainer ctx hd.1 with
      | some (k, _) =>
        if k = ds.length then ConLeche.groupCtors ctx ds.length (grp.map (·.1)) else none
      | none => none
    else none

theorem frameCtorsOf_sound {ctx : ConLeche.NestCtx} {hi : Nat} {us : List ConLeche.Level}
    {ds : List ConLeche.Expr} {grp : List (ConLeche.Name × ConLeche.Expr)}
    {ctors : List (ConLeche.ConstantVal × Nat)} (h : frameCtorsOf ctx hi us ds grp = some ctors) :
    grp ≠ [] ∧
    (ctx.names.contains (grp.headD default).1 = false ∧ (grp.headD default).1 ≠ ConLeche.quotName) ∧
    (∃ L, ConLeche.nestContainer ctx (grp.headD default).1 = some (ds.length, L)) ∧
    (grp.map (·.1)).Nodup ∧
    (∀ p ∈ grp, ∃ nI, InstLit ctx hi ⟨p.1, us, ds⟩ nI p.2) ∧
    (∀ p ∈ grp.tail, (ConLeche.nestBlockOf ctx (grp.headD default).1).contains p.1 = true) ∧
    grp.map (·.1) = (grp.headD default).1 :: ConLeche.nestFrameMates ctx (grp.headD default).1 ∧
    ConLeche.groupCtors ctx ds.length (grp.map (·.1)) = some ctors := by
  cases grp with
  | nil => simp [frameCtorsOf] at h
  | cons hd tl =>
    simp only [frameCtorsOf] at h
    split at h
    · rename_i c
      obtain ⟨c1, c2, c3, c4, c5, c6⟩ := c
      cases hc : ConLeche.nestContainer ctx hd.1 with
      | none => simp [hc] at h
      | some q =>
        obtain ⟨k, L⟩ := q
        simp only [hc] at h
        split at h
        · rename_i hk
          refine ⟨List.cons_ne_nil _ _, ⟨c1, c2⟩, ⟨L, ?_⟩, c3, ?_, ?_, c6, h⟩
          · show ConLeche.nestContainer ctx hd.1 = _
            rw [hc, hk]
          · intro p hp
            have := (List.all_eq_true.mp c4) p hp
            simp only [beq_iff_eq] at this
            cases hq : instLitOf ctx hi ⟨p.1, us, ds⟩ with
            | none => simp [hq] at this
            | some q =>
              simp only [hq, Option.map_some, Option.some.injEq] at this
              exact ⟨q.1, by rw [← this]; exact instLitOf_sound hq⟩
          · intro p hp
            exact List.all_eq_true.mp c5 p hp
        · simp at h
    · simp at h

end VLean.FamilySoundness.NestedPublicWalkDecide
