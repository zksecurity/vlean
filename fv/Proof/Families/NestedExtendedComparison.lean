import Proof.Families.NestedBinderComparison
import Proof.Families.NestedTermComparison

/-!
# The extended finite comparison: aliases, wrapper pairs, head reducts and `∀` telescopes

`termCmp` compares two types up to levels, an authenticated wrapper pair and a shared head reduct.
This module adds, in a new comparison `extendedCmp`, the transparent nullary alias of an inductive
family (`Lean.SyntaxNodeKind := Lean.Name`) at every eagerness (`aliasCmp`), and the finite `∀`
telescope comparison `convB` at a fixed bound. It is reflexive and sound for the verified checker at
either eagerness. The finite decision `cmpExtendedB` (the old `cmpB`, `aliasPairB`, `convB` at 256) is
sound for it, and `termTypeExtended` is the finite producer of `TermInfer extendedCmp`. Nothing runs
the checker to accept; the old comparison and producer are unchanged.
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedExtendedComparison
open ConLeche VLean.FamilySoundness.NestedTermInference VLean.FamilySoundness.NestedRigidCompare VLean.FamilySoundness.NestedAliasCompare
  VLean.FamilySoundness.NestedRelaxedInference VLean.FamilySoundness.NestedTermComparison
  VLean.FamilySoundness.NestedTermCertificate VLean.FamilySoundness.NestedBinderComparison

/-! ## An alias against its target at every eagerness -/

section Walk

variable (mode : CheckMode) (eager : Bool) (r : CoreFns) (env : Env) (d : Nat)

theorem lazyDelta_alias_left_e {N C : Name} {cvN : ConstantVal} {hint : ReducibilityHint}
    (hN : env.find? N = some (.defnInfo cvN (.const C []) hint)) (hlN : cvN.levelParams = [])
    {cvC : ConstantVal} {caps : IndCaps} (hC : env.find? C = some (.indInfo cvC caps))
    (hnz : C ≠ natZeroName)
    (hw : r.whnfCore true d (.const C []) = .ok (.const C [])) :
    lazyDeltaReduction mode eager r env d defeqLoopFuel (.const N []) (.const C []) =
      .ok (.verdict true) := by
  obtain ⟨n, hn⟩ := defeqLoopFuel_succ
  obtain ⟨o1, -⟩ := defeqOffset_const_const r d N C hnz
  rw [hn]
  cases eager <;>
  simp [lazyDeltaReduction, lazyDeltaStep, o1, reduceNat_const, unfoldableHead, hN, hC, hlN,
    Expr.hasFvar, Expr.getAppFn, Expr.headIsProj, tryUnfoldProjApp, unfoldDefinition,
    Expr.instantiateLevelParams, Expr.getAppArgs, Expr.mkAppN, hw, deltaQuick, quickDefEq, bind, Except.bind,
    pure, Except.pure]

theorem lazyDelta_alias_right_e {N C : Name} {cvN : ConstantVal} {hint : ReducibilityHint}
    (hN : env.find? N = some (.defnInfo cvN (.const C []) hint)) (hlN : cvN.levelParams = [])
    {cvC : ConstantVal} {caps : IndCaps} (hC : env.find? C = some (.indInfo cvC caps))
    (hnz : C ≠ natZeroName)
    (hw : r.whnfCore true d (.const C []) = .ok (.const C [])) :
    lazyDeltaReduction mode eager r env d defeqLoopFuel (.const C []) (.const N []) =
      .ok (.verdict true) := by
  obtain ⟨n, hn⟩ := defeqLoopFuel_succ
  obtain ⟨-, o2⟩ := defeqOffset_const_const r d N C hnz
  rw [hn]
  cases eager <;>
  simp [lazyDeltaReduction, lazyDeltaStep, o2, reduceNat_const, unfoldableHead, hN, hC, hlN,
    Expr.hasFvar, Expr.getAppFn, Expr.headIsProj, tryUnfoldProjApp, unfoldDefinition,
    Expr.instantiateLevelParams, Expr.getAppArgs, Expr.mkAppN, hw, deltaQuick, quickDefEq, bind, Except.bind,
    pure, Except.pure]

theorem defeqBody_alias_e {x y : ConLeche.Expr} (hxy : (x == y) = false)
    (h1 : ctorTargetFor env eager x y = none) (h2 : ctorTargetFor env eager y x = none)
    (hq : quickDefEq mode r d x y = .ok none) (hp : propIrrel r env d x y = .ok false)
    (hwx : r.whnfCore true d x = .ok x) (hwy : r.whnfCore true d y = .ok y)
    (hl : lazyDeltaReduction mode eager r env d defeqLoopFuel x y = .ok (.verdict true)) :
    defeqBody mode eager r env d x y = .ok true := by
  unfold defeqBody defeqLazy
  simp [hxy, h1, h2, bind, Except.bind, hq, hp, hwx, hwy, hl, pure, Except.pure]

theorem whnfCore_const_e (c : Name) (us : List ConLeche.Level) :
    (pureFns .verified eager env).whnfCore true d (.const c us) = .ok (.const c us) := by
  rw [whnfCore_def, whnfCore_unfold]; rfl

end Walk

/-- **An alias compares equal to its target**, in both orientations, at either eagerness. -/
theorem isDefEqCore_alias_e (env : Env) (d : Nat) (eager : Bool) {N C : Name} {cvN cvC : ConstantVal}
    {hint : ReducibilityHint} {caps : IndCaps} {s : ConLeche.Level}
    (hN : env.find? N = some (.defnInfo cvN (.const C []) hint)) (hlN : cvN.levelParams = [])
    (htN : cvN.type = .sort s)
    (hC : env.find? C = some (.indInfo cvC caps)) (hlC : cvC.levelParams = [])
    (htC : cvC.type = .sort s) (hne : N ≠ C) (hnz : C ≠ natZeroName) :
    isDefEqCore .verified eager env d (.const N []) (.const C []) = .ok true ∧
    isDefEqCore .verified eager env d (.const C []) (.const N []) = .ok true := by
  have hne' : C ≠ N := fun h => hne h.symm
  have e1 : ((ConLeche.Expr.const N []) == ConLeche.Expr.const C []) = false := by simp [beq_eq_false_iff_ne, hne]
  have e2 : ((ConLeche.Expr.const C []) == ConLeche.Expr.const N []) = false := by simp [beq_eq_false_iff_ne, hne']
  have ctN : ctorTargetFor env eager (.const C []) (.const N []) = none := by
    simp [ctorTargetFor, ctorTarget, Expr.hasFvar, Expr.getAppFn, hN]
  have ctC : ctorTargetFor env eager (.const N []) (.const C []) = none := by
    simp [ctorTargetFor, ctorTarget, Expr.hasFvar, Expr.getAppFn, hC]
  have pN := notProofFast_const env hN (by simpa [ConstantInfo.toConstantVal] using hlN)
    (s := s) (by simpa [ConstantInfo.toConstantVal] using htN)
  have pC := notProofFast_const env hC (by simpa [ConstantInfo.toConstantVal] using hlC)
    (s := s) (by simpa [ConstantInfo.toConstantVal] using htC)
  have wC := whnfCore_const_e eager env d C []
  have wN := whnfCore_const_e eager env d N []
  rw [isDefEqCore_unfold, isDefEqCore_unfold]
  refine ⟨?_, ?_⟩
  · exact defeqBody_alias_e .verified eager (pureFns .verified eager env) env d e1 ctC ctN
      (quickDefEq_const_const .verified _ d hne) (propIrrel_notProof _ env d pN) wN wC
      (lazyDelta_alias_left_e .verified eager _ env d hN hlN hC hnz wC)
  · exact defeqBody_alias_e .verified eager (pureFns .verified eager env) env d e2 ctN ctC
      (quickDefEq_const_const .verified _ d hne')
      (propIrrel_notProof' _ env d pN) wC wN
      (lazyDelta_alias_right_e .verified eager _ env d hN hlN hC hnz wC)

/-- **An authenticated alias pair is the checker's answer at either eagerness.** -/
theorem AliasPair.run_e {env : Env} {N C : Name} (h : AliasPair env N C) (d : Nat) (eager : Bool) :
    isDefEqCore .verified eager env d (.const N []) (.const C []) = .ok true ∧
    isDefEqCore .verified eager env d (.const C []) (.const N []) = .ok true := by
  obtain ⟨cvN, hint, s, hN, hlN, htN⟩ := h.alias
  obtain ⟨cvC, caps, t, hC, hlC, htC⟩ := h.family
  have := h.sameSort cvN cvC hint caps s t hN htN hC htC
  subst this
  exact isDefEqCore_alias_e env d eager hN hlN htN hC hlC htC h.ne h.notZero


/-! ## The extended comparison -/

/-- A transparent nullary alias and its target, in either orientation. -/
def aliasCmp : Cmp := fun env _ a b =>
  ∃ N C : Name, AliasPair env N C ∧
    ((a = ConLeche.Expr.const N [] ∧ b = ConLeche.Expr.const C []) ∨
     (a = ConLeche.Expr.const C [] ∧ b = ConLeche.Expr.const N []))

theorem aliasCmp_symm {env : Env} {d : Nat} {a b : ConLeche.Expr} (h : aliasCmp env d a b) :
    aliasCmp env d b a := by
  obtain ⟨N, C, hp, hh⟩ := h
  exact ⟨N, C, hp, hh.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩)⟩

theorem aliasCmp_sound : CmpSound .verified aliasCmp := by
  intro env d a b ⟨N, C, hp, h⟩ eager
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact (AliasPair.run_e hp d eager).1
  · exact (AliasPair.run_e hp d eager).2

/-- **The telescope comparison at the fixed bound 256.** -/
def convCmp : Cmp := fun env d a b => convB env 256 d a b = true

theorem convCmp_sound : CmpSound .verified convCmp :=
  fun env d a b h eager => convB_sound_of_le env eager 256 d a b (by omega) h

/-- **The extended positive comparison**: levels, an authenticated wrapper pair or a shared head
reduct (`termCmp`), a transparent alias pair, or an accepted `∀` telescope. -/
def extendedCmp : Cmp := fun env d a b =>
  (termCmp env d a b ∨ aliasCmp env d a b) ∨ convCmp env d a b

theorem extendedCmp_refl (env : ConLeche.Env) (d : Nat) (x : ConLeche.Expr) : extendedCmp env d x x :=
  Or.inl (Or.inl (termCmp_refl env d x))

theorem termCmp_le_extended (env : ConLeche.Env) (d : Nat) (a b : ConLeche.Expr)
    (h : termCmp env d a b) : extendedCmp env d a b := Or.inl (Or.inl h)

/-- **The extended comparison is sound for the verified checker**, at either eagerness. -/
theorem extendedCmp_sound : CmpSound .verified extendedCmp := by
  intro env d a b h eager
  rcases h with (h | h) | h
  · exact termCmp_sound env d a b h eager
  · exact aliasCmp_sound env d a b h eager
  · exact convCmp_sound env d a b h eager

/-- **The finite judgment at the extended comparison is run by the verified checker.** -/
theorem termInfer_extended_run :
    VLean.FamilySoundness.NestedInferredStages.TypingRun
      (VLean.FamilySoundness.NestedTermInference.TermInfer extendedCmp) :=
  VLean.FamilySoundness.NestedTermInference.termInfer_typingRun extendedCmp_sound

/-! ## The finite decision -/

/-- A finite decision of `AliasPair`. -/
def aliasPairB (env : Env) (N C : Name) : Bool :=
  N != C && C != natZeroName &&
    match env.find? N, env.find? C with
    | some (.defnInfo cvN (.const C' []) _), some (.indInfo cvC _) =>
      C' == C && cvN.levelParams.isEmpty && cvC.levelParams.isEmpty &&
        match cvN.type, cvC.type with
        | .sort s, .sort t => s == t
        | _, _ => false
    | _, _ => false

theorem aliasPairB_sound {env : Env} {N C : Name} (h : aliasPairB env N C = true) : AliasPair env N C := by
  unfold aliasPairB at h
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨hne, hnz⟩, hm⟩ := h
  split at hm
  · rename_i cvN C' hint cvC caps hN hC
    simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hm
    obtain ⟨⟨⟨hC', hlN⟩, hlC⟩, hty⟩ := hm
    subst hC'
    split at hty
    · rename_i s t hs ht
      have hst : s = t := by simpa using hty
      subst hst
      refine ⟨hne, hnz, ⟨cvN, hint, s, hN, hlN, hs⟩, ⟨cvC, caps, s, hC, hlC, ht⟩, ?_⟩
      intro cvN' cvC' hint' caps' s' t' h1 h2 h3 h4
      rw [hN] at h1
      rw [hC] at h3
      cases h1
      cases h3
      rw [hs] at h2
      rw [ht] at h4
      cases h2
      cases h4
      rfl
    · simp at hty
  · simp at hm

/-- The pair `(a, b)` is an alias and its target, decided. -/
def aliasSideB (env : Env) (a b : ConLeche.Expr) : Bool :=
  match a, b with
  | .const N [], .const C [] => aliasPairB env N C
  | _, _ => false

theorem aliasSideB_sound {env : Env} {a b : ConLeche.Expr} (h : aliasSideB env a b = true) (d : Nat) :
    aliasCmp env d a b ∨ aliasCmp env d b a := by
  unfold aliasSideB at h
  split at h
  · rename_i N C
    exact Or.inl ⟨N, C, aliasPairB_sound h, Or.inl ⟨rfl, rfl⟩⟩
  · contradiction

/-- **The finite extended comparison**: the old `cmpB`, an alias pair in either orientation, or the
telescope certificate at the fixed bound 256. -/
def cmpExtendedB (env : Env) (d : Nat) (a b : ConLeche.Expr) : Bool :=
  cmpB env a b || aliasSideB env a b || aliasSideB env b a || convB env 256 d a b

theorem cmpExtendedB_sound {env : Env} {d : Nat} {a b : ConLeche.Expr}
    (h : cmpExtendedB env d a b = true) : extendedCmp env d a b := by
  unfold cmpExtendedB at h
  simp only [Bool.or_eq_true] at h
  rcases h with ((h | h) | h) | h
  · exact Or.inl (Or.inl (cmpB_sound h d))
  · rcases aliasSideB_sound h d with h' | h'
    · exact Or.inl (Or.inr h')
    · exact Or.inl (Or.inr (aliasCmp_symm h'))
  · rcases aliasSideB_sound h d with h' | h'
    · exact Or.inl (Or.inr (aliasCmp_symm h'))
    · exact Or.inl (Or.inr h')
  · exact Or.inr h

/-! ## The producer -/

/-- The finite producer: its success is a `TermInfer extendedCmp` derivation. -/
def termTypeExtended (env : Env) : Nat → Nat → ConLeche.Expr → Option ConLeche.Expr
  | 0, _, _ => none
  | fuel + 1, d, e =>
    match e with
    | .sort u => some (.sort (.succ u))
    | .fvar i ty => if i < d then some ty else none
    | .const n us => do
      let ci ← env.find? n
      if us.length = ci.toConstantVal.levelParams.length then
        some (ci.toConstantVal.type.instantiateLevelParams ci.toConstantVal.levelParams us)
      else none
    | .lit (.natVal _) => if natLitStored env then some (.const natName []) else none
    | .lit (.strVal _) => if strLitStored env then some (.const stringName []) else none
    | .app f a => do
      let tf ← termTypeExtended env fuel d f
      let .forallE dom body ← headNorm env fuel tf | none
      let ta ← termTypeExtended env fuel d a
      if cmpExtendedB env d ta dom then some (body.instantiate1 a) else none
    | .forallE dom body => do
      let td ← termTypeExtended env fuel d dom
      let .sort u ← headNorm env fuel td | none
      let tr ← termTypeExtended env fuel (d + 1) (body.instantiate1 (.fvar d dom))
      let .sort v ← headNorm env fuel tr | none
      some (.sort (.imax u v))
    | .lam dom body => do
      let td ← termTypeExtended env fuel d dom
      let .sort _ ← headNorm env fuel td | none
      let ty ← termTypeExtended env fuel (d + 1) (body.instantiate1 (.fvar d dom))
      some (.forallE dom (ty.abstract1 d))
    | .letE ty v b => do
      let tty ← termTypeExtended env fuel d ty
      let .sort _ ← headNorm env fuel tty | none
      let tv ← termTypeExtended env fuel d v
      if cmpExtendedB env d tv ty then termTypeExtended env fuel d (b.instantiate1 v) else none
    | _ => none

theorem termTypeExtended_sound {env : Env} : ∀ (fuel d : Nat) (e ty : ConLeche.Expr),
    termTypeExtended env fuel d e = some ty → TermInfer extendedCmp env d e ty
  | 0, d, e, ty, h => by simp [termTypeExtended] at h
  | fuel + 1, d, e, ty, h => by
    cases e with
    | sort u =>
      have eq := Option.some.inj h
      subst ty
      exact .sort d u
    | fvar i A =>
      simp only [termTypeExtended] at h
      split at h
      · have eq := Option.some.inj h
        subst ty
        exact .fvar d i A ‹_›
      · contradiction
    | const n us =>
      cases hs : env.find? n with
      | none => simp [termTypeExtended, hs] at h
      | some ci =>
        simp only [termTypeExtended, hs, bind, Option.bind] at h
        split at h
        · have eq := Option.some.inj h
          subst ty
          exact .const d n us ci hs ‹_›
        · contradiction
    | lit l =>
      cases l with
      | natVal k =>
        simp only [termTypeExtended] at h
        split at h
        · have eq := Option.some.inj h
          subst ty
          exact .natLit d k ‹_›
        · contradiction
      | strVal str =>
        simp only [termTypeExtended] at h
        split at h
        · have eq := Option.some.inj h
          subst ty
          exact .strLit d str ‹_›
        · contradiction
    | app f a =>
      cases hf : termTypeExtended env fuel d f with
      | none => simp [termTypeExtended, hf] at h
      | some tf =>
        simp only [termTypeExtended, hf, bind, Option.bind] at h
        cases hn : headNorm env fuel tf with
        | none => simp [hn] at h
        | some nf =>
          cases nf <;> simp only [hn] at h <;> try contradiction
          case forallE A B =>
            cases ha : termTypeExtended env fuel d a with
            | none => simp [ha] at h
            | some ta =>
              simp only [ha] at h
              split at h
              · rename_i ok
                have eq := Option.some.inj h
                subst ty
                exact .app d f a tf A B ta (termTypeExtended_sound fuel d f tf hf) (headNorm_sound fuel tf _ hn)
                  (termTypeExtended_sound fuel d a ta ha) (cmpExtendedB_sound ok)
              · contradiction
    | forallE A B =>
      cases hd : termTypeExtended env fuel d A with
      | none => simp [termTypeExtended, hd] at h
      | some td =>
        simp only [termTypeExtended, hd, bind, Option.bind] at h
        cases hn : headNorm env fuel td with
        | none => simp [hn] at h
        | some nf =>
          cases nf <;> simp only [hn] at h <;> try contradiction
          case sort u =>
            cases hr : termTypeExtended env fuel (d + 1) (B.instantiate1 (.fvar d A)) with
            | none => simp [hr] at h
            | some tr =>
              simp only [hr] at h
              cases hn2 : headNorm env fuel tr with
              | none => simp [hn2] at h
              | some nf2 =>
                cases nf2 <;> simp only [hn2] at h <;> try contradiction
                case sort v =>
                  have eq := Option.some.inj h
                  subst ty
                  exact .pi d A B td tr u v (termTypeExtended_sound fuel d A td hd) (headNorm_sound fuel td _ hn)
                    (termTypeExtended_sound fuel (d + 1) _ tr hr) (headNorm_sound fuel tr _ hn2)
    | lam A B =>
      cases hd : termTypeExtended env fuel d A with
      | none => simp [termTypeExtended, hd] at h
      | some td =>
        simp only [termTypeExtended, hd, bind, Option.bind] at h
        cases hn : headNorm env fuel td with
        | none => simp [hn] at h
        | some nf =>
          cases nf <;> simp only [hn] at h <;> try contradiction
          case sort u =>
            cases hr : termTypeExtended env fuel (d + 1) (B.instantiate1 (.fvar d A)) with
            | none => simp [hr] at h
            | some body =>
              simp only [hr] at h
              have eq := Option.some.inj h
              subst ty
              exact .lam d A B td body u (termTypeExtended_sound fuel d A td hd) (headNorm_sound fuel td _ hn)
                (termTypeExtended_sound fuel (d + 1) _ body hr)
    | letE A V B =>
      cases hd : termTypeExtended env fuel d A with
      | none => simp [termTypeExtended, hd] at h
      | some tty =>
        simp only [termTypeExtended, hd, bind, Option.bind] at h
        cases hn : headNorm env fuel tty with
        | none => simp [hn] at h
        | some nf =>
          cases nf <;> simp only [hn] at h <;> try contradiction
          case sort u =>
            cases hv : termTypeExtended env fuel d V with
            | none => simp [hv] at h
            | some tv =>
              simp only [hv] at h
              split at h
              · rename_i ok
                exact .letE d A V B tty tv ty u (termTypeExtended_sound fuel d A tty hd) (headNorm_sound fuel tty _ hn)
                  (termTypeExtended_sound fuel d V tv hv) (cmpExtendedB_sound ok) (termTypeExtended_sound fuel d _ ty h)
              · contradiction
    | bvar _ | proj _ _ _ => simp [termTypeExtended] at h

/-- **A successful producer is the actual checker's inference**, at either eagerness. -/
theorem termTypeExtended_run {env : Env} {fuel d : Nat} {e ty : ConLeche.Expr} (eager : Bool)
    (h : termTypeExtended env fuel d e = some ty) :
    inferTypeCore .verified eager env d e = .ok ty :=
  (termTypeExtended_sound fuel d e ty h).run extendedCmp_sound eager

/-! ## The spine producer -/

/-- An application spine against a telescope, each argument finitely typed up to a comparison. -/
inductive TermSpine (cmp : Cmp) (env : Env) (d : Nat) : ConLeche.Expr → List ConLeche.Expr → Prop where
  | nil (t : ConLeche.Expr) : TermSpine cmp env d t []
  | cons (ty body a ta : ConLeche.Expr) (as : List ConLeche.Expr)
      (arg : TermInfer cmp env d a ta) (agree : cmp env d ta ty)
      (rest : TermSpine cmp env d (body.instantiate1 a) as) :
      TermSpine cmp env d (.forallE ty body) (a :: as)

/-- **`checkSpineAt` accepts a finitely typed spine** at a sound comparison. -/
theorem TermSpine.run {mode : CheckMode} {cmp : Cmp} (sound : CmpSound mode cmp)
    {env : Env} {d : Nat} {t : ConLeche.Expr} {ds : List ConLeche.Expr}
    (h : TermSpine cmp env d t ds) : checkSpineAt (pureOps mode) env d t ds = .ok () := by
  induction h with
  | nil t => rfl
  | cons ty body a ta as arg agree rest ih =>
    have h1 : (pureOps mode).inferType env d a = .ok ta := arg.run sound false
    have h2 : (pureOps mode).isDefEq env d ta ty = .ok true := sound env d ta ty agree false
    simp only [checkSpineAt, h1, h2, bind, Except.bind, ite_true]
    simpa using ih

/-- The spine producer. -/
def termSpineExtended (env : Env) (fuel d : Nat) : ConLeche.Expr → List ConLeche.Expr → Bool
  | _, [] => true
  | .forallE ty body, a :: as =>
    match termTypeExtended env fuel d a with
    | some ta => cmpExtendedB env d ta ty && termSpineExtended env fuel d (body.instantiate1 a) as
    | none => false
  | _, _ :: _ => false

theorem termSpineExtended_sound {env : Env} {fuel d : Nat} :
    ∀ (t : ConLeche.Expr) (ds : List ConLeche.Expr), termSpineExtended env fuel d t ds = true →
      TermSpine extendedCmp env d t ds
  | _, [], _ => .nil _
  | .forallE ty body, a :: as, h => by
    simp only [termSpineExtended] at h
    cases hl : termTypeExtended env fuel d a with
    | none => simp [hl] at h
    | some ta =>
      simp only [hl, Bool.and_eq_true] at h
      exact .cons ty body a ta as (termTypeExtended_sound fuel d a ta hl) (cmpExtendedB_sound h.1)
        (termSpineExtended_sound _ _ h.2)
  | .sort _, _ :: _, h | .bvar _, _ :: _, h | .fvar _ _, _ :: _, h | .const _ _, _ :: _, h
  | .app _ _, _ :: _, h | .lam _ _, _ :: _, h | .letE _ _ _, _ :: _, h | .lit _, _ :: _, h
  | .proj _ _ _, _ :: _, h => by simp [termSpineExtended] at h

/-- **A successful spine producer is the actual checker's `checkSpineAt`.** -/
theorem termSpineExtended_run {env : Env} {fuel d : Nat} {t : ConLeche.Expr} {ds : List ConLeche.Expr}
    (h : termSpineExtended env fuel d t ds = true) :
    checkSpineAt (pureOps .verified) env d t ds = .ok () :=
  (termSpineExtended_sound t ds h).run extendedCmp_sound



/-! ## A smoke test: `Lean.SyntaxNodeKind := Lean.Name` -/

private def smokeName : ConLeche.Name := .str .anonymous "Name"
private def smokeKind : ConLeche.Name := .str .anonymous "SyntaxNodeKind"

private def smokeEnv : Env :=
  ⟨[.indInfo ⟨smokeName, [], .sort (.succ .zero)⟩ {},
    .defnInfo ⟨smokeKind, [], .sort (.succ .zero)⟩ (ConLeche.Expr.const smokeName []) .abbrev], []⟩

example : cmpExtendedB smokeEnv 0 (ConLeche.Expr.const smokeName []) (ConLeche.Expr.const smokeKind []) = true := by
  decide +kernel

example : cmpExtendedB smokeEnv 0 (ConLeche.Expr.const smokeKind []) (ConLeche.Expr.const smokeName []) = true := by
  decide +kernel

end VLean.FamilySoundness.NestedExtendedComparison
