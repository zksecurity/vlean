import Proof.Families.NestedExtendedComparison
import Proof.Families.NestedWrapperCompare
import Proof.Families.NestedTermCertificate

/-!
# A nullary definition alias of a closed rigid type

`NestedAliasCompare` equates a nullary definition `N := C` with an inductive family constant `C`.
The parser's `Lean.SyntaxNodeKinds := List Lean.SyntaxNodeKind` is a nullary definition whose value
is not a bare constant but a closed application of a family: a *rigid* type in the sense of
`NestedWrapperCompare.TRigid` (closed, `whnfCore`-stable, not unfoldable, no constructor target, no
literal reduction). `ValueAliasDef env N T` authenticates the stored definition (no universe
parameters, a literal sort for its type, value exactly `T`); `isDefEqCore_valueAlias` shows the
checker's `isDefEqCore .verified eager env d` answers `true` on `const N []` against `T`, in both
orientations and at either eagerness, by the same single lazy-delta unfolding as the wrapper walk.
Nothing here runs the checker to accept; the guards are positive lookups.
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedValueAliasComparison
open ConLeche VLean.FamilySoundness.NestedTermInference VLean.FamilySoundness.NestedRelaxedInference
  VLean.FamilySoundness.NestedExtendedComparison VLean.FamilySoundness.NestedTermCertificate
  VLean.FamilySoundness.NestedTermComparison VLean.FamilySoundness.NestedInferredStages
  VLean.FamilySoundness.NestedAliasCompare VLean.FamilySoundness.NestedWrapperCompare
  VLean.FamilySoundness.NestedRigidCompare VLean.FamilySoundness.NestedHeadReduction

theorem level_subst_nil (l : ConLeche.Level) : Level.subst [] [] l = l := by
  induction l <;> simp_all [Level.subst, Level.subst.go]

theorem level_subst_nil_fun : Level.subst [] [] = id := funext level_subst_nil

theorem instantiateLevelParams_nil' (e : ConLeche.Expr) : e.instantiateLevelParams [] [] = e := by
  induction e <;> simp_all [Expr.instantiateLevelParams, level_subst_nil, level_subst_nil_fun]

/-- **An authenticated nullary value alias**: `N` is stored as a definition with no universe
parameters, typed by a literal sort, whose value is exactly the closed type `T`. -/
structure ValueAliasDef (env : Env) (N : Name) (T : ConLeche.Expr) : Prop where
  stored : ∃ (cv : ConstantVal) (hint : ReducibilityHint) (s : ConLeche.Level),
    env.find? N = some (.defnInfo cv T hint) ∧ cv.levelParams = [] ∧ cv.type = .sort s
  notZero : N ≠ natZeroName

section Walk
variable {env : Env} {N : Name} {T : ConLeche.Expr} (vd : ValueAliasDef env N T) {d : Nat}
  (eager : Bool) (hT : TRigid env d T)

include vd in
theorem ValueAliasDef.unfoldable : unfoldableHead env (ConLeche.Expr.const N []) = true := by
  obtain ⟨cv, hint, s, hc, hl, ht⟩ := vd.stored
  simp [unfoldableHead, Expr.getAppFn, hc, hl]

include vd in
theorem ValueAliasDef.unfold : unfoldDefinition env (ConLeche.Expr.const N []) = some T := by
  obtain ⟨cv, hint, s, hc, hl, ht⟩ := vd.stored
  simp [unfoldDefinition, Expr.getAppFn, hc, hl, Expr.getAppArgs, Expr.mkAppN,
    instantiateLevelParams_nil']

include vd in
theorem ValueAliasDef.notProof :
    notProofFast env.find? env.findTable? (ConLeche.Expr.const N []) = true := by
  obtain ⟨cv, hint, s, hc, hl, ht⟩ := vd.stored
  exact notProofFast_const env hc (by simpa [ConstantInfo.toConstantVal] using hl) (s := s)
    (by simpa [ConstantInfo.toConstantVal] using ht)

include vd hT in
theorem ValueAliasDef.ne : ((ConLeche.Expr.const N []) == T) = false := by
  have : (ConLeche.Expr.const N []) ≠ T := by
    intro h
    have := hT.unfold
    rw [← h] at this
    have h2 := vd.unfoldable
    rw [this] at h2
    exact absurd h2 (by simp)
  simpa using this

theorem defeqOffset_value (r : CoreFns) (hT : TRigid env d T) (hN : N ≠ natZeroName) :
    defeqOffset r d (ConLeche.Expr.const N []) T = .ok none ∧
    defeqOffset r d T (ConLeche.Expr.const N []) = .ok none := by
  constructor <;>
  simp [defeqOffset, hT.zero, hT.lit, hT.pred, Expr.isNatZero, Expr.isLit, Expr.natPred?, hN, pure,
    Except.pure]

include vd hT in
theorem lazyDelta_value_left :
    lazyDeltaReduction .verified eager (pureFns .verified eager env) env d defeqLoopFuel
      (ConLeche.Expr.const N []) T = .ok (.verdict true) := by
  obtain ⟨n, hn⟩ := defeqLoopFuel_succ
  obtain ⟨o1, -⟩ := defeqOffset_value (env := env) (d := d) (pureFns .verified eager env) hT vd.notZero
  have hw : (pureFns .verified eager env).whnfCore true d T = .ok T := hT.whnfCore eager true
  have hq : quickDefEq .verified (pureFns .verified eager env) d T T = .ok (some true) := by
    simp [quickDefEq, pure, Except.pure]
  rw [hn]
  simp [lazyDeltaReduction, lazyDeltaStep, o1, hT.nat, reduceNat_const, hT.unfold, vd.unfoldable,
    tryUnfoldProjApp, hT.proj, vd.unfold, hw, deltaQuick, hq, bind, Except.bind, pure, Except.pure]

include vd hT in
theorem lazyDelta_value_right :
    lazyDeltaReduction .verified eager (pureFns .verified eager env) env d defeqLoopFuel
      T (ConLeche.Expr.const N []) = .ok (.verdict true) := by
  obtain ⟨n, hn⟩ := defeqLoopFuel_succ
  obtain ⟨-, o2⟩ := defeqOffset_value (env := env) (d := d) (pureFns .verified eager env) hT vd.notZero
  have hw : (pureFns .verified eager env).whnfCore true d T = .ok T := hT.whnfCore eager true
  have hq : quickDefEq .verified (pureFns .verified eager env) d T T = .ok (some true) := by
    simp [quickDefEq, pure, Except.pure]
  rw [hn]
  simp [lazyDeltaReduction, lazyDeltaStep, o2, hT.nat, reduceNat_const, hT.unfold, vd.unfoldable,
    tryUnfoldProjApp, hT.proj, vd.unfold, hw, deltaQuick, hq, bind, Except.bind, pure, Except.pure]

theorem quickDefEq_value (mode : CheckMode) (r : CoreFns) (d : Nat) (N : Name) (T : ConLeche.Expr)
    (hne : ((ConLeche.Expr.const N []) == T) = false) :
    quickDefEq mode r d (ConLeche.Expr.const N []) T = .ok none ∧
    quickDefEq mode r d T (ConLeche.Expr.const N []) = .ok none := by
  have hne' : (T == ConLeche.Expr.const N []) = false := by
    cases h : (T == ConLeche.Expr.const N [])
    · rfl
    · have : T = ConLeche.Expr.const N [] := by simpa using h
      subst this; simp at hne
  constructor
  · unfold quickDefEq
    rw [if_neg (by simp [hne])]
    cases T <;> simp [pure, Except.pure]
  · unfold quickDefEq
    rw [if_neg (by simp [hne'])]
    cases T <;> simp [pure, Except.pure]

include vd in
theorem ctorTargetFor_valueName (o : ConLeche.Expr) :
    ctorTargetFor env eager o (ConLeche.Expr.const N []) = none := by
  obtain ⟨cv, hint, s, hc, hl, ht⟩ := vd.stored
  unfold ctorTargetFor
  split <;> simp [ctorTarget, Expr.getAppFn, hc]

include vd hT in
/-- **A nullary value alias compares equal to its closed rigid value**, in both orientations, at
either eagerness. -/
theorem isDefEqCore_valueAlias :
    isDefEqCore .verified eager env d (ConLeche.Expr.const N []) T = .ok true ∧
    isDefEqCore .verified eager env d T (ConLeche.Expr.const N []) = .ok true := by
  have hne := ValueAliasDef.ne vd hT
  have hne' : (T == ConLeche.Expr.const N []) = false := by
    cases h : (T == ConLeche.Expr.const N [])
    · rfl
    · have : T = ConLeche.Expr.const N [] := by simpa using h
      subst this; simp at hne
  have wN := VLean.FamilySoundness.NestedExtendedComparison.whnfCore_const_e eager env d N []
  have wT : (pureFns .verified eager env).whnfCore true d T = .ok T := hT.whnfCore eager true
  have np := vd.notProof
  obtain ⟨q1, q2⟩ := quickDefEq_value .verified (pureFns .verified eager env) d N T hne
  have c1 : ctorTargetFor env eager (ConLeche.Expr.const N []) T = none := by
    unfold ctorTargetFor; split <;> simp [hT.ctor]
  have c2 : ctorTargetFor env eager T (ConLeche.Expr.const N []) = none :=
    ctorTargetFor_valueName vd eager T
  rw [isDefEqCore_unfold, isDefEqCore_unfold]
  refine ⟨?_, ?_⟩
  · exact defeqBody_chain .verified eager (pureFns .verified eager env) env d hne c1 c2 q1
      (by simp [propIrrel, np, pure, Except.pure]) wN wT (lazyDelta_value_left vd eager hT)
  · exact defeqBody_chain .verified eager (pureFns .verified eager env) env d hne' c2 c1 q2
      (by simp [propIrrel, np, pure, Except.pure]) wT wN (lazyDelta_value_right vd eager hT)

end Walk


/-! ## The comparison and its finite decision -/

/-- A nullary value alias and its closed rigid value, in either orientation. -/
def valueAliasCmp : Cmp := fun env d a b =>
  ∃ (N : Name) (T : ConLeche.Expr), ValueAliasDef env N T ∧ TRigid env d T ∧
    ((a = ConLeche.Expr.const N [] ∧ b = T) ∨ (a = T ∧ b = ConLeche.Expr.const N []))

theorem valueAliasCmp_sound : CmpSound .verified valueAliasCmp := by
  intro env d a b ⟨N, T, vd, hT, h⟩ eager
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact (isDefEqCore_valueAlias vd eager hT).1
  · exact (isDefEqCore_valueAlias vd eager hT).2

theorem valueAliasCmp_symm {env : Env} {d : Nat} {a b : ConLeche.Expr} (h : valueAliasCmp env d a b) :
    valueAliasCmp env d b a := by
  obtain ⟨N, T, vd, hT, hh⟩ := h
  exact ⟨N, T, vd, hT, hh.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩)⟩

/-- **The extended comparison with value aliases.** -/
def extendedVCmp : Cmp := fun env d a b => extendedCmp env d a b ∨ valueAliasCmp env d a b

theorem extendedVCmp_refl (env : ConLeche.Env) (d : Nat) (x : ConLeche.Expr) : extendedVCmp env d x x :=
  Or.inl (extendedCmp_refl env d x)

theorem extended_le_extendedV (env : ConLeche.Env) (d : Nat) (a b : ConLeche.Expr)
    (h : extendedCmp env d a b) : extendedVCmp env d a b := Or.inl h

theorem extendedVCmp_sound : CmpSound .verified extendedVCmp := by
  intro env d a b h eager
  rcases h with h | h
  · exact extendedCmp_sound env d a b h eager
  · exact valueAliasCmp_sound env d a b h eager

theorem termInfer_extendedV_run :
    TypingRun (TermInfer extendedVCmp) := termInfer_typingRun extendedVCmp_sound

/-- A finite decision of `ValueAliasDef` for the alias `N` and its value `T`. -/
def valueAliasDefB (env : Env) (N : Name) (T : ConLeche.Expr) : Bool :=
  N != natZeroName &&
    match env.find? N with
    | some (.defnInfo cv v _) =>
      v == T && cv.levelParams.isEmpty &&
        match cv.type with
        | .sort _ => true
        | _ => false
    | _ => false

theorem valueAliasDefB_sound {env : Env} {N : Name} {T : ConLeche.Expr}
    (h : valueAliasDefB env N T = true) : ValueAliasDef env N T := by
  unfold valueAliasDefB at h
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨hnz, hm⟩ := h
  split at hm
  · rename_i cv v hint hN
    simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hm
    obtain ⟨⟨hv, hl⟩, hty⟩ := hm
    subst hv
    split at hty
    · rename_i s hs
      exact ⟨⟨cv, hint, s, hN, hl, hs⟩, hnz⟩
    · simp at hty
  · simp at hm

/-- A pair `(a, b)` is a nullary value alias and its closed rigid value, decided. -/
def valueAliasSideB (env : Env) (a b : ConLeche.Expr) : Bool :=
  match a with
  | .const N [] => valueAliasDefB env N b && rigidB env b
  | _ => false

theorem valueAliasSideB_sound {env : Env} {a b : ConLeche.Expr} (h : valueAliasSideB env a b = true)
    (d : Nat) : valueAliasCmp env d a b := by
  unfold valueAliasSideB at h
  split at h
  · rename_i N
    simp only [Bool.and_eq_true] at h
    exact ⟨N, b, valueAliasDefB_sound h.1, rigidB_sound h.2 d, Or.inl ⟨rfl, rfl⟩⟩
  · contradiction

/-- **The finite extended comparison with value aliases.** -/
def cmpExtendedVB (env : Env) (d : Nat) (a b : ConLeche.Expr) : Bool :=
  cmpExtendedB env d a b || valueAliasSideB env a b || valueAliasSideB env b a

theorem cmpExtendedVB_sound {env : Env} {d : Nat} {a b : ConLeche.Expr}
    (h : cmpExtendedVB env d a b = true) : extendedVCmp env d a b := by
  unfold cmpExtendedVB at h
  simp only [Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · exact Or.inl (cmpExtendedB_sound h)
  · exact Or.inr (valueAliasSideB_sound h d)
  · exact Or.inr (valueAliasCmp_symm (valueAliasSideB_sound h d))

/-! ## The producer -/

/-- The finite producer: its success is a `TermInfer extendedVCmp` derivation. -/
def termTypeExtendedV (env : Env) : Nat → Nat → ConLeche.Expr → Option ConLeche.Expr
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
      let tf ← termTypeExtendedV env fuel d f
      let .forallE dom body ← headNorm env fuel tf | none
      let ta ← termTypeExtendedV env fuel d a
      if cmpExtendedVB env d ta dom then some (body.instantiate1 a) else none
    | .forallE dom body => do
      let td ← termTypeExtendedV env fuel d dom
      let .sort u ← headNorm env fuel td | none
      let tr ← termTypeExtendedV env fuel (d + 1) (body.instantiate1 (.fvar d dom))
      let .sort v ← headNorm env fuel tr | none
      some (.sort (.imax u v))
    | .lam dom body => do
      let td ← termTypeExtendedV env fuel d dom
      let .sort _ ← headNorm env fuel td | none
      let ty ← termTypeExtendedV env fuel (d + 1) (body.instantiate1 (.fvar d dom))
      some (.forallE dom (ty.abstract1 d))
    | .letE ty v b => do
      let tty ← termTypeExtendedV env fuel d ty
      let .sort _ ← headNorm env fuel tty | none
      let tv ← termTypeExtendedV env fuel d v
      if cmpExtendedVB env d tv ty then termTypeExtendedV env fuel d (b.instantiate1 v) else none
    | _ => none

theorem termTypeExtendedV_sound {env : Env} : ∀ (fuel d : Nat) (e ty : ConLeche.Expr),
    termTypeExtendedV env fuel d e = some ty → TermInfer extendedVCmp env d e ty
  | 0, d, e, ty, h => by simp [termTypeExtendedV] at h
  | fuel + 1, d, e, ty, h => by
    cases e with
    | sort u =>
      have eq := Option.some.inj h
      subst ty
      exact .sort d u
    | fvar i A =>
      simp only [termTypeExtendedV] at h
      split at h
      · have eq := Option.some.inj h
        subst ty
        exact .fvar d i A ‹_›
      · contradiction
    | const n us =>
      cases hs : env.find? n with
      | none => simp [termTypeExtendedV, hs] at h
      | some ci =>
        simp only [termTypeExtendedV, hs, bind, Option.bind] at h
        split at h
        · have eq := Option.some.inj h
          subst ty
          exact .const d n us ci hs ‹_›
        · contradiction
    | lit l =>
      cases l with
      | natVal k =>
        simp only [termTypeExtendedV] at h
        split at h
        · have eq := Option.some.inj h
          subst ty
          exact .natLit d k ‹_›
        · contradiction
      | strVal str =>
        simp only [termTypeExtendedV] at h
        split at h
        · have eq := Option.some.inj h
          subst ty
          exact .strLit d str ‹_›
        · contradiction
    | app f a =>
      cases hf : termTypeExtendedV env fuel d f with
      | none => simp [termTypeExtendedV, hf] at h
      | some tf =>
        simp only [termTypeExtendedV, hf, bind, Option.bind] at h
        cases hn : headNorm env fuel tf with
        | none => simp [hn] at h
        | some nf =>
          cases nf <;> simp only [hn] at h <;> try contradiction
          case forallE A B =>
            cases ha : termTypeExtendedV env fuel d a with
            | none => simp [ha] at h
            | some ta =>
              simp only [ha] at h
              split at h
              · rename_i ok
                have eq := Option.some.inj h
                subst ty
                exact .app d f a tf A B ta (termTypeExtendedV_sound fuel d f tf hf) (headNorm_sound fuel tf _ hn)
                  (termTypeExtendedV_sound fuel d a ta ha) (cmpExtendedVB_sound ok)
              · contradiction
    | forallE A B =>
      cases hd : termTypeExtendedV env fuel d A with
      | none => simp [termTypeExtendedV, hd] at h
      | some td =>
        simp only [termTypeExtendedV, hd, bind, Option.bind] at h
        cases hn : headNorm env fuel td with
        | none => simp [hn] at h
        | some nf =>
          cases nf <;> simp only [hn] at h <;> try contradiction
          case sort u =>
            cases hr : termTypeExtendedV env fuel (d + 1) (B.instantiate1 (.fvar d A)) with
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
                  exact .pi d A B td tr u v (termTypeExtendedV_sound fuel d A td hd) (headNorm_sound fuel td _ hn)
                    (termTypeExtendedV_sound fuel (d + 1) _ tr hr) (headNorm_sound fuel tr _ hn2)
    | lam A B =>
      cases hd : termTypeExtendedV env fuel d A with
      | none => simp [termTypeExtendedV, hd] at h
      | some td =>
        simp only [termTypeExtendedV, hd, bind, Option.bind] at h
        cases hn : headNorm env fuel td with
        | none => simp [hn] at h
        | some nf =>
          cases nf <;> simp only [hn] at h <;> try contradiction
          case sort u =>
            cases hr : termTypeExtendedV env fuel (d + 1) (B.instantiate1 (.fvar d A)) with
            | none => simp [hr] at h
            | some body =>
              simp only [hr] at h
              have eq := Option.some.inj h
              subst ty
              exact .lam d A B td body u (termTypeExtendedV_sound fuel d A td hd) (headNorm_sound fuel td _ hn)
                (termTypeExtendedV_sound fuel (d + 1) _ body hr)
    | letE A V B =>
      cases hd : termTypeExtendedV env fuel d A with
      | none => simp [termTypeExtendedV, hd] at h
      | some tty =>
        simp only [termTypeExtendedV, hd, bind, Option.bind] at h
        cases hn : headNorm env fuel tty with
        | none => simp [hn] at h
        | some nf =>
          cases nf <;> simp only [hn] at h <;> try contradiction
          case sort u =>
            cases hv : termTypeExtendedV env fuel d V with
            | none => simp [hv] at h
            | some tv =>
              simp only [hv] at h
              split at h
              · rename_i ok
                exact .letE d A V B tty tv ty u (termTypeExtendedV_sound fuel d A tty hd) (headNorm_sound fuel tty _ hn)
                  (termTypeExtendedV_sound fuel d V tv hv) (cmpExtendedVB_sound ok) (termTypeExtendedV_sound fuel d _ ty h)
              · contradiction
    | bvar _ | proj _ _ _ => simp [termTypeExtendedV] at h

/-- **A successful producer is the actual checker's inference**, at either eagerness. -/
theorem termTypeExtendedV_run {env : Env} {fuel d : Nat} {e ty : ConLeche.Expr} (eager : Bool)
    (h : termTypeExtendedV env fuel d e = some ty) :
    inferTypeCore .verified eager env d e = .ok ty :=
  (termTypeExtendedV_sound fuel d e ty h).run extendedVCmp_sound eager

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
def termSpineExtendedV (env : Env) (fuel d : Nat) : ConLeche.Expr → List ConLeche.Expr → Bool
  | _, [] => true
  | .forallE ty body, a :: as =>
    match termTypeExtendedV env fuel d a with
    | some ta => cmpExtendedVB env d ta ty && termSpineExtendedV env fuel d (body.instantiate1 a) as
    | none => false
  | _, _ :: _ => false

theorem termSpineExtendedV_sound {env : Env} {fuel d : Nat} :
    ∀ (t : ConLeche.Expr) (ds : List ConLeche.Expr), termSpineExtendedV env fuel d t ds = true →
      TermSpine extendedVCmp env d t ds
  | _, [], _ => .nil _
  | .forallE ty body, a :: as, h => by
    simp only [termSpineExtendedV] at h
    cases hl : termTypeExtendedV env fuel d a with
    | none => simp [hl] at h
    | some ta =>
      simp only [hl, Bool.and_eq_true] at h
      exact .cons ty body a ta as (termTypeExtendedV_sound fuel d a ta hl) (cmpExtendedVB_sound h.1)
        (termSpineExtendedV_sound _ _ h.2)
  | .sort _, _ :: _, h | .bvar _, _ :: _, h | .fvar _ _, _ :: _, h | .const _ _, _ :: _, h
  | .app _ _, _ :: _, h | .lam _ _, _ :: _, h | .letE _ _ _, _ :: _, h | .lit _, _ :: _, h
  | .proj _ _ _, _ :: _, h => by simp [termSpineExtendedV] at h

/-- **A successful spine producer is the actual checker's `checkSpineAt`.** -/
theorem termSpineExtendedV_run {env : Env} {fuel d : Nat} {t : ConLeche.Expr} {ds : List ConLeche.Expr}
    (h : termSpineExtendedV env fuel d t ds = true) :
    checkSpineAt (pureOps .verified) env d t ds = .ok () :=
  (termSpineExtendedV_sound t ds h).run extendedVCmp_sound





/-! ## A smoke test: `SyntaxNodeKinds := List SyntaxNodeKind` -/

private def smokeName : ConLeche.Name := .str .anonymous "Name"
private def smokeKind : ConLeche.Name := .str .anonymous "SyntaxNodeKind"
private def smokeList : ConLeche.Name := .str .anonymous "List"
private def smokeKinds : ConLeche.Name := .str .anonymous "SyntaxNodeKinds"

private def smokeValue : ConLeche.Expr :=
  .app (.const smokeList [.zero]) (.const smokeKind [])

private def smokeEnv : Env :=
  ⟨[.indInfo ⟨smokeName, [], .sort (.succ .zero)⟩ {},
    .defnInfo ⟨smokeKind, [], .sort (.succ .zero)⟩ (.const smokeName []) .abbrev,
    .indInfo ⟨smokeList, [.str .anonymous "u"], .forallE (.sort (.succ (.param (.str .anonymous "u"))))
      (.sort (.succ (.param (.str .anonymous "u"))))⟩ {},
    .defnInfo ⟨smokeKinds, [], .sort (.succ .zero)⟩ smokeValue .abbrev], []⟩

example : cmpExtendedVB smokeEnv 0 (.const smokeKinds []) smokeValue = true := by decide +kernel

example : cmpExtendedVB smokeEnv 0 smokeValue (.const smokeKinds []) = true := by decide +kernel

end VLean.FamilySoundness.NestedValueAliasComparison
