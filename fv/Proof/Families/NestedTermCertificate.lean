import Proof.Families.NestedTermComparison
import Proof.Families.NestedRigidCertificate

/-!
# A finite producer of `TermInfer` certificates

`termType env fuel d e` is a computation using positive checks only: constant and free-variable
lookups, `skelCheck` and authenticated wrapper comparisons, beta and zeta head steps ending in a finite
weak-head normal-form check, and the `Nat` and `String` support lookups. It never calls `whnf`,
`isDefEq` or `inferType`. Its success is a `TermInfer termCmp` derivation (`termType_sound`), and by
`termInfer_termCmp_run` the actual pure checker's inference then succeeds with the same type
(`termType_run`). `termSpine` is the same for an application spine against a telescope.
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedTermCertificate
open VLean.FamilySoundness.NestedRelaxedInference VLean.FamilySoundness.NestedTermInference
  VLean.FamilySoundness.NestedTermComparison VLean.FamilySoundness.NestedWrapperCompare
  VLean.FamilySoundness.NestedHeadReduction VLean.FamilySoundness.NestedRigidCertificate
  VLean.FamilySoundness.NestedRigidHeads VLean.FamilySoundness.NestedLevelCompare
  VLean.FamilySoundness.NestedLevelInference VLean.Families.NestedLiteralWalk
  VLean.Families.NestedLiteralWhnf
open ConLeche

/-! ## Inert terms -/

theorem inert_cases {env : Env} : ∀ {e : ConLeche.Expr}, Inert env e →
    FvarSpine e ∨ ∃ (C : ConLeche.Name) (us : List ConLeche.Level) (cv : ConstantVal) (caps : IndCaps),
      InertSpine env C us e ∧ env.find? C = some (.indInfo cv caps) ∧ NatFree C
  | _, .fvar i t => .inl (.fvar i t)
  | _, .const C us hC hn => .inr ⟨C, us, _, _, .const C us _ hC trivial (fun h => hn (by
      rcases h with e | e | e | e | e | e | e | e | e | e | e | e | e | e | e <;> simp [e])), hC, hn⟩
  | _, .app a h => by
    rcases inert_cases h with hf | ⟨C, us, cv, caps, hs, hC, hn⟩
    · exact .inl (.app hf a)
    · exact .inr ⟨C, us, cv, caps, .app hs a, hC, hn⟩

theorem natFree_ne_zero {C : ConLeche.Name} (h : NatFree C) : C ≠ natZeroName := fun e => h (Or.inl e)

theorem inert_walkWhnf {env : Env} {e : ConLeche.Expr} (h : Inert env e) : WalkWhnf env e := by
  rcases inert_cases h with hf | ⟨C, us, cv, caps, hs, hC, hn⟩
  · exact .inr hf
  · exact .inl (.spine hs)

/-! ## The finite checks -/

/-- A weak-head normal form, decided. -/
def walkWhnfB (env : Env) : ConLeche.Expr → Bool
  | .sort _ | .forallE _ _ | .lam _ _ | .lit _ | .fvar _ _ => true
  | e@(.app _ _) => inertB env e
  | e@(.const _ _) => inertB env e
  | _ => false

theorem walkWhnfB_sound {env : Env} {e : ConLeche.Expr} (h : walkWhnfB env e = true) : WalkWhnf env e := by
  cases e with
  | sort u => exact .inl (.sort u)
  | forallE a b => exact .inl (.forallE a b)
  | lam a b => exact .inl (.lam a b)
  | lit l => exact .inl (.lit l)
  | fvar i t => exact .inl (.fvar i t)
  | app f a => exact inert_walkWhnf (inertB_sound (by simpa [walkWhnfB] using h))
  | const c us => exact inert_walkWhnf (inertB_sound (by simpa [walkWhnfB] using h))
  | bvar _ | letE _ _ _ | proj _ _ _ => simp [walkWhnfB] at h

/-- A rigid type for the wrapper comparison, decided (closed `∀`, or a closed inert spine). -/
def rigidB (env : Env) (T : ConLeche.Expr) : Bool :=
  T.looseBVarsBounded 0 &&
    match T with
    | .forallE _ _ => true
    | .fvar _ _ | .app _ _ | .const _ _ => inertB env T
    | _ => false

theorem rigidB_sound {env : Env} {T : ConLeche.Expr} (h : rigidB env T = true) (d : Nat) :
    TRigid env d T := by
  unfold rigidB at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hc, hs⟩ := h
  cases T with
  | forallE a b => exact TRigid.pi env d a b hc
  | fvar i t =>
    exact TRigid.fvarSpine env d (.fvar i t) hc
  | app f a =>
    have hi := inertB_sound (by simpa using hs : inertB env (.app f a) = true)
    rcases inert_cases hi with hf | ⟨C, us, cv, caps, hs', hC, hn⟩
    · exact TRigid.fvarSpine env d hf hc
    · exact TRigid.ind env d hs' hC (natFree_ne_zero hn) hc
  | const c us =>
    have hi := inertB_sound (by simpa using hs : inertB env (.const c us) = true)
    rcases inert_cases hi with hf | ⟨C, us', cv, caps, hs', hC, hn⟩
    · cases hf
    · exact TRigid.ind env d hs' hC (natFree_ne_zero hn) hc
  | bvar _ | sort _ | lam _ _ | letE _ _ _ | lit _ | proj _ _ _ => simp at hs

/-- An authenticated wrapper: a definition `fun (α : Sort u) (_ : S) => α` at one universe, typed by a
two-binder `∀` telescope ending in a sort. -/
def wrapperB (env : Env) (c : ConLeche.Name) : Bool :=
  match env.find? c with
  | some (.defnInfo cv (.lam (.sort (.param u)) (.lam S (.bvar 1))) _) =>
    cv.levelParams == [u] &&
      match cv.type with
      | .forallE _ (.forallE _ (.sort _)) => true
      | _ => false
  | _ => false

theorem wrapperB_sound {env : Env} {c : ConLeche.Name} (h : wrapperB env c = true) :
    ∃ (u : ConLeche.Name) (S : ConLeche.Expr), WrapperDef env c u S := by
  unfold wrapperB at h
  split at h
  · rename_i cv u S hint hc
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨hl, hty⟩ := h
    split at hty
    · rename_i A1 A2 v hv
      exact ⟨u, S, ⟨cv, hint, A1, A2, v, hc, hl, hv⟩⟩
    · contradiction
  · contradiction

/-- One orientation: `T` against a wrapper `c.{ℓ} T x` of it. -/
def wrapSideB (env : Env) (T W : ConLeche.Expr) : Bool :=
  match W with
  | .app (.app (.const c [_]) T') _ => T' == T && wrapperB env c && rigidB env T
  | _ => false

/-! ## Head normalization by beta and zeta steps -/

/-- Fuel for the head normalizations inside a comparison. -/
def headFuel : Nat := 256

/-- Beta and zeta steps at the head, ending in a finite weak-head normal-form check. -/
def headNorm (env : Env) : Nat → ConLeche.Expr → Option ConLeche.Expr
  | 0, _ => none
  | fuel + 1, e =>
    match e with
    | .letE _ v b => headNorm env fuel (b.instantiate1 v)
    | .app f a =>
      match headNorm env fuel f with
      | none => none
      | some (.lam _ body) => headNorm env fuel (body.instantiate1 a)
      | some f' => if walkWhnfB env (.app f' a) then some (.app f' a) else none
    | _ => if walkWhnfB env e then some e else none

theorem headNorm_sound {env : Env} : ∀ (fuel : Nat) (e nf : ConLeche.Expr),
    headNorm env fuel e = some nf → HeadNormal env e nf
  | 0, e, nf, h => by simp [headNorm] at h
  | fuel + 1, e, nf, h => by
    cases e with
    | letE ty v b =>
      simp only [headNorm] at h
      have ih := headNorm_sound fuel _ nf h
      exact ⟨.trans (.zeta ty v b) ih.1, ih.2⟩
    | app f a =>
      simp only [headNorm] at h
      cases hf : headNorm env fuel f with
      | none => simp [hf] at h
      | some f' =>
        have ihf := headNorm_sound fuel f f' hf
        rw [hf] at h
        cases f' with
        | lam ty body =>
          simp only at h
          have ih := headNorm_sound fuel _ nf h
          exact ⟨.trans (.app ihf.1 a) (.trans (.beta ty body a) ih.1), ih.2⟩
        | _ =>
          simp only at h
          split at h
          · rename_i ok
            obtain rfl := Option.some.inj h
            exact ⟨.app ihf.1 a, walkWhnfB_sound ok⟩
          · contradiction
    | sort _ | forallE _ _ | lam _ _ | lit _ | fvar _ _ | const _ _ | bvar _ | proj _ _ _ =>
      simp only [headNorm] at h
      split at h
      · rename_i ok
        obtain rfl := Option.some.inj h
        exact ⟨.refl _, walkWhnfB_sound ok⟩
      · contradiction

/-- Both sides head-normalize (beta, zeta) to the same rigid type, one read as a non-proof. -/
def headB (env : Env) (a b : ConLeche.Expr) : Bool :=
  match headNorm env headFuel a, headNorm env headFuel b with
  | some na, some nb =>
    na == nb && rigidB env na &&
      (notProofFast env.find? env.findTable? a || notProofFast env.find? env.findTable? b)
  | _, _ => false

theorem headB_sound {env : Env} {a b : ConLeche.Expr} (h : headB env a b = true) (d : Nat) :
    headCmp env d a b := by
  unfold headB at h
  cases ha : headNorm env headFuel a with
  | none => simp [ha] at h
  | some na =>
    cases hb : headNorm env headFuel b with
    | none => simp [ha, hb] at h
    | some nb =>
      simp only [ha, hb, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨hn, hr⟩, hp⟩ := h
      subst hn
      exact ⟨na, rigidB_sound hr d, (headNorm_sound _ _ _ ha).1, (headNorm_sound _ _ _ hb).1, hp⟩

/-- The positive comparison of two types, decided. -/
def cmpB (env : Env) (a b : ConLeche.Expr) : Bool :=
  skelCheck a b || wrapSideB env a b || wrapSideB env b a || headB env a b

theorem cmpB_sound {env : Env} {a b : ConLeche.Expr} (h : cmpB env a b = true) (d : Nat) :
    termCmp env d a b := by
  unfold cmpB at h
  simp only [Bool.or_eq_true] at h
  rcases h with ((h | h) | h) | h
  · exact Or.inl (Or.inl h)
  · left; right
    unfold wrapSideB at h
    split at h
    · rename_i c ℓ T' x
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨h1, hw⟩, hr⟩ := h
      obtain ⟨u, S, wd⟩ := wrapperB_sound hw
      subst h1
      exact ⟨c, u, S, ℓ, T', x, wd, rigidB_sound hr d, .inl ⟨rfl, rfl⟩⟩
    · contradiction
  · left; right
    unfold wrapSideB at h
    split at h
    · rename_i c ℓ T' x
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨h1, hw⟩, hr⟩ := h
      obtain ⟨u, S, wd⟩ := wrapperB_sound hw
      subst h1
      exact ⟨c, u, S, ℓ, T', x, wd, rigidB_sound hr d, .inr ⟨rfl, rfl⟩⟩
    · contradiction
  · exact Or.inr (headB_sound h d)

/-! ## The inference producer -/

/-- The finite producer: its success is a `TermInfer termCmp` derivation. -/
def termType (env : Env) : Nat → Nat → ConLeche.Expr → Option ConLeche.Expr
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
      let tf ← termType env fuel d f
      let .forallE dom body ← headNorm env fuel tf | none
      let ta ← termType env fuel d a
      if cmpB env ta dom then some (body.instantiate1 a) else none
    | .forallE dom body => do
      let td ← termType env fuel d dom
      let .sort u ← headNorm env fuel td | none
      let tr ← termType env fuel (d + 1) (body.instantiate1 (.fvar d dom))
      let .sort v ← headNorm env fuel tr | none
      some (.sort (.imax u v))
    | .lam dom body => do
      let td ← termType env fuel d dom
      let .sort _ ← headNorm env fuel td | none
      let ty ← termType env fuel (d + 1) (body.instantiate1 (.fvar d dom))
      some (.forallE dom (ty.abstract1 d))
    | .letE ty v b => do
      let tty ← termType env fuel d ty
      let .sort _ ← headNorm env fuel tty | none
      let tv ← termType env fuel d v
      if cmpB env tv ty then termType env fuel d (b.instantiate1 v) else none
    | _ => none

theorem termType_sound {env : Env} : ∀ (fuel d : Nat) (e ty : ConLeche.Expr),
    termType env fuel d e = some ty → TermInfer termCmp env d e ty
  | 0, d, e, ty, h => by simp [termType] at h
  | fuel + 1, d, e, ty, h => by
    cases e with
    | sort u =>
      have eq := Option.some.inj h
      subst ty
      exact .sort d u
    | fvar i A =>
      simp only [termType] at h
      split at h
      · have eq := Option.some.inj h
        subst ty
        exact .fvar d i A ‹_›
      · contradiction
    | const n us =>
      cases hs : env.find? n with
      | none => simp [termType, hs] at h
      | some ci =>
        simp only [termType, hs, bind, Option.bind] at h
        split at h
        · have eq := Option.some.inj h
          subst ty
          exact .const d n us ci hs ‹_›
        · contradiction
    | lit l =>
      cases l with
      | natVal k =>
        simp only [termType] at h
        split at h
        · have eq := Option.some.inj h
          subst ty
          exact .natLit d k ‹_›
        · contradiction
      | strVal str =>
        simp only [termType] at h
        split at h
        · have eq := Option.some.inj h
          subst ty
          exact .strLit d str ‹_›
        · contradiction
    | app f a =>
      cases hf : termType env fuel d f with
      | none => simp [termType, hf] at h
      | some tf =>
        simp only [termType, hf, bind, Option.bind] at h
        cases hn : headNorm env fuel tf with
        | none => simp [hn] at h
        | some nf =>
          cases nf <;> simp only [hn] at h <;> try contradiction
          case forallE A B =>
            cases ha : termType env fuel d a with
            | none => simp [ha] at h
            | some ta =>
              simp only [ha] at h
              split at h
              · rename_i ok
                have eq := Option.some.inj h
                subst ty
                exact .app d f a tf A B ta (termType_sound fuel d f tf hf) (headNorm_sound fuel tf _ hn)
                  (termType_sound fuel d a ta ha) (cmpB_sound ok d)
              · contradiction
    | forallE A B =>
      cases hd : termType env fuel d A with
      | none => simp [termType, hd] at h
      | some td =>
        simp only [termType, hd, bind, Option.bind] at h
        cases hn : headNorm env fuel td with
        | none => simp [hn] at h
        | some nf =>
          cases nf <;> simp only [hn] at h <;> try contradiction
          case sort u =>
            cases hr : termType env fuel (d + 1) (B.instantiate1 (.fvar d A)) with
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
                  exact .pi d A B td tr u v (termType_sound fuel d A td hd) (headNorm_sound fuel td _ hn)
                    (termType_sound fuel (d + 1) _ tr hr) (headNorm_sound fuel tr _ hn2)
    | lam A B =>
      cases hd : termType env fuel d A with
      | none => simp [termType, hd] at h
      | some td =>
        simp only [termType, hd, bind, Option.bind] at h
        cases hn : headNorm env fuel td with
        | none => simp [hn] at h
        | some nf =>
          cases nf <;> simp only [hn] at h <;> try contradiction
          case sort u =>
            cases hr : termType env fuel (d + 1) (B.instantiate1 (.fvar d A)) with
            | none => simp [hr] at h
            | some body =>
              simp only [hr] at h
              have eq := Option.some.inj h
              subst ty
              exact .lam d A B td body u (termType_sound fuel d A td hd) (headNorm_sound fuel td _ hn)
                (termType_sound fuel (d + 1) _ body hr)
    | letE A V B =>
      cases hd : termType env fuel d A with
      | none => simp [termType, hd] at h
      | some tty =>
        simp only [termType, hd, bind, Option.bind] at h
        cases hn : headNorm env fuel tty with
        | none => simp [hn] at h
        | some nf =>
          cases nf <;> simp only [hn] at h <;> try contradiction
          case sort u =>
            cases hv : termType env fuel d V with
            | none => simp [hv] at h
            | some tv =>
              simp only [hv] at h
              split at h
              · rename_i ok
                exact .letE d A V B tty tv ty u (termType_sound fuel d A tty hd) (headNorm_sound fuel tty _ hn)
                  (termType_sound fuel d V tv hv) (cmpB_sound ok d) (termType_sound fuel d _ ty h)
              · contradiction
    | bvar _ | proj _ _ _ => simp [termType] at h

/-- **A successful producer is the actual checker's inference**, at either eagerness. -/
theorem termType_run {env : Env} {fuel d : Nat} {e ty : ConLeche.Expr} (eager : Bool)
    (h : termType env fuel d e = some ty) :
    inferTypeCore .verified eager env d e = .ok ty :=
  (termType_sound fuel d e ty h).run termCmp_sound eager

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
def termSpine (env : Env) (fuel d : Nat) : ConLeche.Expr → List ConLeche.Expr → Bool
  | _, [] => true
  | .forallE ty body, a :: as =>
    match termType env fuel d a with
    | some ta => cmpB env ta ty && termSpine env fuel d (body.instantiate1 a) as
    | none => false
  | _, _ :: _ => false

theorem termSpine_sound {env : Env} {fuel d : Nat} :
    ∀ (t : ConLeche.Expr) (ds : List ConLeche.Expr), termSpine env fuel d t ds = true →
      TermSpine termCmp env d t ds
  | _, [], _ => .nil _
  | .forallE ty body, a :: as, h => by
    simp only [termSpine] at h
    cases hl : termType env fuel d a with
    | none => simp [hl] at h
    | some ta =>
      simp only [hl, Bool.and_eq_true] at h
      exact .cons ty body a ta as (termType_sound fuel d a ta hl) (cmpB_sound h.1 d)
        (termSpine_sound _ _ h.2)
  | .sort _, _ :: _, h | .bvar _, _ :: _, h | .fvar _ _, _ :: _, h | .const _ _, _ :: _, h
  | .app _ _, _ :: _, h | .lam _ _, _ :: _, h | .letE _ _ _, _ :: _, h | .lit _, _ :: _, h
  | .proj _ _ _, _ :: _, h => by simp [termSpine] at h

/-- **A successful spine producer is the actual checker's `checkSpineAt`.** -/
theorem termSpine_run {env : Env} {fuel d : Nat} {t : ConLeche.Expr} {ds : List ConLeche.Expr}
    (h : termSpine env fuel d t ds = true) :
    checkSpineAt (pureOps .verified) env d t ds = .ok () :=
  (termSpine_sound t ds h).run termCmp_sound

/-! ## A smoke test: a beta redex with a level-compared argument -/

example : termType Env.empty 8 0
    (.app (.lam (.sort (.succ .zero)) (.bvar 0)) (.sort .zero)) = some (.sort (.succ .zero)) := by
  decide

example : termType Env.empty 8 0
    (.letE (.sort (.succ .zero)) (.sort .zero) (.bvar 0)) = some (.sort (.succ .zero)) := by
  decide

/-! ## A smoke test: a type against its beta-redex -/

/-- A stored family `J : Type` and `P : Type → Type`. -/
private def smokeEnv : Env :=
  ⟨[.indInfo ⟨.str .anonymous "J", [], .sort (.succ .zero)⟩ {},
    .indInfo ⟨.str .anonymous "P", [], .forallE (.sort (.succ .zero)) (.sort (.succ .zero))⟩ {}], []⟩

private def smokeJ : ConLeche.Expr := .const (.str .anonymous "J") []

private def smokeP : ConLeche.Expr := .const (.str .anonymous "P") []

example : cmpB smokeEnv (.app (.lam (.const (.str .anonymous "String") []) smokeJ) (.fvar 0 smokeJ)) smokeJ
    = true := by
  decide +kernel

example : cmpB smokeEnv (.app (.lam (.sort (.succ .zero)) (.app smokeP (.bvar 0))) (.fvar 3 smokeJ))
    (.app smokeP (.fvar 3 smokeJ)) = true := by
  decide +kernel

example : cmpB smokeEnv smokeJ (.letE (.sort (.succ .zero)) smokeJ (.app (.lam (.sort (.succ .zero)) smokeJ) (.bvar 0)))
    = true := by
  decide +kernel

end VLean.FamilySoundness.NestedTermCertificate
