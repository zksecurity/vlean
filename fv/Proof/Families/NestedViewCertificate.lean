import Proof.Families.NestedViewInference
import Proof.Families.NestedTermCertificate

/-!
# The finite producer of the numeric-view inference judgment

`viewType basis n ps idx compare normalize env fuel d e` is the structural algorithm of
`termTypeExtendedV`, over the view's expressions, with three differences:

* a natural or string literal is typed through the *authenticated public literal-slot data* in
  `basis` (the source's `Nat`/`String` slot, its provider and raw type, with the positive address,
  stored-type and support facts) as the view's constant for that slot, never by a native name flag;
* the comparison is a Boolean `compare` and the normalizer an `Option` function `normalize`, both
  parameters;
* an application's function type, a binder domain's sort, a `∀` range's sort and a `let` annotation's
  sort are read through `normalize`.

`viewType_sound` shows a successful run is a `ViewInfer source n ps idx cmp NF env d e ty` derivation
for any `cmp` and `NF` that the chosen `compare` and `normalize` are sound for (`hcmp`, `hnorm`):
theorem-side soundness in the style of `TypingRun`, not fields of any certificate. The result is a
derivation of the view calculus only; its target meaning is `viewInfer_translate`, not an inference of
the source's actual `Core` terms at numeric literals.
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedViewCertificate
open VLean.FamilySoundness.NestedRelaxedInference VLean.FamilySoundness.NestedViewInference
  VLean.FamilySoundness.NestedNativeLeaves VLean.FamilySoundness.NestedTypedWalk
open VLean.CoreSoundness (Names declarationNames term)
open VLean.Core (NatSlots StringSlots)
open ConLeche

/-- **A `Nat` literal slot of the source**: its authenticated address, its published type and the
`Nat` constructors' support. -/
structure NatEntry (source : VLean.Core.Environment) where
  slot : Nat
  provider : Nat
  type : VLean.Expr
  address : source.natAddress slot = true
  stored : source.constType slot 0 type provider
  support : NatSlots source

/-- **A `String` literal slot of the source.** -/
structure StringEntry (source : VLean.Core.Environment) where
  slot : Nat
  provider : Nat
  type : VLean.Expr
  address : source.stringAddress slot = some .stringType
  stored : source.constType slot 0 type provider
  support : StringSlots source

/-- **The literal basis**, each entry optional and required only where a literal of that kind occurs. -/
structure LiteralBasis (source : VLean.Core.Environment) where
  nat : Option (NatEntry source)
  str : Option (StringEntry source)

/-- **The finite producer.** -/
def viewType {source : VLean.Core.Environment} (basis : LiteralBasis source) (n : Names)
    (compare : Env → Nat → ConLeche.Expr → ConLeche.Expr → Bool)
    (normalize : Env → Nat → ConLeche.Expr → Option ConLeche.Expr) (env : Env) :
    Nat → Nat → ConLeche.Expr → Option ConLeche.Expr
  | 0, _, _ => none
  | fuel + 1, d, e =>
    match e with
    | .sort u => some (.sort (.succ u))
    | .fvar i ty => if i < d then some ty else none
    | .const c us => do
      let ci ← env.find? c
      if us.length = ci.toConstantVal.levelParams.length then
        some (ci.toConstantVal.type.instantiateLevelParams ci.toConstantVal.levelParams us)
      else none
    | .lit (.natVal _) => basis.nat.map fun x => .const (n.constant x.slot) []
    | .lit (.strVal _) => basis.str.map fun x => .const (n.constant x.slot) []
    | .app f a => do
      let tf ← viewType basis n compare normalize env fuel d f
      let .forallE dom body ← normalize env d tf | none
      let ta ← viewType basis n compare normalize env fuel d a
      if compare env d ta dom then some (body.instantiate1 a) else none
    | .forallE dom body => do
      let td ← viewType basis n compare normalize env fuel d dom
      let .sort u ← normalize env d td | none
      let tr ← viewType basis n compare normalize env fuel (d + 1) (body.instantiate1 (.fvar d dom))
      let .sort v ← normalize env (d + 1) tr | none
      some (.sort (.imax u v))
    | .lam dom body => do
      let td ← viewType basis n compare normalize env fuel d dom
      let .sort _ ← normalize env d td | none
      let ty ← viewType basis n compare normalize env fuel (d + 1) (body.instantiate1 (.fvar d dom))
      some (.forallE dom (ty.abstract1 d))
    | .letE ty v b => do
      let tty ← viewType basis n compare normalize env fuel d ty
      let .sort _ ← normalize env d tty | none
      let tv ← viewType basis n compare normalize env fuel d v
      if compare env d tv ty then viewType basis n compare normalize env fuel d (b.instantiate1 v) else none
    | _ => none


/-- **A successful run is a view derivation**, for any comparison and normalization the Boolean
`compare` and the function `normalize` are sound for. -/
theorem viewType_sound {source : VLean.Core.Environment} (basis : LiteralBasis source) (n : Names)
    (ps : List ConLeche.Name) (idx : Nat → Nat) {cmp : Cmp} {NF : Normalization}
    {compare : Env → Nat → ConLeche.Expr → ConLeche.Expr → Bool}
    {normalize : Env → Nat → ConLeche.Expr → Option ConLeche.Expr}
    (hcmp : ∀ env d a b, compare env d a b = true → cmp env d a b)
    (hnorm : ∀ env d e nf, normalize env d e = some nf → NF env d e nf) {env : Env} :
    ∀ (fuel d : Nat) (e ty : ConLeche.Expr), viewType basis n compare normalize env fuel d e = some ty →
      ViewInfer source n ps idx cmp NF env d e ty
  | 0, d, e, ty, h => by simp [viewType] at h
  | fuel + 1, d, e, ty, h => by
    cases e with
    | sort u =>
      have eq := Option.some.inj h
      subst ty
      exact .sort d u
    | fvar i A =>
      simp only [viewType] at h
      split at h
      · have eq := Option.some.inj h
        subst ty
        exact .fvar d i A ‹_›
      · contradiction
    | const c us =>
      cases hs : env.find? c with
      | none => simp [viewType, hs] at h
      | some ci =>
        simp only [viewType, hs, bind, Option.bind] at h
        split at h
        · have eq := Option.some.inj h
          subst ty
          exact .const d c us ci hs ‹_›
        · contradiction
    | lit l =>
      cases l with
      | natVal k =>
        simp only [viewType] at h
        cases hb : basis.nat with
        | none => simp [hb] at h
        | some x =>
          simp only [hb, Option.map_some] at h
          have eq := Option.some.inj h
          subst ty
          exact ViewInfer.literalAt d (.natLit k) (.const x.slot []) (.nat k x.slot x.provider x.type
            x.address x.stored x.support)
      | strVal str =>
        simp only [viewType] at h
        cases hb : basis.str with
        | none => simp [hb] at h
        | some x =>
          simp only [hb, Option.map_some] at h
          have eq := Option.some.inj h
          subst ty
          exact ViewInfer.literalAt d (.strLit str) (.const x.slot []) (.string str x.slot x.provider
            x.type x.address x.stored x.support)
    | app f a =>
      cases hf : viewType basis n compare normalize env fuel d f with
      | none => simp [viewType, hf] at h
      | some tf =>
        simp only [viewType, hf, bind, Option.bind] at h
        cases hn : normalize env d tf with
        | none => simp [hn] at h
        | some nf =>
          cases nf <;> simp only [hn] at h <;> try contradiction
          case forallE A B =>
            cases ha : viewType basis n compare normalize env fuel d a with
            | none => simp [ha] at h
            | some ta =>
              simp only [ha] at h
              split at h
              · rename_i ok
                have eq := Option.some.inj h
                subst ty
                exact .app d f a tf A B ta (viewType_sound basis n ps idx hcmp hnorm fuel d f tf hf)
                  (hnorm _ _ _ _ hn) (viewType_sound basis n ps idx hcmp hnorm fuel d a ta ha)
                  (hcmp _ _ _ _ ok)
              · contradiction
    | forallE A B =>
      cases hd : viewType basis n compare normalize env fuel d A with
      | none => simp [viewType, hd] at h
      | some td =>
        simp only [viewType, hd, bind, Option.bind] at h
        cases hn : normalize env d td with
        | none => simp [hn] at h
        | some nf =>
          cases nf <;> simp only [hn] at h <;> try contradiction
          case sort u =>
            cases hr : viewType basis n compare normalize env fuel (d + 1) (B.instantiate1 (.fvar d A)) with
            | none => simp [hr] at h
            | some tr =>
              simp only [hr] at h
              cases hn2 : normalize env (d + 1) tr with
              | none => simp [hn2] at h
              | some nf2 =>
                cases nf2 <;> simp only [hn2] at h <;> try contradiction
                case sort v =>
                  have eq := Option.some.inj h
                  subst ty
                  exact .pi d A B td tr u v (viewType_sound basis n ps idx hcmp hnorm fuel d A td hd)
                    (hnorm _ _ _ _ hn) (viewType_sound basis n ps idx hcmp hnorm fuel (d + 1) _ tr hr)
                    (hnorm _ _ _ _ hn2)
    | lam A B =>
      cases hd : viewType basis n compare normalize env fuel d A with
      | none => simp [viewType, hd] at h
      | some td =>
        simp only [viewType, hd, bind, Option.bind] at h
        cases hn : normalize env d td with
        | none => simp [hn] at h
        | some nf =>
          cases nf <;> simp only [hn] at h <;> try contradiction
          case sort u =>
            cases hr : viewType basis n compare normalize env fuel (d + 1) (B.instantiate1 (.fvar d A)) with
            | none => simp [hr] at h
            | some body =>
              simp only [hr] at h
              have eq := Option.some.inj h
              subst ty
              exact .lam d A B td body u (viewType_sound basis n ps idx hcmp hnorm fuel d A td hd)
                (hnorm _ _ _ _ hn) (viewType_sound basis n ps idx hcmp hnorm fuel (d + 1) _ body hr)
    | letE A V B =>
      cases hd : viewType basis n compare normalize env fuel d A with
      | none => simp [viewType, hd] at h
      | some tty =>
        simp only [viewType, hd, bind, Option.bind] at h
        cases hn : normalize env d tty with
        | none => simp [hn] at h
        | some nf =>
          cases nf <;> simp only [hn] at h <;> try contradiction
          case sort u =>
            cases hv : viewType basis n compare normalize env fuel d V with
            | none => simp [hv] at h
            | some tv =>
              simp only [hv] at h
              split at h
              · rename_i ok
                exact .letE d A V B tty tv ty u (viewType_sound basis n ps idx hcmp hnorm fuel d A tty hd)
                  (hnorm _ _ _ _ hn) (viewType_sound basis n ps idx hcmp hnorm fuel d V tv hv)
                  (hcmp _ _ _ _ ok) (viewType_sound basis n ps idx hcmp hnorm fuel d _ ty h)
              · contradiction
    | bvar _ | proj _ _ _ => simp [viewType] at h

/-- **A successful run translates to a target derivation**, through `viewInfer_translate`: the numeric
view's literal typing is a fact about the view calculus, not a source `Core` inference. -/
theorem viewType_translate {V : Type _} [ConLeche.SetTheory V]
    {source : VLean.Core.Environment} (basis : LiteralBasis source) {n0 n : Names}
    {ps : List ConLeche.Name} {idx : Nat → Nat} {r : ConLeche.Name → ConLeche.Name}
    {cmp cmp' : Cmp} {NF : Normalization}
    {compare : Env → Nat → ConLeche.Expr → ConLeche.Expr → Bool}
    {normalize : Env → Nat → ConLeche.Expr → Option ConLeche.Expr}
    (hcmp : ∀ env d a b, compare env d a b = true → cmp env d a b)
    (hnorm : ∀ env d e nf, normalize env d e = some nf → NF env d e nf)
    {env0 oldEnv env' : Env}
    (model : ConLeche.Model.EnvModel V oldEnv)
    (agree : VLean.CoreSoundness.EnvironmentAgreement source n oldEnv)
    (keep : ∀ name ci, oldEnv.find? name = some ci → env'.find? name = some ci)
    (hr : ∀ i, r (n0.constant i) = n.constant i)
    (hl : VLean.FamilySoundness.NestedLiteralRename.InstRenamedLookups r env0 env')
    (hc : VLean.FamilySoundness.NestedRelaxedRename.CmpRenamed r cmp env0 cmp' env')
    (hn : NFRenamed r NF env0 env') {fuel d : Nat} {e ty : ConLeche.Expr}
    (h : viewType basis n0 compare normalize env0 fuel d e = some ty) :
    VLean.FamilySoundness.NestedTermInference.TermInfer cmp' env' d
      (VLean.TermAdmission.PublicRename.renameExpr r id e)
      (VLean.TermAdmission.PublicRename.renameExpr r id ty) :=
  viewInfer_translate (ps := ps) (idx := idx) model agree keep hr hl hc hn
    (viewType_sound basis n0 ps idx hcmp hnorm fuel d e ty h)

end VLean.FamilySoundness.NestedViewCertificate
