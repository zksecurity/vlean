import Spec.Rules.Families.NestedPublicInference
import Proof.Families.NestedViewCertificate
import Proof.Families.NestedPublicCompareCertificate

/-!
# The finite numeric inference producer of the public rule

`inferAtType basis stage view ps nfuel fuel d e` is the structural algorithm of
`NestedViewCertificate.viewType` over the Spec's `InferAt` calculus:

* a numeral or a string literal is typed through the authenticated literal-slot basis (`NatEntry`,
  `StringEntry`) as the encoded slot constant `const (indexNames.constant slot) []`; a numeral also
  requires the circuit's literal bound (`natBounded`);
* an application's function type, a binder domain's sort, a `∀` range's sort and a `let` annotation's
  sort are head-normalized by `headNormAt stage view ps nfuel`;
* an argument's type is compared with its binder by `compareAtB stage view ps d`.

`inferAtType_sound` gives `InferAt source stage ps view d e ty`, assuming only that the view is a source
view of the stage's source environment (the producers' soundness premise). `spineAtB` and
`spineAtB_sound` are the same for `SpineAt`. No checker operation runs and no accepted run is a premise.
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedPublicInferCertificate
open VLean.Core VLean.Core.Families VLean.Core.Families.Nested.PublicCheck VLean.CoreSoundness
  VLean.FamilySoundness.NestedSourceView VLean.FamilySoundness.NestedViewCertificate
  VLean.FamilySoundness.NestedPublicNormalCertificate VLean.FamilySoundness.NestedPublicCompareCertificate
  VLean.FamilySoundness.NestedDecodeView

/-- The literal bound is decidable. -/
instance natBoundedDecidable (n : Nat) : Decidable (natBounded n) :=
  inferInstanceAs (Decidable (Primitive.literalWordCount n ≤ Arithmetic.base))

/-- **The inference producer over data-only literal slots**: the numeric slots of `Nat` and `String`
(the algorithm reads nothing else of a literal basis). -/
def inferAtTypeG (natSlot strSlot : Option Nat) (stage : Context)
    (view : ConLeche.Env) (ps : List ConLeche.Name) (nfuel : Nat) :
    Nat → Nat → ConLeche.Expr → Option ConLeche.Expr
  | 0, _, _ => none
  | fuel + 1, d, e =>
    match e with
    | .sort u => some (.sort (.succ u))
    | .fvar i ty => if i < d then some ty else none
    | .const c us => do
      let ci ← view.find? c
      if us.length = ci.toConstantVal.levelParams.length then
        some (ci.toConstantVal.type.instantiateLevelParams ci.toConstantVal.levelParams us)
      else none
    | .lit (.natVal v) =>
      match natSlot with
      | some x => if natBounded v then some (.const (indexNames.constant x) []) else none
      | none => none
    | .lit (.strVal _) => strSlot.map fun x => .const (indexNames.constant x) []
    | .app f a => do
      let tf ← inferAtTypeG natSlot strSlot stage view ps nfuel fuel d f
      let .forallE dom body ← headNormAt stage view ps nfuel tf | none
      let ta ← inferAtTypeG natSlot strSlot stage view ps nfuel fuel d a
      if compareAtB stage view ps d ta dom then some (body.instantiate1 a) else none
    | .forallE dom body => do
      let td ← inferAtTypeG natSlot strSlot stage view ps nfuel fuel d dom
      let .sort u ← headNormAt stage view ps nfuel td | none
      let tr ← inferAtTypeG natSlot strSlot stage view ps nfuel fuel (d + 1) (body.instantiate1 (.fvar d dom))
      let .sort v ← headNormAt stage view ps nfuel tr | none
      some (.sort (.imax u v))
    | .lam dom body => do
      let td ← inferAtTypeG natSlot strSlot stage view ps nfuel fuel d dom
      let .sort _ ← headNormAt stage view ps nfuel td | none
      let ty ← inferAtTypeG natSlot strSlot stage view ps nfuel fuel (d + 1) (body.instantiate1 (.fvar d dom))
      some (.forallE dom (ty.abstract1 d))
    | .letE ty v b => do
      let tty ← inferAtTypeG natSlot strSlot stage view ps nfuel fuel d ty
      let .sort _ ← headNormAt stage view ps nfuel tty | none
      let tv ← inferAtTypeG natSlot strSlot stage view ps nfuel fuel d v
      if compareAtB stage view ps d tv ty then
        inferAtTypeG natSlot strSlot stage view ps nfuel fuel d (b.instantiate1 v)
      else none
    | _ => none

/-- **The inference producer** over a literal basis: `inferAtTypeG` at the basis's slots. -/
def inferAtType {source : Environment} (basis : LiteralBasis source) (stage : Context)
    (view : ConLeche.Env) (ps : List ConLeche.Name) (nfuel : Nat) :
    Nat → Nat → ConLeche.Expr → Option ConLeche.Expr :=
  inferAtTypeG (basis.nat.map fun x : NatEntry source => x.slot)
    (basis.str.map fun x : StringEntry source => x.slot) stage view ps nfuel

theorem inferAtTypeG_sound {source : Environment} (natSlot strSlot : Option Nat)
    (hNatE : ∀ s, natSlot = some s → ∃ x : NatEntry source, x.slot = s)
    (hStrE : ∀ s, strSlot = some s → ∃ x : StringEntry source, x.slot = s) {stage : Context}
    {view : ConLeche.Env} (hv : HeadSupport stage view) {ps : List ConLeche.Name}
    (nfuel : Nat) :
    ∀ (fuel d : Nat) (e ty : ConLeche.Expr), inferAtTypeG natSlot strSlot stage view ps nfuel fuel d e = some ty →
      InferAt source stage ps view d e ty
  | 0, d, e, ty, h => by simp [inferAtTypeG] at h
  | fuel + 1, d, e, ty, h => by
    cases e with
    | sort u =>
      obtain rfl := Option.some.inj h
      exact .sort d u
    | fvar i A =>
      simp only [inferAtTypeG] at h
      split at h
      · obtain rfl := Option.some.inj h
        exact .fvar d i A ‹_›
      · contradiction
    | const c us =>
      cases hs : view.find? c with
      | none => simp [inferAtTypeG, hs] at h
      | some ci =>
        simp only [inferAtTypeG, hs, bind, Option.bind] at h
        split at h
        · obtain rfl := Option.some.inj h
          exact .const d c us ci hs ‹_›
        · contradiction
    | lit l =>
      cases l with
      | natVal k =>
        simp only [inferAtTypeG] at h
        cases hb : natSlot with
        | none => simp [hb] at h
        | some sl =>
          simp only [hb] at h
          split at h
          · rename_i hbd
            obtain rfl := Option.some.inj h
            obtain ⟨x, rfl⟩ := hNatE sl hb
            exact .nat d k x.slot x.provider x.type x.address x.stored x.support hbd
          · contradiction
      | strVal str =>
        simp only [inferAtTypeG] at h
        cases hb : strSlot with
        | none => simp [hb] at h
        | some sl =>
          simp only [hb, Option.map_some] at h
          obtain rfl := Option.some.inj h
          obtain ⟨x, rfl⟩ := hStrE sl hb
          exact .string d str x.slot x.provider x.type x.address x.stored x.support
    | app f a =>
      cases hf : inferAtTypeG natSlot strSlot stage view ps nfuel fuel d f with
      | none => simp [inferAtTypeG, hf] at h
      | some tf =>
        simp only [inferAtTypeG, hf, bind, Option.bind] at h
        cases hn : headNormAt stage view ps nfuel tf with
        | none => simp [hn] at h
        | some nf =>
          cases nf <;> simp only [hn] at h <;> try contradiction
          case forallE A B =>
            cases ha : inferAtTypeG natSlot strSlot stage view ps nfuel fuel d a with
            | none => simp [ha] at h
            | some ta =>
              simp only [ha] at h
              split at h
              · rename_i ok
                obtain rfl := Option.some.inj h
                exact .app d f a tf A B ta (inferAtTypeG_sound natSlot strSlot hNatE hStrE hv nfuel fuel d f tf hf)
                  (headNormAt_sound hv hn) (inferAtTypeG_sound natSlot strSlot hNatE hStrE hv nfuel fuel d a ta ha)
                  (compareAtB_sound hv ok)
              · contradiction
    | forallE A B =>
      cases hd : inferAtTypeG natSlot strSlot stage view ps nfuel fuel d A with
      | none => simp [inferAtTypeG, hd] at h
      | some td =>
        simp only [inferAtTypeG, hd, bind, Option.bind] at h
        cases hn : headNormAt stage view ps nfuel td with
        | none => simp [hn] at h
        | some nf =>
          cases nf <;> simp only [hn] at h <;> try contradiction
          case sort u =>
            cases hr : inferAtTypeG natSlot strSlot stage view ps nfuel fuel (d + 1) (B.instantiate1 (.fvar d A)) with
            | none => simp [hr] at h
            | some tr =>
              simp only [hr] at h
              cases hn2 : headNormAt stage view ps nfuel tr with
              | none => simp [hn2] at h
              | some nf2 =>
                cases nf2 <;> simp only [hn2] at h <;> try contradiction
                case sort v =>
                  obtain rfl := Option.some.inj h
                  exact .pi d A B td tr u v (inferAtTypeG_sound natSlot strSlot hNatE hStrE hv nfuel fuel d A td hd)
                    (headNormAt_sound hv hn) (inferAtTypeG_sound natSlot strSlot hNatE hStrE hv nfuel fuel (d + 1) _ tr hr)
                    (headNormAt_sound hv hn2)
    | lam A B =>
      cases hd : inferAtTypeG natSlot strSlot stage view ps nfuel fuel d A with
      | none => simp [inferAtTypeG, hd] at h
      | some td =>
        simp only [inferAtTypeG, hd, bind, Option.bind] at h
        cases hn : headNormAt stage view ps nfuel td with
        | none => simp [hn] at h
        | some nf =>
          cases nf <;> simp only [hn] at h <;> try contradiction
          case sort u =>
            cases hr : inferAtTypeG natSlot strSlot stage view ps nfuel fuel (d + 1) (B.instantiate1 (.fvar d A)) with
            | none => simp [hr] at h
            | some body =>
              simp only [hr] at h
              obtain rfl := Option.some.inj h
              exact .lam d A B td body u (inferAtTypeG_sound natSlot strSlot hNatE hStrE hv nfuel fuel d A td hd)
                (headNormAt_sound hv hn) (inferAtTypeG_sound natSlot strSlot hNatE hStrE hv nfuel fuel (d + 1) _ body hr)
    | letE A V B =>
      cases hd : inferAtTypeG natSlot strSlot stage view ps nfuel fuel d A with
      | none => simp [inferAtTypeG, hd] at h
      | some tty =>
        simp only [inferAtTypeG, hd, bind, Option.bind] at h
        cases hn : headNormAt stage view ps nfuel tty with
        | none => simp [hn] at h
        | some nf =>
          cases nf <;> simp only [hn] at h <;> try contradiction
          case sort u =>
            cases hvv : inferAtTypeG natSlot strSlot stage view ps nfuel fuel d V with
            | none => simp [hvv] at h
            | some tv =>
              simp only [hvv] at h
              split at h
              · rename_i ok
                exact .letE d A V B tty tv ty u (inferAtTypeG_sound natSlot strSlot hNatE hStrE hv nfuel fuel d A tty hd)
                  (headNormAt_sound hv hn) (inferAtTypeG_sound natSlot strSlot hNatE hStrE hv nfuel fuel d V tv hvv)
                  (compareAtB_sound hv ok) (inferAtTypeG_sound natSlot strSlot hNatE hStrE hv nfuel fuel d _ ty h)
              · contradiction
    | bvar _ | proj _ _ _ => simp [inferAtTypeG] at h

theorem inferAtType_sound {source : Environment} (basis : LiteralBasis source) {stage : Context}
    {view : ConLeche.Env} (hv : HeadSupport stage view) {ps : List ConLeche.Name}
    (nfuel : Nat) :
    ∀ (fuel d : Nat) (e ty : ConLeche.Expr), inferAtType basis stage view ps nfuel fuel d e = some ty →
      InferAt source stage ps view d e ty := by
  intro fuel d e ty hh
  have hN : ∀ s, basis.nat.map (fun x : NatEntry source => x.slot) = some s →
      ∃ x : NatEntry source, x.slot = s := by
    intro s h
    cases hb : basis.nat with
    | none => simp [hb] at h
    | some x => simp only [hb, Option.map_some, Option.some.injEq] at h; exact ⟨x, h⟩
  have hS : ∀ s, basis.str.map (fun x : StringEntry source => x.slot) = some s →
      ∃ x : StringEntry source, x.slot = s := by
    intro s h
    cases hb : basis.str with
    | none => simp [hb] at h
    | some x => simp only [hb, Option.map_some, Option.some.injEq] at h; exact ⟨x, h⟩
  exact inferAtTypeG_sound (basis.nat.map fun x : NatEntry source => x.slot)
    (basis.str.map fun x : StringEntry source => x.slot) hN hS hv nfuel fuel d e ty hh

/-! ## Spines -/

/-- **An argument spine against a telescope, decided**: each argument's inferred type compared with its
binder, along the instantiated telescope. -/
def spineAtB {source : Environment} (basis : LiteralBasis source) (stage : Context)
    (view : ConLeche.Env) (ps : List ConLeche.Name) (nfuel fuel d : Nat) :
    ConLeche.Expr → List ConLeche.Expr → Bool
  | _, [] => true
  | .forallE ty body, a :: as =>
    match inferAtType basis stage view ps nfuel fuel d a with
    | some ta => compareAtB stage view ps d ta ty && spineAtB basis stage view ps nfuel fuel d (body.instantiate1 a) as
    | none => false
  | _, _ :: _ => false

theorem spineAtB_sound {source : Environment} (basis : LiteralBasis source) {stage : Context}
    {view : ConLeche.Env} (hv : HeadSupport stage view) {ps : List ConLeche.Name}
    (nfuel fuel d : Nat) :
    ∀ (t : ConLeche.Expr) (ds : List ConLeche.Expr), spineAtB basis stage view ps nfuel fuel d t ds = true →
      SpineAt source stage ps view d t ds
  | _, [], _ => .nil _
  | .forallE ty body, a :: as, h => by
    simp only [spineAtB] at h
    cases hl : inferAtType basis stage view ps nfuel fuel d a with
    | none => simp [hl] at h
    | some ta =>
      simp only [hl, Bool.and_eq_true] at h
      exact .cons ty body a ta as (inferAtType_sound basis hv nfuel fuel d a ta hl)
        (compareAtB_sound hv h.1) (spineAtB_sound basis hv nfuel fuel d _ _ h.2)
  | .sort _, _ :: _, h | .bvar _, _ :: _, h | .fvar _ _, _ :: _, h | .const _ _, _ :: _, h
  | .app _ _, _ :: _, h | .lam _ _, _ :: _, h | .letE _ _ _, _ :: _, h | .lit _, _ :: _, h
  | .proj _ _ _, _ :: _, h => by simp [spineAtB] at h

end VLean.FamilySoundness.NestedPublicInferCertificate
