import Proof.CoreSoundness.LiteralSupport
import Proof.Families.NestedTermInference

/-!
Literal leaves are checked on public slot facts, independently of the
positional view used for other inference leaves. Their translation uses
the existing agreement for the authenticated Nat/String addresses and
the old model's literal support, preserved by the checking stage.
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedNativeLeaves
open VLean.Core VLean.CoreSoundness VLean.FamilySoundness.NestedTermInference
  VLean.FamilySoundness.NestedRelaxedInference

inductive LiteralAt (source : Environment) : Expr → Expr → Prop where
  | nat (value slot provider : Nat) (type : Expr)
      (address : source.natAddress slot = true)
      (stored : source.constType slot 0 type provider)
      (support : NatSlots source) : LiteralAt source (.natLit value) (.const slot [])
  | string (value : String) (slot provider : Nat) (type : Expr)
      (address : source.stringAddress slot = some .stringType)
      (stored : source.constType slot 0 type provider)
      (support : StringSlots source) : LiteralAt source (.strLit value) (.const slot [])

theorem natStored_keep {env env' : ConLeche.Env}
    (keep : ∀ name ci, env.find? name = some ci → env'.find? name = some ci)
    (h : ConLeche.natLitStored env = true) : ConLeche.natLitStored env' = true := by
  simp only [ConLeche.natLitStored, Bool.and_eq_true] at h ⊢
  have hit {name : ConLeche.Name} (stored : (env.find? name).isSome = true) :
      (env'.find? name).isSome = true := by
    obtain ⟨ci, found⟩ := Option.isSome_iff_exists.mp stored
    rw [keep _ _ found]; rfl
  exact ⟨⟨hit h.1.1, hit h.1.2⟩, hit h.2⟩

theorem stringStored_keep {env env' : ConLeche.Env}
    (keep : ∀ name ci, env.find? name = some ci → env'.find? name = some ci)
    (h : ConLeche.strLitStored env = true) : ConLeche.strLitStored env' = true := by
  simp only [ConLeche.strLitStored, Bool.and_eq_true] at h ⊢
  have hit {name : ConLeche.Name} (stored : (env.find? name).isSome = true) :
      (env'.find? name).isSome = true := by
    obtain ⟨ci, found⟩ := Option.isSome_iff_exists.mp stored
    rw [keep _ _ found]; rfl
  rcases h with ⟨⟨⟨⟨⟨⟨⟨nat, string⟩, ofList⟩, list⟩, nil⟩, cons⟩, char⟩, ofNat⟩
  exact ⟨⟨⟨⟨⟨⟨⟨natStored_keep keep nat, hit string⟩, hit ofList⟩, hit list⟩, hit nil⟩,
    hit cons⟩, hit char⟩, hit ofNat⟩

theorem LiteralAt.translate {V : Type _} [ConLeche.SetTheory V]
    {source : Environment} {n : Names} {env env' : ConLeche.Env}
    (model : ConLeche.Model.EnvModel V env) (agree : EnvironmentAgreement source n env)
    (keep : ∀ name ci, env.find? name = some ci → env'.find? name = some ci)
    {e ty : Expr} (h : LiteralAt source e ty) (cmp : Cmp) (d : Nat)
    (ps : List ConLeche.Name) (idx : Nat → Nat) :
    TermInfer cmp env' d (term (declarationNames n ps) idx e)
      (term (declarationNames n ps) idx ty) := by
  cases h with
  | nat value slot provider type address stored support =>
    have pin := agree.natLookup slot provider type address stored
    simpa [term, declarationNames, pin] using
      TermInfer.natLit (cmp := cmp) (env := env') d value
        (natStored_keep keep (LiteralSupport.natStored model agree support))
  | string value slot provider type address stored support =>
    have pin := agree.stringLookup slot provider type address stored
    simpa [term, declarationNames, pin] using
      TermInfer.strLit (cmp := cmp) (env := env') d value
        (stringStored_keep keep (LiteralSupport.stringStored model agree support))

end VLean.FamilySoundness.NestedNativeLeaves
