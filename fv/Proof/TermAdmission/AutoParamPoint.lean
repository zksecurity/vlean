import Proof.TermAdmission.ProtectedPoints
import Proof.Families.NestedRelaxedAutoSlots

/-!
# The `autoParam` wrapper point, as an admitted point step

The one-universe wrapper `autoParam : (α : Sort u) → Lean.Syntax → Sort u := fun α _ => α` over a prior
`Lean.Syntax` slot `s`, as a `PointStep` of the core rules. The slot `s` is only assumed typed in the
preceding context (`Lean.Syntax : Type`, the stored type `Sort 1`); the point's formation, its body's
typing and the conversion of the inferred type are derived from the core rules, none assumed.

* `formed`: the type `(α : Sort u) → s → Sort u` has sort `max 1 (u+1)`;
* `checkedBody`: the body `fun α _ => α` is checked at that type;
* `autoParam_step`: the `PointStep` of the point, for any authenticity predicate its name satisfies;
* `autoParam_matches`: the preview reserved predicate (`autoParamMatches` over the preceding nested
  blocks) holds for the point, from the nested block's `Syntax` and its nullary `missing` constructor.

Nothing here activates the positive dispatcher: the current `Admits` cannot admit the point yet, so the
components are kept ready to assemble.
-/

set_option autoImplicit false
namespace VLean.TermAdmission.AutoParamPoint
open Core Core.Admission CoreSoundness
open Core.Families.Example (plug plugCorrect agrees bind bindCorrect piCheck)
open Core.Recursive (baseFull)

private def u := Level.param 0
private def A := Expr.sort u
private def αvar := Expr.fvar 0 A

/-- `Lean.Syntax`'s stored type. -/
def syntaxType : Expr := .sort (.succ .zero)

/-- The level of the wrapper's type: `max 1 (u + 1)`. -/
def autoLevel : Level := .max (.succ .zero) (.succ u)

theorem syntaxCheck {Γ : Families.Context} {s q : Nat} (hS : Γ.1.constType s 0 syntaxType q) :
    Core.Check Γ.1 Γ.2 (.const s []) syntaxType :=
  baseFull (.check_const s 0 q [] syntaxType syntaxType rfl hS (.linsts_skip _ _ rfl rfl) ⟨rfl,rfl⟩)

private theorem lamCheck {Γ : Families.Context} {D b T : Expr} {d : Nat} {l : Level}
    (dom : Core.Check Γ.1 Γ.2 D (.sort l))
    (opened : Core.Check Γ.1 Γ.2 (plug [.fvar d D] 0 b) T)
    (fresh : (Expr.lam D b).fvb ≤ d) (closed : closedPair (.lam D b) (.pi D (bind d 0 T)))
    (scope : agrees d D T) (bound : (bind d 0 T).fvb ≤ d) :
    Core.Check Γ.1 Γ.2 (.lam D b) (.pi D (bind d 0 T)) :=
  baseFull (.check_lam _ _ _ _ _ _ _ _ fresh (plugCorrect _ rfl _ _
    (by have h := closed.1; change max D.lbr (b.lbr-1) = 0 at h; simp; omega))
    dom (.inl rfl) opened (bindCorrect _ _ _ _ scope) bound closed)

theorem formed (Γ : Families.Context) {s q : Nat} (hS : Γ.1.constType s 0 syntaxType q) :
    Families.HasSort Γ (Reserved.autoParamType s) autoLevel := by
  have sort : Core.Check Γ.1 Γ.2 A (.sort (.succ u)) := baseFull (.check_sort _ ⟨rfl,rfl⟩)
  have syn := syntaxCheck hS
  refine ⟨_, ?_, .inl rfl⟩
  have inner : Core.Check Γ.1 Γ.2 (.pi (.const s []) A) (.sort autoLevel) :=
    piCheck (Γ := Γ) syn sort (by familyImaxFact) rfl
  exact piCheck (Γ := Γ) sort inner (by familyImaxFact) rfl

theorem checkedBody (Γ : Families.Context) {s q : Nat} (hS : Γ.1.constType s 0 syntaxType q) :
    Core.Check Γ.1 Γ.2 (Reserved.autoParamBody s) (Reserved.autoParamType s) := by
  have sort : Core.Check Γ.1 Γ.2 A (.sort (.succ u)) := baseFull (.check_sort _ ⟨rfl,rfl⟩)
  have var : Core.Check Γ.1 Γ.2 αvar A := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have syn := syntaxCheck hS
  have inner := lamCheck (Γ := Γ) (D := .const s []) (b := αvar) (T := A) (d := 1) syn var
    (by simp [Expr.fvb, αvar, A, u]) ⟨rfl,rfl⟩ trivial (by simp [Core.Families.Example.bind, Expr.fvb, A, u])
  exact lamCheck (Γ := Γ) (D := A) (b := .lam (.const s []) (.bvar 1)) (d := 0) sort inner
    (by simp [Expr.fvb, A, u]) ⟨rfl,rfl⟩ ⟨trivial,trivial⟩ (by simp [Core.Families.Example.bind, Expr.fvb, A, u])

/-- The wrapper point at slot `i` over the `Syntax` slot `s`. -/
def point (i s : Nat) : Point :=
  ⟨i, Reserved.autoParamName, 1, Reserved.autoParamType s, .definition (Reserved.autoParamBody s)⟩

theorem typeClosed (s : Nat) : Families.Closed 1 (Reserved.autoParamType s) :=
  ⟨rfl,rfl,by simp [Reserved.autoParamType, exprLpb, lpb, u]⟩

/-- **The wrapper point is admitted by the core rules** over a typed `Syntax` slot, for any
authenticity predicate its declaration satisfies. -/
theorem autoParam_step {reserved : Point → Prop} {before : Families.Context} {i s q : Nat}
    (fresh : Fresh before i) (authentic : reserved (point i s))
    (hS : before.1.constType s 0 syntaxType q) :
    PointStep reserved before (point i s) (publishPoint before (point i s)) := by
  apply PointStep.admit (u := autoLevel)
  · exact fresh
  · exact authentic
  · exact typeClosed s
  · exact formed before hS
  · intro v hv
    obtain rfl : v = Reserved.autoParamBody s := (Option.some.inj hv).symm
    refine ⟨(show Families.Closed 1 (Reserved.autoParamBody s) from ⟨rfl,rfl,by simp [Reserved.autoParamBody, exprLpb, lpb, u]⟩),_,checkedBody before hS,.inl rfl⟩
  · intro _ h; contradiction

open VLean.Core.Families.Nested (PublicBlock)

/-- A prior nested block's `Lean.Syntax` at slot `s` with a nullary `missing`, read as the boolean
witness of the positive dispatcher. -/
theorem syntaxWitness_of {s : Nat} {p : PublicBlock} (h0 : p.original.numUniverses = 0)
    (h1 : p.original.numParams = 0) {m : Families.Member} (hm : m ∈ p.original.members)
    (hi : m.former.index = s) (hn : m.former.name = Reserved.leanSyntaxName) {c : Families.Constructor}
    (hc : c ∈ m.ctors) (hcn : c.name = m.former.name.str "missing") (hf : c.numFields = 0)
    (ht : c.type = .const s []) : Reserved.syntaxWitness s p = true := by
  simp only [Reserved.syntaxWitness, Bool.and_eq_true, beq_iff_eq, List.any_eq_true]
  exact ⟨⟨h0, h1⟩, m, hm, ⟨hi, hn⟩, c, hc, ⟨hcn, hf⟩, by simp [ht]⟩

/-- **The preview reserved predicate holds for the wrapper point**: over the preceding nested blocks
`xs`, with a witnessed `Lean.Syntax` at `s`. -/
theorem autoParam_matches {xs : List Declaration} {i s : Nat}
    (w : VLean.FamilySoundness.NestedRelaxedAutoSlots.SyntaxWitnessAt xs s) :
    Reserved.autoParamMatches (VLean.FamilySoundness.NestedRelaxedAutoSlots.nestedBlocks xs)
      (point i s) = true := by
  obtain ⟨p, hp, h0, h1, m, hm, hi, hn, c, hc, hcn, hf, ht⟩ := w
  have := syntaxWitness_of h0 h1 hm hi hn hc hcn hf ht
  simp only [Reserved.autoParamMatches, point, Reserved.autoParamType, Reserved.autoParamBody,
    Bool.and_eq_true, beq_iff_eq, List.any_eq_true]
  exact ⟨⟨trivial, trivial⟩, trivial, p, (VLean.FamilySoundness.NestedRelaxedAutoSlots.mem_nestedBlocks).mpr hp, this⟩

end VLean.TermAdmission.AutoParamPoint
