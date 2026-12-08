import Proof.CoreSoundness.BaseInduction
import Proof.CoreSoundness.Agreements.Environment

set_option autoImplicit false
namespace VLean.CoreSoundness
open VLean.Core

theorem stringListClosed {s : Environment} {str : String} {i : Nat} {e : Expr}
    (h : StringList s str i e) : e.fvb = 0 := by
  induction h <;> simp_all [Expr.fvb]

theorem expansionClosed {s : Environment} {str : String} {e : Expr}
    (h : StringExpansion s str e) : e.fvb = 0 := by
  cases h with
  | string_expand _ _ _ _ _ chars _ _ => simpa [Expr.fvb] using stringListClosed chars

private def charStep (c : Char) (tail : ConLeche.Expr) : ConLeche.Expr :=
  .app (.app (.app (.const ConLeche.listConsName [.zero]) (.const ConLeche.charName []))
    (.app (.const ConLeche.charOfNatName []) (.lit (.natVal c.toNat)))) tail

private def emptyChars : ConLeche.Expr :=
  .app (.const ConLeche.listNilName [.zero]) (.const ConLeche.charName [])

private theorem listTerm {s : Environment} {n : Names} {env : ConLeche.Env}
    (ag : EnvironmentAgreement s n env) (r : Nat → Nat) {str : String} {i : Nat} {e : Expr}
    (h : StringList s str i e) : term n r e = (str.toList.drop i).foldr charStep emptyChars := by
  induction h with
  | string_list_nil _ _ _ _ _ last nilD charD =>
    subst_vars
    simp [term, level, ag.stringHead _ _ _ _ nilD, ag.stringHead _ _ _ _ charD, emptyChars, stringName]
  | string_list_cons i _ _ _ _ _ _ _ ch _ cons charD ofNat scalar ih =>
    obtain ⟨hi, atIndex⟩ := List.getElem?_eq_some_iff.mp scalar
    rw [List.drop_eq_getElem_cons hi, List.foldr_cons, atIndex]
    simp [term, level, ih, ag.stringHead _ _ _ _ cons, ag.stringHead _ _ _ _ charD,
      ag.stringHead _ _ _ _ ofNat, stringName, charStep]

theorem expandedListTerm {s : Environment} {n : Names} {env : ConLeche.Env}
    (ag : EnvironmentAgreement s n env) (r : Nat → Nat) {str : String} {list : Expr} {c provider : Nat}
    (chars : StringList s str 0 list) (head : stringConstant s c .ofList 0 provider) :
    term n r (.app (.const c []) list) = ConLeche.strLitToConstructor str := by
  simp [term, ag.stringHead _ _ _ _ head, listTerm ag r chars, ConLeche.strLitToConstructor,
    stringName, emptyChars]
  rfl

theorem expansionTerm {s : Environment} {n : Names} {env : ConLeche.Env}
    (ag : EnvironmentAgreement s n env) (r : Nat → Nat) {str : String} {e : Expr}
    (h : StringExpansion s str e) : term n r e = ConLeche.strLitToConstructor str := by
  cases h with
  | string_expand _ _ _ _ _ chars head _ =>
    exact expandedListTerm ag r chars head

end VLean.CoreSoundness
