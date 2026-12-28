import Proof.K.Judgment.Iota.Premises
import Proof.K.Judgment.Stuck.Ranked

set_option autoImplicit false
namespace VLean.K.Judgment.Iota
open Swirl Core Core.Families Expressions

structure RankedRules (Γ : Context) (d : Decoders) (traces : List (Option Trace))
    (events : List Event) (limit : Nat) : Prop where
  constructorSlot : ∀ {i np nf rank : F} {tail : List F}, ((7, i :: 5 :: tail), (1 : F)) ∈ events →
    ((85, [i, np, nf, rank]), (1 : F)) ∈ events → Γ.1.kind (d.slot i) = .ctorSlot
  universeCount : ∀ {i kind u : F} {tail fields : List F},
    ((7, i :: kind :: u :: tail), (1 : F)) ∈ events → ((81, i :: fields), (1 : F)) ∈ events →
    Γ.2.universeCount (d.slot i) = u.val
  successor : ∀ {i elim : F} {fields : List F}, ((147, [i, 15, elim]), (1 : F)) ∈ events →
    ((85, i :: fields), (1 : F)) ∈ events → Γ.1.natOpClass (d.slot i) = 15
  publicExpr : ∀ {e : F}, ((128, [e, 0]), (1 : F)) ∈ events →
    Γ.2.exprPrivate (readExpr d traces e) = false
  ctorOf : ∀ {i family ordinal : F}, ((86, [i, family, ordinal]), (1 : F)) ∈ events →
    EarlierCtor events limit i → Γ.2.ctorOf (d.slot i) (d.slot family) ordinal.val
  /-- The item of a recursor at a position is the hash of tag 71 with the
  field count, extended by the constructor's address and by the hash of
  the rule. Each compression request carries its output minus its left
  input. -/
  recItem : ∀ {recursor item count ctor rhs : F} {address hash first second digest : J0.Digest},
    address.length = 8 → hash.length = 8 → first.length = 8 → second.length = 8 →
    digest.length = 8 →
    ((28, ctor :: address), (1 : F)) ∈ events →
    ((29, rhs :: hash), (1 : F)) ∈ events →
    ((2, List.replicate 8 0 ++ (71 :: count :: List.replicate 6 0) ++ first), (1 : F)) ∈ events →
    ((2, first ++ address ++ List.zipWith (· - ·) second first), (1 : F)) ∈ events →
    ((2, second ++ hash ++ List.zipWith (· - ·) digest second), (1 : F)) ∈ events →
    ((82, recursor :: item :: digest), (1 : F)) ∈ events →
    EarlierRec events limit recursor →
    Γ.2.recItem (d.slot recursor) item.val count.val (d.slot ctor) (readExpr d traces rhs)

theorem RankedRules.mono {Γ : Context} {d : Decoders} {traces : List (Option Trace)}
    {events : List Event} {m n : Nat} (h : RankedRules Γ d traces events n) (le : m ≤ n) :
    RankedRules Γ d traces events m where
  constructorSlot := h.constructorSlot
  universeCount := h.universeCount
  successor := h.successor
  publicExpr := h.publicExpr
  ctorOf sent earlier := h.ctorOf sent (earlier.mono le)
  recItem a b c e f g j k x y z earlier := h.recItem a b c e f g j k x y z (earlier.mono le)

end VLean.K.Judgment.Iota
