import Proof.K.Judgment.Import
import Proof.K.Judgment.Export
import Proof.K.Point.Term
import Proof.CoreSoundness.RecursorConversion

/-! Interpretation of expression fact entries in an admission context.
The context and digest interpretation are parameters so that transporting
an earlier declaration history remains a separate proof obligation. -/

set_option autoImplicit false
namespace VLean.K.Judgment
open Swirl Core Core.Families J0

variable {Γ : Context} {d : Point.Reading} {log : Log} {events : List Event}
  {read : Digest → VLean.Expr} {valid : Entry → Prop}

/-- Strict equality may feed either import register. Every equality rule
checks the scope of both operands. Two uses of symmetry then give the
requested mode, leaving the original premises at their strictness. -/
theorem defEq_import {x y : VLean.Expr} (strict : DefEq Γ.1 Γ.2 x y true)
    (mode : Bool) : DefEq Γ.1 Γ.2 x y mode := by
  have scope : x.lbr = 0 ∧ y.lbr = 0 := by
    obtain ⟨inputs, rule, _⟩ := strict
    cases rule with
    | core row =>
      cases row with
      | base r => cases r <;> rename_i output <;> exact ⟨output.1, output.2.1⟩
      | structureEq r => cases r <;> rename_i output <;> exact ⟨output.1, output.2.1⟩
  have rev : DefEq Γ.1 Γ.2 y x true :=
    Recursive.baseFull (.defeq_symm _ _ true true strict ⟨scope.2, scope.1, .inr rfl⟩)
  exact Recursive.baseFull (.defeq_symm _ _ true mode rev ⟨scope.1, scope.2, .inr rfl⟩)

def Holds (Γ : Context) (kind : Nat) (x y : VLean.Expr) : Prop :=
  match kind with
  | 1 => Check Γ.1 Γ.2 x y
  | 2 => Infer Γ.1 Γ.2 x y
  | 3 => Red Γ.1 Γ.2 x y
  | 4 => DefEq Γ.1 Γ.2 x y true
  | _ => False

/-- Agreement is needed only for actual requests to the open-expression
store, including its nonzero rank bounds at export. -/
def ReadsOperands (d : Point.Reading) (read : Digest → VLean.Expr) (events : List Event) : Prop :=
  ∀ {id bound digest}, ((118, id :: bound :: digest), (1 : F)) ∈ events →
    read digest = d.expr id

def Meaning (Γ : Context) (read : Digest → VLean.Expr) (log : Log) (e : Entry) : Prop :=
  ∀ {k l r}, Opens log k l r e.address → Holds Γ k (read l) (read r)

theorem Exported.meaning {e : Entry} (exp : Exported log events e) (good : ¬Bad log)
    (operands : ReadsOperands d read events)
    (localProof : ∀ {k x y rank}, k ∈ [1,2,3,4] → Requested events k x y rank →
      Holds Γ k (d.expr x) (d.expr y)) : Meaning Γ read log e := by
  obtain ⟨kind, l, r, x, y, lx, ly, rank, opened, left, right, sent⟩ := exp
  intro k a b later
  obtain ⟨rfl, rfl, rfl⟩ := opened.unique good later
  rw [operands left, operands right]
  exact localProof opened.1 sent

theorem Imported.holds {kind : Nat} {x y : F} (h : Imported log valid events kind x y)
    (operands : ReadsOperands d read events)
    (history : ∀ e, valid e → J0.Hash log 73 [] e.info → Meaning Γ read log e) : Holds Γ kind (d.expr x) (d.expr y) := by
  obtain ⟨e, l, r, lx, ly, ok, header, opened, left, right⟩ := h
  rw [← operands left, ← operands right]
  exact history e ok header opened

theorem ImportMessage.check {x y k : F} (h : ImportMessage log valid events 18 [x,y,k])
    (operands : ReadsOperands d read events)
    (history : ∀ e, valid e → J0.Hash log 73 [] e.info → Meaning Γ read log e) : Check Γ.1 Γ.2 (d.expr x) (d.expr y) := by
  obtain ⟨a, b, casesMsg⟩ := h
  simp only [Nat.reduceEqDiff, false_and, or_false, true_and, List.cons.injEq, and_true] at casesMsg
  obtain ⟨⟨rfl, rfl, _⟩, imp⟩ := casesMsg
  exact imp.holds operands history

theorem ImportMessage.infer {x y k : F} (h : ImportMessage log valid events 19 [x,y,k])
    (operands : ReadsOperands d read events)
    (history : ∀ e, valid e → J0.Hash log 73 [] e.info → Meaning Γ read log e) : Infer Γ.1 Γ.2 (d.expr x) (d.expr y) := by
  obtain ⟨a, b, casesMsg⟩ := h
  simp only [Nat.reduceEqDiff, false_and, or_false, false_or, true_and, List.cons.injEq, and_true] at casesMsg
  obtain ⟨⟨rfl, rfl, _⟩, imp⟩ := casesMsg
  exact imp.holds operands history

theorem ImportMessage.red {x y k : F} (h : ImportMessage log valid events 20 [x,y,k])
    (operands : ReadsOperands d read events)
    (history : ∀ e, valid e → J0.Hash log 73 [] e.info → Meaning Γ read log e) : Red Γ.1 Γ.2 (d.expr x) (d.expr y) := by
  obtain ⟨a, b, casesMsg⟩ := h
  simp only [Nat.reduceEqDiff, false_and, or_false, false_or, true_and, List.cons.injEq, and_true] at casesMsg
  obtain ⟨⟨rfl, rfl, _⟩, imp⟩ := casesMsg
  exact imp.holds operands history

theorem ImportMessage.defeq {x y flag k : F} (h : ImportMessage log valid events 21 [x,y,flag,k])
    (operands : ReadsOperands d read events)
    (history : ∀ e, valid e → J0.Hash log 73 [] e.info → Meaning Γ read log e) (mode : Bool) :
    DefEq Γ.1 Γ.2 (d.expr x) (d.expr y) mode := by
  obtain ⟨a, b, casesMsg⟩ := h
  simp only [Nat.reduceEqDiff, false_and, false_or, true_and, List.cons.injEq, and_true] at casesMsg
  obtain ⟨⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩, imp⟩ := casesMsg <;>
    exact defEq_import (imp.holds operands history) mode

end VLean.K.Judgment
