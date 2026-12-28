import Proof.K.Arrays.Expressions
import Proof.K.Expressions.Constructor
import Proof.K.Expressions.Reading
import Proof.K.Expressions.Digest

/-! Interpretation of the application rows' store and helper requests. -/

set_option autoImplicit false
namespace VLean.K.Judgment.Application
open Swirl Core Expressions

def ExprRequest (events : List Event) (r : Frame) (start : Nat) : Prop :=
  ((3, L.cols r.cur start 9), (1 : F)) ∈ events

theorem ExprRequest.fields {events : List Event} {r : Frame} {start : Nat}
    (h : ExprRequest events r start) :
    ((3, [cell r.cur start, cell r.cur (start+1), cell r.cur (start+2), cell r.cur (start+3),
      cell r.cur (start+4), cell r.cur (start+5), cell r.cur (start+6), cell r.cur (start+7),
      cell r.cur (start+8)]), (1 : F)) ∈ events := h

/-- Instantiation on bus 10 is proved separately. The arguments and terms use
the same readers as the application provider and all of its judgment premises. -/
def ReadsInst (d : Decoders) (traces : List (Option Trace)) (events : List Event) : Prop :=
  ∀ {body args depth result : F}, ((10, [body, args, depth, result]), (1 : F)) ∈ events →
    Inst (readExpr d traces body) (Arrays.readArray d traces args) depth.val (readExpr d traces result)

/-- A unit address read identifies the slot in the common declaration
numbering. The environment's eager slot refers to the signed setup pin. -/
structure ReadsEagerAddress (params : Array F) (d : Decoders) (refs : References)
    (env : Environment) (events : List Event) : Prop where
  slot : ∀ {id : F} {address : J0.Digest}, ((28, id :: address), (1 : F)) ∈ events →
    refs.slot address = d.slot id
  pin : ∀ {id : F} {address : J0.Digest}, ((28, id :: address), (1 : F)) ∈ events →
    env.eagerReduce (refs.slot address) = true → address = ExportCore.paramDigest params 912

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {r : Frame}

structure Store (key : OracleCircuit) (params : Array F) (pvs : List (Array F))
    (heights : List (Option Nat)) (traces : List (Option Trace)) (events : List Event)
    (d : Decoders) : Prop where
  batch : Batch key params pvs heights traces events
  expressions : Expressions.checkInventory key = true
  arrays : Arrays.checkInventory key = true
  agrees : d.Agrees traces events

theorem Store.read_ctor (store : Store key params pvs heights traces events d) {i : F}
    {tag x y z l f p a : F}
    (sent : ((3, [i, tag, x, y, z, l, f, p, a]), (1 : F)) ∈ events) :
    ∃ row : Array F, readExpr d traces i = construct d (readExpr d traces) i row ∧
      cell row 9 = tag ∧ cell row 10 = x ∧ cell row 11 = y :=
  let ⟨row, eq, ht, hx, hy, _⟩ := store.batch.unit_constructor store.expressions store.agrees sent
  ⟨row, eq, ht, hx, hy⟩

theorem Store.app (store : Store key params pvs heights traces events d) {i tag x y z l f p a : F}
    (sent : ((3, [i, tag, x, y, z, l, f, p, a]), (1 : F)) ∈ events) (kind : tag = 4) :
    readExpr d traces i = .app (readExpr d traces x) (readExpr d traces y) := by
  obtain ⟨row, eq, ht, hx, hy⟩ := store.read_ctor sent
  simpa [construct, ht, hx, hy, kind] using eq

theorem Store.pi (store : Store key params pvs heights traces events d) {i tag x y z l f p a : F}
    (sent : ((3, [i, tag, x, y, z, l, f, p, a]), (1 : F)) ∈ events) (kind : tag = 6) :
    readExpr d traces i = .pi (readExpr d traces x) (readExpr d traces y) := by
  obtain ⟨row, eq, ht, hx, hy⟩ := store.read_ctor sent
  simpa [construct, ht, hx, hy, kind] using eq

theorem Store.app_fields (store : Store key params pvs heights traces events d) {i tag x y z l f p a : F}
    {fn arg : VLean.Expr} (sent : ((3, [i, tag, x, y, z, l, f, p, a]), (1 : F)) ∈ events)
    (shape : readExpr d traces i = .app fn arg) :
    tag = 4 ∧ readExpr d traces x = fn := by
  obtain ⟨row, eq, ht, hx, _⟩ := store.read_ctor sent
  rw [eq] at shape
  unfold construct at shape
  simp only [ht, hx] at shape
  split at shape <;> simp [Primitive.Literal.expr] at shape
  exact ⟨Fin.ext (by assumption), shape.1⟩

theorem Store.const_fields (store : Store key params pvs heights traces events d) {i tag x y z l f p a : F}
    {slot : Nat} {us : List Level} (sent : ((3, [i, tag, x, y, z, l, f, p, a]), (1 : F)) ∈ events)
    (shape : readExpr d traces i = .const slot us) :
    tag = 3 ∧ d.slot x = slot := by
  obtain ⟨row, eq, ht, hx, _⟩ := store.read_ctor sent
  rw [eq] at shape
  unfold construct at shape
  simp only [ht, hx] at shape
  split at shape <;> simp [Primitive.Literal.expr] at shape
  exact ⟨Fin.ext (by assumption), shape.1⟩

theorem Store.lbr (store : Store key params pvs heights traces events d)
    {start : Nat} (sent : ExprRequest events r start) :
    (readExpr d traces (cell r.cur start)).lbr = (cell r.cur (start+5)).val :=
  (store.batch.unit_attributes store.expressions store.agrees sent.fields).1

theorem Store.singleton (store : Store key params pvs heights traces events d)
    {nil ns np ne nl nb nf args tag ap ae al ab af : F}
    (nilSent : ((5, [nil, ns, np, ne, nl, nb, nf]), (1 : F)) ∈ events)
    (argsSent : ((5, [args, tag, ap, ae, al, ab, af]), (1 : F)) ∈ events)
    (nilTag : ns = 0) (argsTag : tag = 1) (prior : ap = nil) :
    Arrays.readArray d traces args = [readExpr d traces ae] := by
  have n := (Arrays.expression_array store.batch store.expressions store.arrays store.agrees nilSent).2.2.2
  have a := (Arrays.expression_array store.batch store.expressions store.arrays store.agrees argsSent).2.2.2
  rw [nilTag] at n
  rw [argsTag, prior] at a
  rcases n with ⟨_, empty⟩ | ⟨off, _⟩
  · rcases a with ⟨off, _⟩ | ⟨_, _, snoc⟩
    · exact False.elim ((by decide : (1 : F) ≠ 0) off)
    · rw [snoc, empty, List.nil_append]
  · exact False.elim ((by decide : (0 : F) ≠ 1) off)

end VLean.K.Judgment.Application
