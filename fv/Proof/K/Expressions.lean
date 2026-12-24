import Proof.K.Expressions.Leaves
import Proof.K.Expressions.Composite

/-! Interpretation of K expression records into the kernel term type. -/

set_option autoImplicit false
namespace VLean.K.Expressions
open Swirl Stores
local notation "c" => Swirl.Expr.cur

private theorem messageCell {a b : Array F} {start : Nat} {arity : Fin 4} {traces : List (Option Trace)}
    {id : F} {trace : Trace} {j offset : Nat}
    (found : ReadAt traces (.expr arity) trace j id (L.cols a start 8))
    (eq : b = (frameAt trace #[] j).cur) (lt : offset < 8) :
    cell a (start + offset) = cell b (9 + offset) := by
  subst b
  have indexed := fields_cell found lt
  simpa [L.cols, List.getElem?_map, List.getElem?_range' lt, Store.payload] using indexed

private theorem Batch.recordBound {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
    {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
    {id : F} {a : Array F} {start : Nat}
    (batch : Batch key params pvs heights traces events) (checked : checkInventory key = true)
    (sent : ((3, id :: L.cols a start 8), (1 : F)) ∈ events) :
    Bounds a (start + 4) := by
  obtain ⟨_, _, _, found⟩ := batch.lookupExpr sent
  obtain ⟨lbr, fvb, lpb⟩ := (batch.checkedRow checked found).attributesBound
  exact ⟨messageCell found rfl (offset := 4) (by decide) ▸ lbr,
    messageCell found rfl (offset := 5) (by decide) ▸ fvb,
    messageCell found rfl (offset := 6) (by decide) ▸ lpb⟩

private def Earlier (events : List Event) (read : F → VLean.Expr) (id : F) : Prop :=
  ∀ (child : F) (a : Array F) (start : Nat), child.val < id.val →
    ((3, child :: L.cols a start 8), (1 : F)) ∈ events →
    Attributes (read child) (cell a (start + 4)) (cell a (start + 5)) (cell a (start + 6))

set_option maxHeartbeats 1000000 in
private theorem Batch.construct_at {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
    {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
    {arity : Fin 4} {trace : Trace} {j : Nat} {id : F} {fields : List F}
    (batch : Batch key params pvs heights traces events) (checked : checkInventory key = true)
    {d : Decoders} (agrees : d.Agrees traces events)
    (found : ReadAt traces (.expr arity) trace j id fields)
    (earlier : Earlier events (readExpr d traces) id) :
    let a := (frameAt trace #[] j).cur
    readExpr d traces id = construct d (readExpr d traces) id a ∧
      Attributes (readExpr d traces id) (cell a 13) (cell a 14) (cell a 15) := by
  let a := (frameAt trace #[] j).cur
  let v := cell a
  let read := readExpr d traces
  change Earlier events read id at earlier
  have step : read id = construct d (fun child => if child.val < id.val then read child else .bvar 0) id a :=
    batch.read_at d found
  suffices result : read id = construct d read id a ∧
      Attributes (construct d read id a) (v 13) (v 14) (v 15) by
    refine ⟨result.1, ?_⟩
    change Attributes (read id) (v 13) (v 14) (v 15)
    rw [result.1]
    exact result.2
  have h := batch.checkedRow checked found
  fin_cases arity
  · have kind : (v 9).val = 0 := congrArg Fin.val h.kind0
    rw [step]
    exact ⟨by simp [construct, ← show v = cell a from rfl, kind],
      by simpa only [construct, ← show v = cell a from rfl, kind] using h.bvar_attributes⟩
  · rcases h.kind1 with sort | nat | string
    · have kind : (v 9).val = 2 := congrArg Fin.val sort
      rw [step]
      exact ⟨by simp [construct, ← show v = cell a from rfl, kind],
        by simpa only [construct, ← show v = cell a from rfl, kind] using
          batch.sort_attributes agrees h sort⟩
    · have kind : (v 9).val = 9 := congrArg Fin.val nat
      rw [step]
      exact ⟨by simp [construct, ← show v = cell a from rfl, kind],
        by
          simp only [construct, ← show v = cell a from rfl, kind, Core.Primitive.Literal.expr]
          exact h.nat_attributes nat _⟩
    · have kind : (v 9).val = 10 := congrArg Fin.val string
      rw [step]
      exact ⟨by simp [construct, ← show v = cell a from rfl, kind],
        by simpa only [construct, ← show v = cell a from rfl, kind] using h.string_attributes string _⟩
  · rcases h.kind2 with fvar | const | binary
    · have kind : (v 9).val = 1 := congrArg Fin.val fvar
      have on := h.gate1.1 fvar
      obtain ⟨descent, sent⟩ := batch.childAt checked found h (gate := c 25)
        (col := 11) (start := 30) (lo := 28) (hi := 29) (by decide)
        (requirements_subset (by decide)) on
      change (v 11).val < id.val at descent
      have child := earlier (v 11) a 30 descent sent
      obtain ⟨lbr, fvb, lpb⟩ := h.fvar_fields on
      rw [step]
      constructor
      · simp only [construct, ← show v = cell a from rfl, kind, ite_eq_left descent]
      simp only [construct, ← show v = cell a from rfl, kind]
      change v 13 = 0 at lbr
      exact ⟨by rw [lbr]; rfl, fvb.symm, child.2.2.1.trans (congrArg Fin.val lpb).symm,
        h.attributesBound.2.2⟩
    · have kind : (v 9).val = 3 := congrArg Fin.val const
      rw [step]
      exact ⟨by simp [construct, ← show v = cell a from rfl, kind],
        by simpa only [construct, ← show v = cell a from rfl, kind] using
          h.const_attributes agrees const⟩
    · have on := (h.binaryGates binary).1
      obtain ⟨dx, sx⟩ := batch.childAt checked found h (gate := binaryGate)
        (col := 10) (start := 124) (lo := 120) (hi := 121) (by decide)
        (requirements_subset (by decide)) on
      obtain ⟨dy, sy⟩ := batch.childAt checked found h (gate := binaryGate)
        (col := 11) (start := 132) (lo := 122) (hi := 123) (by decide)
        (requirements_subset (by decide)) on
      change (v 10).val < id.val at dx
      change (v 11).val < id.val at dy
      obtain ⟨xl, xf, xp, _⟩ := earlier (v 10) a 124 dx sx
      obtain ⟨yl, yf, yp, _⟩ := earlier (v 11) a 132 dy sy
      obtain ⟨lbr, fvb, lpb⟩ := h.binary_fields binary
        (batch.recordBound checked sx) (batch.recordBound checked sy)
      rcases binary with app | lam | pi
      · have kind : (v 9).val = 4 := congrArg Fin.val app
        rw [step]
        constructor
        · simp only [construct, ← show v = cell a from rfl, kind, ite_eq_left dx, ite_eq_left dy]
        simp only [construct, ← show v = cell a from rfl, kind]
        exact ⟨by simpa only [Expr.lbr, xl, yl, app, ite_true, Nat.sub_zero] using lbr.symm,
          by simpa only [Expr.fvb, xf, yf] using fvb.symm,
          by simpa only [Core.exprLpb, xp, yp] using lpb.symm, h.attributesBound.2.2⟩
      · have kind : (v 9).val = 5 := congrArg Fin.val lam
        rw [step]
        constructor
        · simp only [construct, ← show v = cell a from rfl, kind, ite_eq_left dx, ite_eq_left dy]
        simp only [construct, ← show v = cell a from rfl, kind]
        have ne : cell (frameAt trace #[] j).cur 9 ≠ 4 := by rw [lam]; decide
        exact ⟨by simpa only [Expr.lbr, xl, yl, ite_eq_right ne] using lbr.symm,
          by simpa only [Expr.fvb, xf, yf] using fvb.symm,
          by simpa only [Core.exprLpb, xp, yp] using lpb.symm, h.attributesBound.2.2⟩
      · have kind : (v 9).val = 6 := congrArg Fin.val pi
        rw [step]
        constructor
        · simp only [construct, ← show v = cell a from rfl, kind, ite_eq_left dx, ite_eq_left dy]
        simp only [construct, ← show v = cell a from rfl, kind]
        have ne : cell (frameAt trace #[] j).cur 9 ≠ 4 := by rw [pi]; decide
        exact ⟨by simpa only [Expr.lbr, xl, yl, ite_eq_right ne] using lbr.symm,
          by simpa only [Expr.fvb, xf, yf] using fvb.symm,
          by simpa only [Core.exprLpb, xp, yp] using lpb.symm, h.attributesBound.2.2⟩
  · rcases h.kind3 with letE | proj
    · have kind : (v 9).val = 7 := congrArg Fin.val letE
      have on := h.gate7.1 letE
      obtain ⟨dx, sx⟩ := batch.childAt checked found h (gate := c 25)
        (col := 10) (start := 30) (lo := 26) (hi := 27) (by decide)
        (requirements_subset (by decide)) on
      obtain ⟨dy, sy⟩ := batch.childAt checked found h (gate := c 25)
        (col := 11) (start := 38) (lo := 28) (hi := 29) (by decide)
        (requirements_subset (by decide)) on
      obtain ⟨dz, sz⟩ := batch.childAt checked found h (gate := c 25)
        (col := 12) (start := 48) (lo := 46) (hi := 47) (by decide)
        (requirements_subset (by decide)) on
      change (v 10).val < id.val at dx
      change (v 11).val < id.val at dy
      change (v 12).val < id.val at dz
      obtain ⟨xl, xf, xp, _⟩ := earlier (v 10) a 30 dx sx
      obtain ⟨yl, yf, yp, _⟩ := earlier (v 11) a 38 dy sy
      obtain ⟨zl, zf, zp, _⟩ := earlier (v 12) a 48 dz sz
      obtain ⟨lbr, fvb, lpb⟩ := h.let_fields on (batch.recordBound checked sx)
        (batch.recordBound checked sy) (batch.recordBound checked sz)
      rw [step]
      constructor
      · simp only [construct, ← show v = cell a from rfl, kind, ite_eq_left dx, ite_eq_left dy, ite_eq_left dz]
      simp only [construct, ← show v = cell a from rfl, kind]
      exact ⟨by simpa only [Expr.lbr, xl, yl, zl] using lbr.symm,
        by simpa only [Expr.fvb, xf, yf, zf] using fvb.symm,
        by simpa only [Core.exprLpb, xp, yp, zp] using lpb.symm, h.attributesBound.2.2⟩
    · have kind : (v 9).val = 8 := congrArg Fin.val proj
      have on := h.gate8.1 proj
      obtain ⟨dz, sz⟩ := batch.childAt checked found h (gate := c 84)
        (col := 12) (start := 112) (lo := 110) (hi := 111) (by decide)
        (requirements_subset (by decide)) on
      change (v 12).val < id.val at dz
      obtain ⟨zl, zf, zp, _⟩ := earlier (v 12) a 112 dz sz
      obtain ⟨lbr, fvb, lpb⟩ := h.proj_fields on
      rw [step]
      constructor
      · simp only [construct, ← show v = cell a from rfl, kind, ite_eq_left dz]
      simp only [construct, ← show v = cell a from rfl, kind]
      exact ⟨zl.trans (congrArg Fin.val lbr).symm, zf.trans (congrArg Fin.val fvb).symm,
        zp.trans (congrArg Fin.val lpb).symm, h.attributesBound.2.2⟩

/-- At every live expression row the shared read function gives its
constructor, with the exact natural values of the three bound fields. -/
theorem Batch.interpret_row {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
    {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
    (batch : Batch key params pvs heights traces events) (checked : checkInventory key = true)
    {d : Decoders} (agrees : d.Agrees traces events) {arity : Fin 4} {trace : Trace} {j : Nat}
    {id : F} {fields : List F} (found : ReadAt traces (.expr arity) trace j id fields) :
    let a := (frameAt trace #[] j).cur
    readExpr d traces id = construct d (readExpr d traces) id a ∧
      Attributes (readExpr d traces id) (cell a 13) (cell a 14) (cell a 15) := by
  induction rank : id.val using Nat.strong_induction_on generalizing arity trace j id fields with
  | ind n ih =>
    apply batch.construct_at checked agrees found
    intro child a start smaller sent
    obtain ⟨childArity, childTrace, pos, childRow⟩ := batch.lookupExpr sent
    have facts := (ih child.val (rank ▸ smaller) childRow rfl).2
    have lbr := messageCell childRow rfl (offset := 4) (by decide)
    have fvb := messageCell childRow rfl (offset := 5) (by decide)
    have lpb := messageCell childRow rfl (offset := 6) (by decide)
    rw [lbr, fvb, lpb]
    exact facts

/-- The attributes of a unit Expr lookup agree with the shared read function. -/
theorem Batch.unit_attributes {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
    {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
    (batch : Batch key params pvs heights traces events) (checked : checkInventory key = true)
    {d : Decoders} (agrees : d.Agrees traces events)
    {id kind x y z lbr fvb lpb ax : F}
    (sent : ((3, [id, kind, x, y, z, lbr, fvb, lpb, ax]), (1 : F)) ∈ events) :
    Attributes (readExpr d traces id) lbr fvb lpb := by
  obtain ⟨_, _, _, found⟩ := batch.lookupExpr sent
  have attr := (batch.interpret_row checked agrees found).2
  have eq := fields_eq found
  simp only [List.cons.injEq, and_true] at eq
  obtain ⟨_, _, _, _, hlbr, hfvb, hlpb, _⟩ := eq
  rw [hlbr, hfvb, hlpb]
  exact attr

/-- One read function for the batch, with constructor equations for its
live rows and the exact attribute fields on every unit Expr message. -/
theorem Batch.exists_read {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
    {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
    (batch : Batch key params pvs heights traces events) (checked : checkInventory key = true)
    {d : Decoders} (agrees : d.Agrees traces events) :
    ∃ read : F → VLean.Expr,
      (∀ arity trace j id fields, ReadAt traces (.expr arity) trace j id fields →
        let a := (frameAt trace #[] j).cur
        read id = construct d read id a ∧
          (cell a 9 = 2 → read id = .sort (d.readLevel (cell a 10)))) ∧
      (∀ id kind x y z lbr fvb lpb ax, ((3, [id, kind, x, y, z, lbr, fvb, lpb, ax]), (1 : F)) ∈ events →
        Attributes (read id) lbr fvb lpb) := by
  refine ⟨readExpr d traces, ?_, ?_⟩
  · intro _ _ _ _ _ found
    exact ⟨(batch.interpret_row checked agrees found).1, batch.read_sort d found⟩
  · intro _ _ _ _ _ _ _ _ _ sent
    exact batch.unit_attributes checked agrees sent

end VLean.K.Expressions

#print axioms VLean.K.Expressions.Batch.childAt
#print axioms VLean.K.Expressions.Batch.interpret_row
#print axioms VLean.K.Expressions.Batch.unit_attributes
#print axioms VLean.K.Expressions.Batch.exists_read
