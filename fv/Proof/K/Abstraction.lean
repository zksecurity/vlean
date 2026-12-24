import Proof.K.Abstraction.Scope

/-! Interpretation of the K kernel's unit abstraction requests. All
recursive calls keep the same scope array and use an immediate subterm
of the source expression. -/

set_option autoImplicit false
namespace VLean.K.Abstraction
open Swirl Core Expressions
open Judgment.Application (Store ExprRequest)
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:70 " *ₑ " => Swirl.Expr.mul

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {r : Frame}

private theorem exprAt (store : Store key params pvs heights traces events d)
    {start : Nat} (h : ExprRequest events r start) :
    ∃ row : Array F,
      readExpr d traces (cell r.cur start) = construct d (readExpr d traces) (cell r.cur start) row ∧
      cell row 9 = cell r.cur (start+1) ∧ cell row 10 = cell r.cur (start+2) ∧
      cell row 11 = cell r.cur (start+3) ∧ cell row 12 = cell r.cur (start+4) :=
  store.batch.unit_constructor store.expressions store.agrees h.fields

private theorem val_add {x y : F} (hx : x.val < 2 ^ 28) (hy : y.val < 2 ^ 28) :
    (x + y).val = x.val + y.val := by
  rw [Fin.val_add, Nat.mod_eq_of_lt (by omega : x.val + y.val < 2013265921)]

private theorem readSkip (store : Store key params pvs heights traces events d)
    (inv : checkInventory key = true) (h : Active skip params events r) :
    let a := cell r.cur
    Abs (readExpr d traces (a 4)) (Arrays.readArray d traces (a 16)) (a 1).val (a 13).val
      (readExpr d traces (a 4)) := by
  have sent : ExprRequest events r 4 := h.recordAt (bus := 3) (start := 4) (width := 9) (by decide) h.live
  have scope := scope_of_request store inv (h.requestAt (bus := 33) (msg := [c 16, c 1]) (by decide) h.live)
  have fvb := (store.batch.unit_attributes store.expressions store.agrees sent.fields).2.1
  have small := (Arrays.entry_bounds store.batch store.expressions sent.fields).2
  have diff := h.split (gate := c 0) (value := c 1 +ₑ c 10 *ₑ k (-1))
    (lo := 23) (hi := 24) (by decide) h.live
  have bound : (cell r.cur 10).val ≤ (cell r.cur 1).val := le28 small diff
    (by simp only [total]; grind)
  exact .abs_skip _ _ _ _ scope (fvb.symm ▸ bound)

private theorem readHit (store : Store key params pvs heights traces events d)
    (inv : checkInventory key = true) (h : Active hit params events r) :
    let a := cell r.cur
    Abs (readExpr d traces (a 13)) (Arrays.readArray d traces (a 40)) (a 10).val (a 37).val
      (readExpr d traces (a 22)) := by
  let a := cell r.cur
  have scope := scope_of_request store inv (h.requestAt (bus := 33) (msg := [c 40, c 10]) (by decide) h.live)
  obtain ⟨_, src, st, sx, sy, _⟩ := exprAt store (h.recordAt (bus := 3) (start := 13) (width := 9)
    (by decide) h.live)
  obtain ⟨_, dst, dt, dx, _, _⟩ := exprAt store (h.recordAt (bus := 3) (start := 22) (width := 9)
    (by decide) h.live)
  have srcTag : a 14 = 1 := h.column (rhs := k 1) (by decide) h.live
  have dstTag : a 23 = 0 := h.column (rhs := k 0) (by decide) h.live
  have index : a 24 = a 37 + a 34 := h.column (rhs := c 37 +ₑ c 34) (by decide) h.live
  have smallDepth : (a 37).val < 2 ^ 28 :=
    h.split (gate := c 0) (value := c 37) (lo := 38) (hi := 39) (by decide) h.live
  have smallIndex : (a 34).val < 2 ^ 28 :=
    h.split (gate := c 0) (value := c 34) (lo := 35) (hi := 36) (by decide) h.live
  have srcEq : readExpr d traces (a 13) = .fvar (a 15).val (readExpr d traces (a 16)) := by
    simpa [a, construct, st, sx, sy, srcTag] using src
  have dstEq : readExpr d traces (a 22) = .bvar ((a 37).val + (a 34).val) := by
    simpa [a, construct, dt, dx, dstTag, index, val_add smallDepth smallIndex] using dst
  have get := Arrays.get store.batch store.arrays (Bool.and_eq_true_iff.mp inv).2
    (h.requestAt (bus := 8) (msg := [c 40, c 34, c 13]) (by decide) h.live) (readExpr d traces)
  change Get (Arrays.readArray d traces (a 40)) (a 34).val (readExpr d traces (a 13)) at get
  rw [srcEq] at get
  change Abs (readExpr d traces (a 13)) _ _ _ (readExpr d traces (a 22))
  rw [srcEq, dstEq]
  exact .abs_hit _ _ _ _ _ _ scope get

private theorem readKeep (store : Store key params pvs heights traces events d)
    (inv : checkInventory key = true) (h : Active keep params events r) :
    let a := cell r.cur
    Abs (readExpr d traces (a 13)) (Arrays.readArray d traces (a 28)) (a 10).val (a 25).val
      (readExpr d traces (a 13)) := by
  let a := cell r.cur
  have scope := scope_of_request store inv (h.requestAt (bus := 33) (msg := [c 28, c 10]) (by decide) h.live)
  obtain ⟨_, src, st, sx, sy, _⟩ := exprAt store (h.recordAt (bus := 3) (start := 13) (width := 9)
    (by decide) h.live)
  have tag : a 14 = 1 := h.column (rhs := k 1) (by decide) h.live
  have shape : readExpr d traces (a 13) = .fvar (a 15).val (readExpr d traces (a 16)) := by
    simpa [a, construct, st, sx, sy, tag] using src
  change Abs (readExpr d traces (a 13)) _ _ _ (readExpr d traces (a 13))
  rw [shape]
  exact .abs_keep _ _ _ _ _ scope

private def Below (d : Decoders) (traces : List (Option Trace)) (events : List Event)
    (parent : F) : Prop :=
  ∀ {body args first depth result : F},
    sizeOf (readExpr d traces body) < sizeOf (readExpr d traces parent) →
    ((11, [body, args, first, depth, result]), (1 : F)) ∈ events →
    Abs (readExpr d traces body) (Arrays.readArray d traces args) first.val depth.val
      (readExpr d traces result)

private theorem readApp (store : Store key params pvs heights traces events d)
    (inv : checkInventory key = true) (h : Active app params events r)
    (ih : Below d traces events (cell r.cur 22)) :
    let a := cell r.cur
    Abs (readExpr d traces (a 22)) (Arrays.readArray d traces (a 61)) (a 19).val (a 58).val
      (readExpr d traces (a 31)) := by
  let a := cell r.cur
  let read := readExpr d traces
  have scope := scope_of_request store inv (h.requestAt (bus := 33) (msg := [c 61, c 19]) (by decide) h.live)
  obtain ⟨_, src, st, sx, sy, _⟩ := exprAt store (h.recordAt (bus := 3) (start := 22) (width := 9)
    (by decide) h.live)
  obtain ⟨_, dst, dt, dx, dy, _⟩ := exprAt store (h.recordAt (bus := 3) (start := 31) (width := 9)
    (by decide) h.live)
  have srcTag : a 23 = 4 := h.column (rhs := k 4) (by decide) h.live
  have srcFn : a 24 = a 40 := h.column (rhs := c 40) (by decide) h.live
  have srcArg : a 25 = a 1 := h.column (rhs := c 1) (by decide) h.live
  have dstTag : a 32 = 4 := h.column (rhs := k 4) (by decide) h.live
  have dstFn : a 33 = a 49 := h.column (rhs := c 49) (by decide) h.live
  have dstArg : a 34 = a 10 := h.column (rhs := c 10) (by decide) h.live
  have srcEq : read (a 22) = .app (read (a 40)) (read (a 1)) := by
    simpa [a, read, construct, st, sx, sy, srcTag, srcFn, srcArg] using src
  have dstEq : read (a 31) = .app (read (a 49)) (read (a 10)) := by
    simpa [a, read, construct, dt, dx, dy, dstTag, dstFn, dstArg] using dst
  have fn := ih (body := a 40) (args := a 61) (first := a 19) (depth := a 58) (result := a 49)
    (by change sizeOf (read (a 40)) < sizeOf (read (a 22)); rw [srcEq]; simp; omega)
    (h.requestAt (bus := 11) (msg := [c 40, c 61, c 19, c 58, c 49]) (by decide) h.live)
  have arg := ih (body := a 1) (args := a 61) (first := a 19) (depth := a 58) (result := a 10)
    (by change sizeOf (read (a 1)) < sizeOf (read (a 22)); rw [srcEq]; simp)
    (h.requestAt (bus := 11) (msg := [c 1, c 61, c 19, c 58, c 10]) (by decide) h.live)
  change Abs (read (a 22)) _ _ _ (read (a 31))
  rw [srcEq, dstEq]
  exact .abs_app _ _ _ _ _ _ _ scope fn arg

private theorem readBinder (store : Store key params pvs heights traces events d)
    (inv : checkInventory key = true) {pi : Bool} (h : Active (binder pi) params events r)
    (ih : Below d traces events (cell r.cur 40)) :
    let a := cell r.cur
    Abs (readExpr d traces (a 40)) (Arrays.readArray d traces (a 61)) (a 37).val (a 58).val
      (readExpr d traces (a 49)) := by
  let a := cell r.cur
  let read := readExpr d traces
  let ctor := if pi then Expr.pi else Expr.lam
  have scope := scope_of_request store inv (h.requestAt (bus := 33) (msg := [c 61, c 37]) (by cases pi <;> decide) h.live)
  obtain ⟨_, src, st, sx, sy, _⟩ := exprAt store (h.recordAt (bus := 3) (start := 40) (width := 9)
    (by cases pi <;> decide) h.live)
  obtain ⟨_, dst, dt, dx, dy, _⟩ := exprAt store (h.recordAt (bus := 3) (start := 49) (width := 9)
    (by cases pi <;> decide) h.live)
  have srcTag : a 41 = (if pi then 6 else 5) :=
    h.column (rhs := k (if pi then 6 else 5)) (by cases pi <;> decide) h.live
  have srcDom : a 42 = a 1 := h.column (rhs := c 1) (by cases pi <;> decide) h.live
  have srcBody : a 43 = a 19 := h.column (rhs := c 19) (by cases pi <;> decide) h.live
  have dstTag : a 50 = (if pi then 6 else 5) :=
    h.column (rhs := k (if pi then 6 else 5)) (by cases pi <;> decide) h.live
  have dstDom : a 51 = a 10 := h.column (rhs := c 10) (by cases pi <;> decide) h.live
  have dstBody : a 52 = a 28 := h.column (rhs := c 28) (by cases pi <;> decide) h.live
  have srcEq : read (a 40) = ctor (read (a 1)) (read (a 19)) := by
    cases pi <;> simpa [a, ctor, read, construct, st, sx, sy, srcTag, srcDom, srcBody] using src
  have dstEq : read (a 49) = ctor (read (a 10)) (read (a 28)) := by
    cases pi <;> simpa [a, ctor, read, construct, dt, dx, dy, dstTag, dstDom, dstBody] using dst
  have dom := ih (body := a 1) (args := a 61) (first := a 37) (depth := a 58) (result := a 10)
    (by
      change sizeOf (read (a 1)) < sizeOf (read (a 40))
      rw [srcEq]
      cases pi <;> simp [ctor] <;> omega)
    (h.requestAt (bus := 11) (msg := [c 1, c 61, c 37, c 58, c 10]) (by cases pi <;> decide) h.live)
  have body := ih (body := a 19) (args := a 61) (first := a 37) (depth := 1 + a 58) (result := a 28)
    (by
      change sizeOf (read (a 19)) < sizeOf (read (a 40))
      rw [srcEq]
      cases pi <;> simp [ctor])
    (h.requestAt (bus := 11) (msg := [c 19, c 61, c 37, k 1 +ₑ c 58, c 28]) (by cases pi <;> decide) h.live)
  have small : (a 58).val < 2 ^ 28 :=
    h.split (gate := c 0) (value := c 58) (lo := 59) (hi := 60) (by cases pi <;> decide) h.live
  rw [valAddOne small] at body
  change Abs (read (a 40)) _ _ _ (read (a 49))
  rw [srcEq, dstEq]
  cases pi
  · exact .abs_lam _ _ _ _ _ _ _ scope dom body
  · exact .abs_pi _ _ _ _ _ _ _ scope dom body

private theorem readProjection (store : Store key params pvs heights traces events d)
    (inv : checkInventory key = true) (h : Active projection params events r)
    (ih : Below d traces events (cell r.cur 30)) :
    let a := cell r.cur
    Abs (readExpr d traces (a 30)) (Arrays.readArray d traces (a 54)) (a 27).val (a 51).val
      (readExpr d traces (a 39)) := by
  let a := cell r.cur
  let read := readExpr d traces
  have scope := scope_of_request store inv (h.requestAt (bus := 33) (msg := [c 54, c 27]) (by decide) h.live)
  obtain ⟨_, src, st, sx, sy, sz⟩ := exprAt store (h.recordAt (bus := 3) (start := 30) (width := 9)
    (by decide) h.live)
  obtain ⟨_, dst, dt, dx, dy, dz⟩ := exprAt store (h.recordAt (bus := 3) (start := 39) (width := 9)
    (by decide) h.live)
  have srcTag : a 31 = 8 := h.column (rhs := k 8) (by decide) h.live
  have srcSlot : a 32 = a 3 := h.column (rhs := c 3) (by decide) h.live
  have srcField : a 33 = a 48 := h.column (rhs := c 48) (by decide) h.live
  have srcTarget : a 34 = a 61 := h.column (rhs := c 61) (by decide) h.live
  have dstTag : a 40 = 8 := h.column (rhs := k 8) (by decide) h.live
  have dstSlot : a 41 = a 3 := h.column (rhs := c 3) (by decide) h.live
  have dstField : a 42 = a 48 := h.column (rhs := c 48) (by decide) h.live
  have dstTarget : a 43 = a 70 := h.column (rhs := c 70) (by decide) h.live
  have srcEq : read (a 30) = .proj (d.slot (a 3)) (a 48).val (read (a 61)) := by
    simpa [a, read, construct, st, sx, sy, sz, srcTag, srcSlot, srcField, srcTarget] using src
  have dstEq : read (a 39) = .proj (d.slot (a 3)) (a 48).val (read (a 70)) := by
    simpa [a, read, construct, dt, dx, dy, dz, dstTag, dstSlot, dstField, dstTarget] using dst
  have target := ih (body := a 61) (args := a 54) (first := a 27) (depth := a 51) (result := a 70)
    (by change sizeOf (read (a 61)) < sizeOf (read (a 30)); rw [srcEq]; simp)
    (h.requestAt (bus := 11) (msg := [c 61, c 54, c 27, c 51, c 70]) (by decide) h.live)
  change Abs (read (a 30)) _ _ _ (read (a 39))
  rw [srcEq, dstEq]
  exact .abs_proj _ _ _ _ _ _ _ scope target

private theorem readLet (store : Store key params pvs heights traces events d)
    (inv : checkInventory key = true) (h : Active letE params events r)
    (ih : Below d traces events (cell r.cur 42)) :
    let a := cell r.cur
    Abs (readExpr d traces (a 42)) (Arrays.readArray d traces (a 63)) (a 39).val (a 60).val
      (readExpr d traces (a 51)) := by
  let a := cell r.cur
  let read := readExpr d traces
  have scope := scope_of_request store inv (h.requestAt (bus := 33) (msg := [c 63, c 39]) (by decide) h.live)
  obtain ⟨_, src, st, sx, sy, sz⟩ := exprAt store (h.recordAt (bus := 3) (start := 42) (width := 9)
    (by decide) h.live)
  obtain ⟨_, dst, dt, dx, dy, dz⟩ := exprAt store (h.recordAt (bus := 3) (start := 51) (width := 9)
    (by decide) h.live)
  have srcTag : a 43 = 7 := h.column (rhs := k 7) (by decide) h.live
  have srcType : a 44 = a 3 := h.column (rhs := c 3) (by decide) h.live
  have srcValue : a 45 = a 70 := h.column (rhs := c 70) (by decide) h.live
  have srcBody : a 46 = a 21 := h.column (rhs := c 21) (by decide) h.live
  have dstTag : a 52 = 7 := h.column (rhs := k 7) (by decide) h.live
  have dstType : a 53 = a 12 := h.column (rhs := c 12) (by decide) h.live
  have dstValue : a 54 = a 79 := h.column (rhs := c 79) (by decide) h.live
  have dstBody : a 55 = a 30 := h.column (rhs := c 30) (by decide) h.live
  have srcEq : read (a 42) = .letE (read (a 3)) (read (a 70)) (read (a 21)) := by
    simpa [a, read, construct, st, sx, sy, sz, srcTag, srcType, srcValue, srcBody] using src
  have dstEq : read (a 51) = .letE (read (a 12)) (read (a 79)) (read (a 30)) := by
    simpa [a, read, construct, dt, dx, dy, dz, dstTag, dstType, dstValue, dstBody] using dst
  have type := ih (body := a 3) (args := a 63) (first := a 39) (depth := a 60) (result := a 12)
    (by change sizeOf (read (a 3)) < sizeOf (read (a 42)); rw [srcEq]; simp; omega)
    (h.requestAt (bus := 11) (msg := [c 3, c 63, c 39, c 60, c 12]) (by decide) h.live)
  have value := ih (body := a 70) (args := a 63) (first := a 39) (depth := a 60) (result := a 79)
    (by change sizeOf (read (a 70)) < sizeOf (read (a 42)); rw [srcEq]; simp; omega)
    (h.requestAt (bus := 11) (msg := [c 70, c 63, c 39, c 60, c 79]) (by decide) h.live)
  have body := ih (body := a 21) (args := a 63) (first := a 39) (depth := 1 + a 60) (result := a 30)
    (by change sizeOf (read (a 21)) < sizeOf (read (a 42)); rw [srcEq]; simp)
    (h.requestAt (bus := 11) (msg := [c 21, c 63, c 39, k 1 +ₑ c 60, c 30]) (by decide) h.live)
  have small : (a 60).val < 2 ^ 28 :=
    h.split (gate := c 1) (value := c 60) (lo := 61) (hi := 62) (by decide) h.live
  rw [valAddOne small] at body
  change Abs (read (a 42)) _ _ _ (read (a 51))
  rw [srcEq, dstEq]
  exact .abs_let _ _ _ _ _ _ _ _ _ scope type value body

theorem readsAbs (store : Store key params pvs heights traces events d)
    (inv : checkInventory key = true) : Judgment.Binders.ReadsAbs d traces events := by
  have absCheck := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp inv).1).2
  intro body args first depth result sent
  induction rank : sizeOf (readExpr d traces body) using Nat.strong_induction_on
    generalizing body args first depth result with
  | ind _ ih =>
    have below : Below d traces events body := by
      intro child arr start cutoff out lt req
      exact ih _ (rank ▸ lt) req rfl
    obtain ⟨l, mem, r, h, fields⟩ := receive store.batch (by decide) absCheck sent
    simp only [layouts, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [skip, hit, keep, app, binder, projection, letE, List.map_cons, List.map_nil,
        List.cons.injEq, and_true] at fields <;>
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := fields
    · exact readSkip store inv h
    · exact readHit store inv h
    · exact readKeep store inv h
    · exact readApp store inv h below
    · exact readBinder store inv h below
    · exact readBinder store inv h below
    · exact readProjection store inv h below
    · exact readLet store inv h below

end VLean.K.Abstraction
