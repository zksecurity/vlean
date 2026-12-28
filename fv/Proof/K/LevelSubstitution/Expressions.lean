import Proof.K.LevelSubstitution.Rows
import Proof.K.Judgment.Constants

/-! Interpretation of all eight bus 109 providers. The expression recursion
decreases the size of the decoded source. Sorts and constants use the
semantics of the exact unit requests on buses 110 and 111. -/

set_option autoImplicit false
namespace VLean.K.LevelSubstitution
open Swirl Core Expressions Abstraction
open Judgment.Application (Store ExprRequest)
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

def ReadsLInstLS (d : Decoders) (events : List Event) : Prop :=
  ∀ {src us dst : F}, ((110, [src, us, dst]), (1 : F)) ∈ events →
    LInstLS (d.readLevel src) (d.readLevels us) (d.readLevel dst)

def ReadsLInstAS (d : Decoders) (events : List Event) : Prop :=
  ∀ {src us dst : F}, ((111, [src, us, dst]), (1 : F)) ∈ events →
    LInstAS (d.readLevels src) (d.readLevels us) (d.readLevels dst)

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

private theorem scopeAt (store : Store key params pvs heights traces events d)
    {start : Nat} (h : ExprRequest events r start) (closed : cell r.cur (start+6) = 0) :
    (readExpr d traces (cell r.cur start)).fvb = 0 := by
  rw [(store.batch.unit_attributes store.expressions store.agrees h.fields).2.1, closed]
  rfl

private theorem readSkip (store : Store key params pvs heights traces events d)
    (h : Active exprSkip params events r) :
    LInstS (readExpr d traces (cell r.cur 1)) (d.readLevels (cell r.cur 10))
      (readExpr d traces (cell r.cur 1)) := by
  have sent : ExprRequest events r 1 := h.recordAt (bus := 3) (by decide) h.live
  have scope := scopeAt store sent (h.column (rhs := k 0) (by decide) h.live)
  have noParams : cell r.cur 8 = 0 := h.column (rhs := k 0) (by decide) h.live
  refine .linsts_skip _ _ scope ?_
  rw [(store.batch.unit_attributes store.expressions store.agrees sent.fields).2.2.1, noParams]
  rfl

private theorem readSort (store : Store key params pvs heights traces events d)
    (levels : ReadsLInstLS d events) (h : Active exprSort params events r) :
    let a := cell r.cur
    LInstS (readExpr d traces (a 1)) (d.readLevels (a 33)) (readExpr d traces (a 10)) := by
  let a := cell r.cur
  have src : ExprRequest events r 1 := h.recordAt (bus := 3) (by decide) h.live
  have dst : ExprRequest events r 10 := h.recordAt (bus := 3) (by decide) h.live
  have scope := scopeAt store src (h.column (rhs := k 0) (by decide) h.live)
  obtain ⟨_, srcEq, st, sx, _, _⟩ := exprAt store src
  obtain ⟨_, dstEq, dt, dx, _, _⟩ := exprAt store dst
  have st' : a 2 = 2 := h.column (rhs := k 2) (by decide) h.live
  have sx' : a 3 = a 19 := h.column (rhs := c 19) (by decide) h.live
  have dt' : a 11 = 2 := h.column (rhs := k 2) (by decide) h.live
  have dx' : a 12 = a 26 := h.column (rhs := c 26) (by decide) h.live
  have source : readExpr d traces (a 1) = .sort (d.readLevel (a 19)) := by
    simpa [a, construct, st, sx, st', sx'] using srcEq
  have target : readExpr d traces (a 10) = .sort (d.readLevel (a 26)) := by
    simpa [a, construct, dt, dx, dt', dx'] using dstEq
  have child := levels (h.requestAt (bus := 110) (msg := [c 19, c 33, c 26]) (by decide) h.live)
  change LInstS (readExpr d traces (a 1)) _ (readExpr d traces (a 10))
  rw [source, target]
  exact .linsts_sort _ _ _ (source ▸ scope) child

private theorem readConst (store : Store key params pvs heights traces events d)
    (arrays : ReadsLInstAS d events) (h : Active exprConst params events r) :
    let a := cell r.cur
    LInstS (readExpr d traces (a 25)) (d.readLevels (a 43)) (readExpr d traces (a 34)) := by
  let a := cell r.cur
  have src : ExprRequest events r 25 := h.recordAt (bus := 3) (by decide) h.live
  have dst : ExprRequest events r 34 := h.recordAt (bus := 3) (by decide) h.live
  have scope := scopeAt store src (h.column (rhs := k 0) (by decide) h.live)
  obtain ⟨_, srcEq, st, sx, sy, _⟩ := exprAt store src
  obtain ⟨_, dstEq, dt, dx, dy, _⟩ := exprAt store dst
  have st' : a 26 = 3 := h.column (rhs := k 3) (by decide) h.live
  have sx' : a 27 = a 1 := h.column (rhs := c 1) (by decide) h.live
  have sy' : a 28 = a 49 := h.column (rhs := c 49) (by decide) h.live
  have dt' : a 35 = 3 := h.column (rhs := k 3) (by decide) h.live
  have dx' : a 36 = a 1 := h.column (rhs := c 1) (by decide) h.live
  have dy' : a 37 = a 55 := h.column (rhs := c 55) (by decide) h.live
  have source : readExpr d traces (a 25) = .const (d.slot (a 1)) (d.readLevels (a 49)) := by
    simpa [a, construct, st, sx, sy, st', sx', sy'] using srcEq
  have target : readExpr d traces (a 34) = .const (d.slot (a 1)) (d.readLevels (a 55)) := by
    simpa [a, construct, dt, dx, dy, dt', dx', dy'] using dstEq
  have child := arrays (h.requestAt (bus := 111) (msg := [c 49, c 43, c 55]) (by decide) h.live)
  change LInstS (readExpr d traces (a 25)) _ (readExpr d traces (a 34))
  rw [source, target]
  exact .linsts_const _ _ _ _ (source ▸ scope) child

private def Below (d : Decoders) (traces : List (Option Trace)) (events : List Event)
    (parent : F) : Prop :=
  ∀ {src us dst : F}, sizeOf (readExpr d traces src) < sizeOf (readExpr d traces parent) →
    ((109, [src, us, dst]), (1 : F)) ∈ events →
    LInstS (readExpr d traces src) (d.readLevels us) (readExpr d traces dst)

private def Binary.ctor : Binary → VLean.Expr → VLean.Expr → VLean.Expr
  | .app => .app
  | .lam => .lam
  | .pi => .pi

private theorem readBinary (store : Store key params pvs heights traces events d)
    {form : Binary} (h : Active form.layout params events r)
    (ih : Below d traces events (cell r.cur form.source)) :
    let a := cell r.cur
    LInstS (readExpr d traces (a form.source)) (d.readLevels (a 55))
      (readExpr d traces (a (form.source + 9))) := by
  let a := cell r.cur
  let e := readExpr d traces
  let s := form.source
  let t := s + 9
  let x := form.left
  let y := form.right
  have src : ExprRequest events r s := h.recordAt (bus := 3) (by cases form <;> decide) h.live
  have dst : ExprRequest events r t := h.recordAt (bus := 3) (by cases form <;> decide) h.live
  have scope := scopeAt store src (h.column (rhs := k 0) (by cases form <;> decide) h.live)
  obtain ⟨_, srcEq, st, sx, sy, _⟩ := exprAt store src
  obtain ⟨_, dstEq, dt, dx, dy, _⟩ := exprAt store dst
  have st' : a (s+1) = form.tag := h.column (rhs := k form.tag) (by cases form <;> decide) h.live
  have sx' : a (s+2) = a x := h.column (rhs := c x) (by cases form <;> decide) h.live
  have sy' : a (s+3) = a y := h.column (rhs := c y) (by cases form <;> decide) h.live
  have dt' : a (t+1) = form.tag := h.column (rhs := k form.tag) (by cases form <;> decide) h.live
  have dx' : a (t+2) = a (x+9) := h.column (rhs := c (x+9)) (by cases form <;> decide) h.live
  have dy' : a (t+3) = a (y+9) := h.column (rhs := c (y+9)) (by cases form <;> decide) h.live
  have source : e (a s) = form.ctor (e (a x)) (e (a y)) := by
    cases form <;> simpa [a, e, construct, st, sx, sy, st', sx', sy', Binary.tag, Binary.ctor] using srcEq
  have target : e (a t) = form.ctor (e (a (x+9))) (e (a (y+9))) := by
    cases form <;> simpa [a, e, construct, dt, dx, dy, dt', dx', dy', Binary.tag, Binary.ctor] using dstEq
  have left := ih (src := a x) (us := a 55) (dst := a (x+9))
    (by change sizeOf (e (a x)) < sizeOf (e (a s)); rw [source]; cases form <;> simp [Binary.ctor] <;> omega)
    (h.requestAt (bus := 109) (msg := [c x, c 55, c (x+9)]) (by cases form <;> decide) h.live)
  have right := ih (src := a y) (us := a 55) (dst := a (y+9))
    (by change sizeOf (e (a y)) < sizeOf (e (a s)); rw [source]; cases form <;> simp [Binary.ctor])
    (h.requestAt (bus := 109) (msg := [c y, c 55, c (y+9)]) (by cases form <;> decide) h.live)
  change LInstS (e (a s)) _ (e (a t))
  rw [source, target]
  change (e (a s)).fvb = 0 at scope
  have closed := source ▸ scope
  cases form
  · exact .linsts_app _ _ _ _ _ closed left right
  · exact .linsts_lam _ _ _ _ _ closed left right
  · exact .linsts_pi _ _ _ _ _ closed left right

private theorem readProj (store : Store key params pvs heights traces events d)
    (h : Active exprProj params events r) (ih : Below d traces events (cell r.cur 27)) :
    let a := cell r.cur
    LInstS (readExpr d traces (a 27)) (d.readLevels (a 48)) (readExpr d traces (a 36)) := by
  let a := cell r.cur
  let e := readExpr d traces
  have src : ExprRequest events r 27 := h.recordAt (bus := 3) (by decide) h.live
  have dst : ExprRequest events r 36 := h.recordAt (bus := 3) (by decide) h.live
  have scope := scopeAt store src (h.column (rhs := k 0) (by decide) h.live)
  obtain ⟨_, srcEq, st, sx, sy, sz⟩ := exprAt store src
  obtain ⟨_, dstEq, dt, dx, dy, dz⟩ := exprAt store dst
  have st' : a 28 = 8 := h.column (rhs := k 8) (by decide) h.live
  have sx' : a 29 = a 3 := h.column (rhs := c 3) (by decide) h.live
  have sy' : a 30 = a 45 := h.column (rhs := c 45) (by decide) h.live
  have sz' : a 31 = a 54 := h.column (rhs := c 54) (by decide) h.live
  have dt' : a 37 = 8 := h.column (rhs := k 8) (by decide) h.live
  have dx' : a 38 = a 3 := h.column (rhs := c 3) (by decide) h.live
  have dy' : a 39 = a 45 := h.column (rhs := c 45) (by decide) h.live
  have dz' : a 40 = a 63 := h.column (rhs := c 63) (by decide) h.live
  have source : e (a 27) = .proj (d.slot (a 3)) (a 45).val (e (a 54)) := by
    simpa [a, e, construct, st, sx, sy, sz, st', sx', sy', sz'] using srcEq
  have target : e (a 36) = .proj (d.slot (a 3)) (a 45).val (e (a 63)) := by
    simpa [a, e, construct, dt, dx, dy, dz, dt', dx', dy', dz'] using dstEq
  have child := ih (src := a 54) (us := a 48) (dst := a 63)
    (by change sizeOf (e (a 54)) < sizeOf (e (a 27)); rw [source]; simp)
    (h.requestAt (bus := 109) (msg := [c 54, c 48, c 63]) (by decide) h.live)
  change LInstS (e (a 27)) _ (e (a 36))
  rw [source, target]
  exact .linsts_proj _ _ _ _ _ (source ▸ scope) child

private theorem readLet (store : Store key params pvs heights traces events d)
    (h : Active exprLet params events r) (ih : Below d traces events (cell r.cur 39)) :
    let a := cell r.cur
    LInstS (readExpr d traces (a 39)) (d.readLevels (a 57)) (readExpr d traces (a 48)) := by
  let a := cell r.cur
  let e := readExpr d traces
  have src : ExprRequest events r 39 := h.recordAt (bus := 3) (by decide) h.live
  have dst : ExprRequest events r 48 := h.recordAt (bus := 3) (by decide) h.live
  have scope := scopeAt store src (h.column (rhs := k 0) (by decide) h.live)
  obtain ⟨_, srcEq, st, sx, sy, sz⟩ := exprAt store src
  obtain ⟨_, dstEq, dt, dx, dy, dz⟩ := exprAt store dst
  have st' : a 40 = 7 := h.column (rhs := k 7) (by decide) h.live
  have sx' : a 41 = a 3 := h.column (rhs := c 3) (by decide) h.live
  have sy' : a 42 = a 63 := h.column (rhs := c 63) (by decide) h.live
  have sz' : a 43 = a 21 := h.column (rhs := c 21) (by decide) h.live
  have dt' : a 49 = 7 := h.column (rhs := k 7) (by decide) h.live
  have dx' : a 50 = a 12 := h.column (rhs := c 12) (by decide) h.live
  have dy' : a 51 = a 72 := h.column (rhs := c 72) (by decide) h.live
  have dz' : a 52 = a 30 := h.column (rhs := c 30) (by decide) h.live
  have source : e (a 39) = .letE (e (a 3)) (e (a 63)) (e (a 21)) := by
    simpa [a, e, construct, st, sx, sy, sz, st', sx', sy', sz'] using srcEq
  have target : e (a 48) = .letE (e (a 12)) (e (a 72)) (e (a 30)) := by
    simpa [a, e, construct, dt, dx, dy, dz, dt', dx', dy', dz'] using dstEq
  have type := ih (src := a 3) (us := a 57) (dst := a 12)
    (by change sizeOf (e (a 3)) < sizeOf (e (a 39)); rw [source]; simp; omega)
    (h.requestAt (bus := 109) (msg := [c 3, c 57, c 12]) (by decide) h.live)
  have value := ih (src := a 63) (us := a 57) (dst := a 72)
    (by change sizeOf (e (a 63)) < sizeOf (e (a 39)); rw [source]; simp; omega)
    (h.requestAt (bus := 109) (msg := [c 63, c 57, c 72]) (by decide) h.live)
  have body := ih (src := a 21) (us := a 57) (dst := a 30)
    (by change sizeOf (e (a 21)) < sizeOf (e (a 39)); rw [source]; simp)
    (h.requestAt (bus := 109) (msg := [c 21, c 57, c 30]) (by decide) h.live)
  change LInstS (e (a 39)) _ (e (a 48))
  rw [source, target]
  exact .linsts_let _ _ _ _ _ _ _ (source ▸ scope) type value body

theorem readsLInstS_of_operators (store : Store key params pvs heights traces events d)
    (inventory : checkBus key 109 exprLayouts = true)
    (levels : ReadsLInstLS d events) (arrays : ReadsLInstAS d events) :
    Judgment.Constants.ReadsLInstS d traces events := by
  intro src us dst sent
  induction rank : sizeOf (readExpr d traces src) using Nat.strong_induction_on
    generalizing src us dst with
  | ind _ ih =>
    have below : Below d traces events src := by
      intro child args result lt req
      exact ih _ (rank ▸ lt) req rfl
    obtain ⟨l, mem, r, h, fields⟩ := Abstraction.receive store.batch (by decide) inventory sent
    simp only [exprLayouts, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [exprSkip, exprSort, exprConst, Binary.layout, Binary.source, exprProj, exprLet,
        layout, List.map_cons, List.map_nil, List.cons.injEq, and_true] at fields <;>
      obtain ⟨rfl, rfl, rfl⟩ := fields
    · exact readSkip store h
    · exact readSort store levels h
    · exact readConst store arrays h
    · exact readBinary store h below
    · exact readBinary store h below
    · exact readBinary store h below
    · exact readProj store h below
    · exact readLet store h below

end VLean.K.LevelSubstitution
