import Proof.K.Nested.Close.Inventory

set_option autoImplicit false
namespace VLean.K.Nested.Close
open Swirl Expressions
open Judgment.Application (Store)
open Judgment.Normal (Active provider_of_request)
open CoreSoundness (Names term)
open Shift (Site Child childMessage readTerm)
open LevelNorm (on eq)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {r : Frame} {s : Site} {names : Names}

local notation "atC" => cell r.cur

abbrev AbsMeaning (names : Names) (d : Decoders) (traces : List (Option Trace))
    (e i depth out : F) : Prop :=
  readTerm names d traces out = (readTerm names d traces e).abstract1 i.val depth.val

def Children (names : Names) (d : Decoders) (traces : List (Option Trace))
    (events : List Event) (r : Frame) (s : Site) : Prop :=
  ∀ {old new depth : F},
    sizeOf (readTerm names d traces old) < sizeOf (readTerm names d traces (cell r.cur s.source)) →
    ((170, [old, cell r.cur s.arg, depth, new]), (1 : F)) ∈ events →
    AbsMeaning names d traces old (cell r.cur s.arg) depth new

private theorem child_of_live {tag : F} {children : List Shift.Child}
    (live : Active params events (absCompound s tag children) r)
    (rec : Children names d traces events r s) {old new : Nat} {bind : Bool}
    (mem : (old, new, bind) ∈ children)
    (smaller : sizeOf (readTerm names d traces (atC old)) <
      sizeOf (readTerm names d traces (atC s.source))) :
    readTerm names d traces (atC new) = (readTerm names d traces (atC old)).abstract1 (atC s.arg).val
      (if bind then (atC s.depth).val + 1 else (atC s.depth).val) := by
  have sent := live.request (bus := 170) (message := childMessage s (old, new, bind))
    (by
      change _ ∈ Apps.exprRecord s.selector s.source :: Apps.exprRecord s.selector s.result :: _
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem mem)))
  cases bind
  · exact rec smaller sent
  · have eq := rec smaller sent
    have bounded := live.natBound (col := s.depth) (by simp [absCompound, Lift.compound, Lift.Site.member])
    change readTerm names d traces (atC new) = (readTerm names d traces (atC old)).abstract1 (atC s.arg).val
      (1 + atC s.depth).val at eq
    rw [valAddOne bounded] at eq
    exact eq

theorem binary_of_live (store : Store key params pvs heights traces events d)
    {tag : F} {x y x' y' : Nat} {bind : Bool}
    (kind : (tag = 4 ∧ bind = false) ∨ (tag = 5 ∨ tag = 6) ∧ bind = true)
    (live : Active params events (absCompound s tag [(x, x', false), (y, y', bind)]) r)
    (rec : Children names d traces events r s) :
    AbsMeaning names d traces (atC s.source) (atC s.arg) (atC s.depth) (atC s.result) := by
  have inTag := live.column (col := s.source+1) (rhs := k tag) (by simp [absCompound, Lift.compound, Lift.Site.member, List.zipIdx])
  have outTag := live.column (col := s.result+1) (rhs := k tag) (by simp [absCompound, Lift.compound, Lift.Site.member, List.zipIdx])
  rcases kind with ⟨rfl, rfl⟩ | ⟨rfl | rfl, rfl⟩
  all_goals
    obtain ⟨row, value, ht, hx, hy, _⟩ :=
      Apps.expr_at store live (start := s.source) (by simp [absCompound, Lift.compound, Lift.Site.member, List.zipIdx])
    obtain ⟨row', result, ht', hx', hy', _⟩ :=
      Apps.expr_at store live (start := s.result) (by simp [absCompound, Lift.compound, Lift.Site.member, List.zipIdx])
    have inX := live.column (col := s.source+2) (rhs := c x) (by simp [absCompound, Lift.compound, Lift.Site.member, List.zipIdx])
    have inY := live.column (col := s.source+3) (rhs := c y) (by simp [absCompound, Lift.compound, Lift.Site.member, List.zipIdx])
    have outX := live.column (col := s.result+2) (rhs := c x') (by simp [absCompound, Lift.compound, Lift.Site.member, List.zipIdx])
    have outY := live.column (col := s.result+3) (rhs := c y') (by simp [absCompound, Lift.compound, Lift.Site.member, List.zipIdx])
    simp only [total] at inTag outTag inX inY outX outY
    simp [construct, ht, hx, hy, inTag, inX, inY] at value
    simp [construct, ht', hx', hy', outTag, outX, outY] at result
    have cx := child_of_live live rec (old := x) (new := x') (bind := false) (by simp)
      (by simp [readTerm, value, term]; omega)
    have cy := child_of_live live rec (old := y) (new := y') (.tail _ (.head _))
      (by simp [readTerm, value, term])
    simp only [ite_true, ite_false, Bool.false_eq_true] at cx cy
    simp only [readTerm] at cx cy
    simp [AbsMeaning, readTerm, value, result, term, ConLeche.Expr.abstract1, ← cx, ← cy]

theorem let_of_live (store : Store key params pvs heights traces events d)
    {x y z x' y' z' : Nat}
    (live : Active params events (absCompound s 7 [(x, x', false), (y, y', false), (z, z', true)]) r)
    (rec : Children names d traces events r s) :
    AbsMeaning names d traces (atC s.source) (atC s.arg) (atC s.depth) (atC s.result) := by
  obtain ⟨row, value, ht, hx, hy, hz⟩ :=
    Apps.expr_at store live (start := s.source) (by simp [absCompound, Lift.compound, Lift.Site.member, List.zipIdx])
  obtain ⟨row', result, ht', hx', hy', hz'⟩ :=
    Apps.expr_at store live (start := s.result) (by simp [absCompound, Lift.compound, Lift.Site.member, List.zipIdx])
  have inTag := live.column (col := s.source+1) (rhs := k 7) (by simp [absCompound, Lift.compound, Lift.Site.member, List.zipIdx])
  have outTag := live.column (col := s.result+1) (rhs := k 7) (by simp [absCompound, Lift.compound, Lift.Site.member, List.zipIdx])
  have inX := live.column (col := s.source+2) (rhs := c x) (by simp [absCompound, Lift.compound, Lift.Site.member, List.zipIdx])
  have inY := live.column (col := s.source+3) (rhs := c y) (by simp [absCompound, Lift.compound, Lift.Site.member, List.zipIdx])
  have inZ := live.column (col := s.source+4) (rhs := c z) (by simp [absCompound, Lift.compound, Lift.Site.member, List.zipIdx])
  have outX := live.column (col := s.result+2) (rhs := c x') (by simp [absCompound, Lift.compound, Lift.Site.member, List.zipIdx])
  have outY := live.column (col := s.result+3) (rhs := c y') (by simp [absCompound, Lift.compound, Lift.Site.member, List.zipIdx])
  have outZ := live.column (col := s.result+4) (rhs := c z') (by simp [absCompound, Lift.compound, Lift.Site.member, List.zipIdx])
  simp only [total] at inTag outTag inX inY inZ outX outY outZ
  simp [construct, ht, hx, hy, hz, inTag, inX, inY, inZ] at value
  simp [construct, ht', hx', hy', hz', outTag, outX, outY, outZ] at result
  have cx := child_of_live live rec (old := x) (new := x') (bind := false) (by simp)
    (by simp [readTerm, value, term]; omega)
  have cy := child_of_live live rec (old := y) (new := y') (bind := false) (by simp)
    (by simp [readTerm, value, term]; omega)
  have cz := child_of_live live rec (old := z) (new := z') (bind := true) (by simp)
    (by simp [readTerm, value, term])
  simp only [ite_true, ite_false, Bool.false_eq_true] at cx cy cz
  simp only [readTerm] at cx cy cz
  simp [AbsMeaning, readTerm, value, result, term, ConLeche.Expr.abstract1, ← cx, ← cy, ← cz]

theorem proj_of_live (store : Store key params pvs heights traces events d)
    {x x' : Nat} (live : Active params events (absCompound s 8 [(x, x', false)]) r)
    (rec : Children names d traces events r s) :
    AbsMeaning names d traces (atC s.source) (atC s.arg) (atC s.depth) (atC s.result) := by
  obtain ⟨row, value, ht, hx, hy, hz⟩ :=
    Apps.expr_at store live (start := s.source) (by simp [absCompound, Lift.compound, Lift.Site.member, List.zipIdx])
  obtain ⟨row', result, ht', hx', hy', hz'⟩ :=
    Apps.expr_at store live (start := s.result) (by simp [absCompound, Lift.compound, Lift.Site.member, List.zipIdx])
  have inTag := live.column (col := s.source+1) (rhs := k 8) (by simp [absCompound, Lift.compound, Lift.Site.member, List.zipIdx])
  have outTag := live.column (col := s.result+1) (rhs := k 8) (by simp [absCompound, Lift.compound, Lift.Site.member, List.zipIdx])
  have inX := live.column (col := s.source+4) (rhs := c x) (by simp [absCompound, Lift.compound, Lift.Site.member, List.zipIdx])
  have outX := live.column (col := s.result+4) (rhs := c x') (by simp [absCompound, Lift.compound, Lift.Site.member, List.zipIdx])
  have owner := live.column (col := s.result+2) (rhs := c (s.source+2)) (by simp [absCompound, Lift.compound, Lift.Site.member, List.zipIdx])
  have index := live.column (col := s.result+3) (rhs := c (s.source+3)) (by simp [absCompound, Lift.compound, Lift.Site.member, List.zipIdx])
  simp only [total] at inTag outTag inX outX owner index
  simp [construct, ht, hx, hy, hz, inTag, inX] at value
  simp [construct, ht', hx', hy', hz', outTag, outX, owner, index] at result
  have cx := child_of_live live rec (old := x) (new := x') (bind := false) (by simp)
    (by simp [readTerm, value, term])
  simp only [ite_false, Bool.false_eq_true] at cx
  simp only [readTerm] at cx
  simp [AbsMeaning, readTerm, value, result, term, ConLeche.Expr.abstract1, ← cx]

private theorem same_of_live (store : Store key params pvs heights traces events d)
    {sel : Nat} {tag : F} (kind : tag = 0 ∨ tag = 2 ∨ tag = 3)
    (live : Active params events (absSame sel tag) r) :
    AbsMeaning names d traces (atC 100) (atC 109) (atC 112) (atC 100) := by
  obtain ⟨_, value, ht, _, _, _⟩ := Apps.expr_at store live (start := 100)
    (by simp [absSame, absRow, Shift.Site.member])
  have tagEq := Occur.kind_of_live live (start := 100) (tag := tag)
    (by simp [absSame, absRow, Shift.Site.member])
  rcases kind with h | h | h <;>
    simp [AbsMeaning, readTerm, value, construct, ht, tagEq, h, term, ConLeche.Expr.abstract1]

private theorem hit_of_live (store : Store key params pvs heights traces events d)
    (live : Active params events absHit r) :
    AbsMeaning names d traces (atC 100) (atC 109) (atC 112) (atC 115) := by
  obtain ⟨_, value, ht, hx, _, _⟩ := Apps.expr_at store live (start := 100) (by decide)
  have tag := live.column (col := 101) (rhs := k 1) (by decide)
  have idx := live.column (col := 102) (rhs := c 109) (by decide)
  have out := Shift.bvar_at (names := names) store live (start := 115) (index := c 112)
    (by decide) (by decide) (by decide)
  simpa [AbsMeaning, readTerm, value, construct, ht, hx, tag, idx, total, term,
    ConLeche.Expr.abstract1] using out

private theorem keep_of_live (store : Store key params pvs heights traces events d)
    (live : Active params events absKeep r) :
    AbsMeaning names d traces (atC 100) (atC 109) (atC 115) (atC 100) := by
  obtain ⟨_, value, ht, hx, _, _⟩ := Apps.expr_at store live (start := 100) (by decide)
  have tag := live.column (col := 101) (rhs := k 1) (by decide)
  have idx := live.column (col := 102) (rhs := c 112) (by decide)
  have test := live.test (value := .add (.mul (c 109) (k (-1))) (c 112))
    (bit := 118) (inverse := 119) (by decide)
  have zero := live.poly (e := c 118) (by decide)
  have ne : (atC 112).val ≠ (atC 109).val := by
    intro same
    have sameF : atC 112 = atC 109 := Fin.ext same
    simp only [total, sameF] at test
    have cancel : atC 109 * (-1 : F) + atC 109 = 0 := by grind
    rw [cancel, ite_eq_left rfl] at test
    exact (by decide : (0 : F) ≠ 1) (zero.symm.trans test)
  simp [AbsMeaning, readTerm, value, construct, ht, hx, tag, idx, total, term,
    ConLeche.Expr.abstract1, ne]

private theorem fvarRange_term (names : Names) (e : VLean.Expr) :
    (term names id e).fvarRange = e.fvb := by
  induction e <;> simp_all [term, ConLeche.Expr.fvarRange, VLean.Expr.fvb, Nat.max_assoc]

private theorem skip_of_live (store : Store key params pvs heights traces events d)
    (live : Active params events absSkip r) :
    AbsMeaning names d traces (atC 100) (atC 109) (atC 112) (atC 100) := by
  have src := (live.expr (start := 100) (by decide)).fields
  obtain ⟨_, _, _, found⟩ := store.batch.lookupExpr src
  have bound := (store.batch.checkedRow store.expressions found).attributesBound.2.1
  have fields := fields_eq found
  simp only [List.cons.injEq, and_true] at fields
  obtain ⟨_, _, _, _, _, hf, _⟩ := fields
  rw [← hf] at bound
  have diff := live.bound (s := Occur.splitAt 45 (.add (.mul (c 106) (k (-1))) (c 109)) 115)
    (by decide) live.live
  have le := le28 bound diff (right := atC 109) (by simp only [Occur.splitAt, total]; grind)
  change (atC 106).val ≤ (atC 109).val at le
  have fvb := (store.batch.unit_attributes store.expressions store.agrees src).2.1
  exact (NestedShiftBounds.abstract1_skip _ _ _
    (by simpa only [readTerm, fvarRange_term] using fvb.trans_le le)).symm

private theorem lit_of_live (store : Store key params pvs heights traces events d)
    (live : Active params events absLit r) :
    AbsMeaning names d traces (atC 100) (atC 109) (atC 112) (atC 100) := by
  obtain ⟨_, value, ht, _, _, _⟩ := Apps.expr_at store live (start := 100) (by decide)
  rcases Occur.literal_of_live live (start := 100) (natBit := 115) (by decide) with a | a <;>
    simp [AbsMeaning, readTerm, value, construct, ht, a, Core.Primitive.Literal.expr,
      term, ConLeche.Expr.abstract1]

theorem npAbs1_of_request (store : Store key params pvs heights traces events d)
    (checked : checkAbs key = true) (names : Names) {e i depth out : F}
    (sent : ((170, [e, i, depth, out]), (1 : F)) ∈ events) :
    AbsMeaning names d traces e i depth out := by
  induction rank : sizeOf (readTerm names d traces e) using Nat.strong_induction_on
      generalizing e i depth out with
  | ind _ ih =>
    obtain ⟨m, among, r, live, message⟩ :=
      provider_of_request store.batch checked (by decide : 170 ≠ 2) sent
    simp only [absMembers, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      change [cell r.cur _, cell r.cur _, cell r.cur _, cell r.cur _] = [e, i, depth, out] at message
      simp only [List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl, rfl, rfl⟩ := message
    · exact same_of_live store (by decide) live
    · exact hit_of_live store live
    · exact keep_of_live store live
    · exact skip_of_live store live
    · exact same_of_live store (by decide) live
    · exact same_of_live store (by decide) live
    · exact lit_of_live store live
    all_goals
      first
      | refine binary_of_live store (by decide) live ?_
      | refine let_of_live store live ?_
      | refine proj_of_live store live ?_
      intro old new cursor smaller request
      exact ih _ (rank ▸ smaller) request rfl

end VLean.K.Nested.Close
