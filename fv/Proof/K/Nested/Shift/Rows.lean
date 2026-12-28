import Proof.K.Nested.Shift.Inventory
import Proof.K.Instantiation.Rows
import Proof.Families.NestedShiftBounds

set_option autoImplicit false
namespace VLean.K.Nested.Shift
open Swirl Expressions
open Judgment.Application (Store)
open Judgment.Normal (Active tagTests)
open CoreSoundness (Names term)
open LevelNorm (need natural)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

noncomputable abbrev readTerm (names : Names) (d : Decoders) (traces : List (Option Trace)) (e : F) :=
  term names id (readExpr d traces e)

noncomputable abbrev readTerms (names : Names) (d : Decoders) (traces : List (Option Trace)) (vs : F) :=
  (Arrays.readArray d traces vs).map (term names id)

noncomputable def Walk.apply (w : Walk) (names : Names) (d : Decoders) (traces : List (Option Trace))
    (e arg : F) (depth : Nat) : ConLeche.Expr :=
  match w with
  | .one => (readTerm names d traces e).instantiate1 (readTerm names d traces arg) depth
  | .list => (readTerm names d traces e).instantiateList (readTerms names d traces arg) depth

def Request (w : Walk) (events : List Event) (e arg depth out : F) : Prop :=
  ((w.bus, [e, arg, depth, out]), (1 : F)) ∈ events

abbrev Meaning (w : Walk) (names : Names) (d : Decoders) (traces : List (Option Trace))
    (e arg depth out : F) : Prop :=
  readTerm names d traces out = w.apply names d traces e arg depth.val

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {r : Frame} {w : Walk} {s : Site} {names : Names}

local notation "atC" => cell r.cur

theorem same_of_live (store : Store key params pvs heights traces events d)
    {tag : F} (kind : tag = 1 ∨ tag = 2 ∨ tag = 3)
    (live : Active params events (same w s tag) r) (result : s.result = s.source) :
    Meaning w names d traces (atC s.source) (atC s.arg) (atC s.depth) (atC s.result) := by
  obtain ⟨row, value, ht, _, _, _⟩ :=
    Apps.expr_at store live (start := s.source) (by simp [same, Site.member])
  have tagEq := live.column (col := s.source+1) (rhs := k tag) (by simp [same, Site.member])
  simp only [total] at tagEq
  rw [result]
  rcases kind with h | h | h <;> cases w <;>
    simp [Meaning, readTerm, Walk.apply, value, construct, ht, tagEq, h, term,
      ConLeche.Expr.instantiate1, ConLeche.Expr.instantiateList]

theorem literal_of_live (store : Store key params pvs heights traces events d)
    {nb sb : Nat} (live : Active params events (literal w s nb sb) r)
    (result : s.result = s.source) :
    Meaning w names d traces (atC s.source) (atC s.arg) (atC s.depth) (atC s.result) := by
  obtain ⟨row, value, ht, _, _, _⟩ :=
    Apps.expr_at store live (start := s.source) (by simp [literal, Site.member])
  have natTest := live.test (value := .add (k (-9)) (c (s.source+1)))
    (bit := nb) (inverse := nb+1) (by intro pol mem; simp [literal, Site.member] at mem ⊢; tauto)
  have strTest := live.test (value := .add (k (-10)) (c (s.source+1)))
    (bit := sb) (inverse := sb+1) (by intro pol mem; simp [literal, Site.member] at mem ⊢; tauto)
  have sum := live.poly (e := .sub (.add (c nb) (c sb)) (k 1))
    (by simp [literal, Site.member])
  simp only [total] at natTest strTest sum
  have tags : atC (s.source+1) = 9 ∨ atC (s.source+1) = 10 := by
    by_cases hn : atC (s.source+1) = 9
    · exact .inl hn
    by_cases hs : atC (s.source+1) = 10
    · exact .inr hs
    have nz : (-9 : F) + atC (s.source+1) ≠ 0 := by grind
    have sz : (-10 : F) + atC (s.source+1) ≠ 0 := by grind
    simp only [nz, sz, ite_false] at natTest strTest
    rw [natTest, strTest] at sum
    exact False.elim ((by decide : (0 : F) + 0 - 1 ≠ 0) sum)
  rw [result]
  rcases tags with h | h <;> cases w <;>
    simp [Meaning, readTerm, Walk.apply, value, construct, ht, h, Core.Primitive.Literal.expr, term,
      ConLeche.Expr.instantiate1, ConLeche.Expr.instantiateList]

theorem skip_of_live (store : Store key params pvs heights traces events d)
    {lo : Nat} (live : Active params events (skip w s lo) r) (result : s.result = s.source) :
    Meaning w names d traces (atC s.source) (atC s.arg) (atC s.depth) (atC s.result) := by
  have src := (live.expr (start := s.source) (by simp [skip, Site.member, Apps.exprRecord])).fields
  have diff := live.bound (s := s.split (.add (c s.depth) (.mul (c (s.source+5)) (k (-1)))) lo)
    (by simp [skip, Site.member]) live.live
  simp only [Site.split, total] at diff
  have eq : atC s.depth + atC (s.source+5) * -1 = atC s.depth - atC (s.source+5) := by grind
  rw [eq] at diff
  have bound := Instantiation.lbr_le store.batch store.expressions store.agrees src diff
  rw [result]
  cases w
  · exact (NestedShiftBounds.instantiate1_skip _ _ _ ((CoreSoundness.boundedTerm _ _ _).trans_le bound)).symm
  · exact (NestedShiftBounds.instantiateList_skip _ _ _ ((CoreSoundness.boundedTerm _ _ _).trans_le bound)).symm

theorem bvar_at (store : Store key params pvs heights traces events d)
    {m : LevelNorm.Member} (live : Active params events m r) {start : Nat} {index : Swirl.Expr}
    (mem : Apps.exprRecord m.selector start ∈ m.reads)
    (tag : LevelNorm.on m.selector (c (start+1)) ∈ m.zeros)
    (field : LevelNorm.eq m.selector (start+2) index ∈ m.zeros) :
    readTerm names d traces (atC start) = .bvar (total params r index).val := by
  obtain ⟨row, value, ht, hx, _, _⟩ := Apps.expr_at store live mem
  have tagEq := live.poly tag
  have indexEq := live.column field
  simp only [total] at tagEq
  simp [readTerm, value, construct, ht, hx, tagEq, indexEq, term]

theorem below_of_live (store : Store key params pvs heights traces events d)
    {index lo : Nat} (live : Active params events (below w s index lo) r)
    (result : s.result = s.source) :
    Meaning w names d traces (atC s.source) (atC s.arg) (atC s.depth) (atC s.result) := by
  have value := bvar_at (names := names) store live (start := s.source) (index := c index)
    (by simp [below, Site.member]) (by simp [below, Site.member]) (by simp [below, Site.member])
  have indexBound := live.natBound (col := index) (by simp [below, Site.member])
  have diff := live.bound (s := s.split (.add (.add (k (-1)) (c s.depth)) (.mul (c index) (k (-1)))) lo)
    (by simp [below, Site.member]) live.live
  have lt := Instantiation.lt_of_split indexBound diff (right := atC s.depth)
    (by simp only [Site.split, total]; grind)
  simp only [total] at value
  rw [result]
  cases w
  · simp [Meaning, readTerm, Walk.apply, value,
      Nat.ne_of_lt lt, Nat.not_lt_of_ge (Nat.le_of_lt lt)]
  · simp [Meaning, readTerm, Walk.apply, value, ConLeche.Expr.instantiateList, lt]

/-- Recursive premises of compound rows have the same substitution argument.
The opened input constructor witnesses strict descent. -/
def Children (w : Walk) (names : Names) (d : Decoders) (traces : List (Option Trace))
    (events : List Event) (r : Frame) (s : Site) : Prop :=
  ∀ {old new depth : F},
    sizeOf (readTerm names d traces old) < sizeOf (readTerm names d traces (cell r.cur s.source)) →
    Request w events old (cell r.cur s.arg) depth new →
    Meaning w names d traces old (cell r.cur s.arg) depth new

private theorem child_of_live {tag : F} {children : List Child}
    (live : Active params events (compound w s tag children) r)
    (rec : Children w names d traces events r s) {old new : Nat} {bind : Bool}
    (mem : (old, new, bind) ∈ children)
    (smaller : sizeOf (readTerm names d traces (atC old)) <
      sizeOf (readTerm names d traces (atC s.source))) :
    readTerm names d traces (atC new) = w.apply names d traces (atC old)
      (atC s.arg) (if bind then (atC s.depth).val + 1 else (atC s.depth).val) := by
  have sent := live.request (bus := w.bus) (message := childMessage s (old, new, bind))
    (by
      change _ ∈ Apps.exprRecord s.selector s.source :: Apps.exprRecord s.selector s.result :: _
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem mem)))
  cases bind
  · exact rec smaller sent
  · have eq := rec smaller sent
    have bounded := live.natBound (col := s.depth) (by simp [compound, Site.member])
    change readTerm names d traces (atC new) = w.apply names d traces (atC old)
      (atC s.arg) (1 + atC s.depth).val at eq
    rw [valAddOne bounded] at eq
    exact eq

theorem binary_of_live (store : Store key params pvs heights traces events d)
    {tag : F} {x y x' y' : Nat} {bind : Bool}
    (kind : (tag = 4 ∧ bind = false) ∨ (tag = 5 ∨ tag = 6) ∧ bind = true)
    (live : Active params events (compound w s tag [(x, x', false), (y, y', bind)]) r)
    (rec : Children w names d traces events r s) :
    Meaning w names d traces (atC s.source) (atC s.arg) (atC s.depth) (atC s.result) := by
  have inTag := live.column (col := s.source+1) (rhs := k tag) (by simp [compound, Site.member, List.zipIdx])
  have outTag := live.column (col := s.result+1) (rhs := k tag) (by simp [compound, Site.member, List.zipIdx])
  rcases kind with ⟨rfl, rfl⟩ | ⟨rfl | rfl, rfl⟩
  all_goals
    obtain ⟨row, value, ht, hx, hy, _⟩ :=
      Apps.expr_at store live (start := s.source) (by simp [compound, Site.member, List.zipIdx])
    obtain ⟨row', result, ht', hx', hy', _⟩ :=
      Apps.expr_at store live (start := s.result) (by simp [compound, Site.member, List.zipIdx])
    have inX := live.column (col := s.source+2) (rhs := c x) (by simp [compound, Site.member, List.zipIdx])
    have inY := live.column (col := s.source+3) (rhs := c y) (by simp [compound, Site.member, List.zipIdx])
    have outX := live.column (col := s.result+2) (rhs := c x') (by simp [compound, Site.member, List.zipIdx])
    have outY := live.column (col := s.result+3) (rhs := c y') (by simp [compound, Site.member, List.zipIdx])
    simp only [total] at inTag outTag inX inY outX outY
    simp [construct, ht, hx, hy, inTag, inX, inY] at value
    simp [construct, ht', hx', hy', outTag, outX, outY] at result
    have cx := child_of_live live rec (old := x) (new := x') (bind := false) (by simp)
      (by simp [readTerm, value, term]; omega)
    have cy := child_of_live live rec (old := y) (new := y') (.tail _ (.head _))
      (by simp [readTerm, value, term])
    simp only [ite_true, ite_false, Bool.false_eq_true] at cx cy
    cases w <;> simp only [Walk.apply, readTerm] at cx cy <;>
      simp [Meaning, readTerm, Walk.apply, value, result, term, ConLeche.Expr.instantiate1,
        ConLeche.Expr.instantiateList, ← cx, ← cy]

theorem let_of_live (store : Store key params pvs heights traces events d)
    {x y z x' y' z' : Nat}
    (live : Active params events (compound w s 7 [(x, x', false), (y, y', false), (z, z', true)]) r)
    (rec : Children w names d traces events r s) :
    Meaning w names d traces (atC s.source) (atC s.arg) (atC s.depth) (atC s.result) := by
  obtain ⟨row, value, ht, hx, hy, hz⟩ :=
    Apps.expr_at store live (start := s.source) (by simp [compound, Site.member, List.zipIdx])
  obtain ⟨row', result, ht', hx', hy', hz'⟩ :=
    Apps.expr_at store live (start := s.result) (by simp [compound, Site.member, List.zipIdx])
  have inTag := live.column (col := s.source+1) (rhs := k 7) (by simp [compound, Site.member, List.zipIdx])
  have outTag := live.column (col := s.result+1) (rhs := k 7) (by simp [compound, Site.member, List.zipIdx])
  have inX := live.column (col := s.source+2) (rhs := c x) (by simp [compound, Site.member, List.zipIdx])
  have inY := live.column (col := s.source+3) (rhs := c y) (by simp [compound, Site.member, List.zipIdx])
  have inZ := live.column (col := s.source+4) (rhs := c z) (by simp [compound, Site.member, List.zipIdx])
  have outX := live.column (col := s.result+2) (rhs := c x') (by simp [compound, Site.member, List.zipIdx])
  have outY := live.column (col := s.result+3) (rhs := c y') (by simp [compound, Site.member, List.zipIdx])
  have outZ := live.column (col := s.result+4) (rhs := c z') (by simp [compound, Site.member, List.zipIdx])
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
  cases w <;> simp only [Walk.apply, readTerm] at cx cy cz <;>
    simp [Meaning, readTerm, Walk.apply, value, result, term, ConLeche.Expr.instantiate1,
      ConLeche.Expr.instantiateList, ← cx, ← cy, ← cz]

theorem proj_of_live (store : Store key params pvs heights traces events d)
    {x x' : Nat} (live : Active params events (compound w s 8 [(x, x', false)]) r)
    (rec : Children w names d traces events r s) :
    Meaning w names d traces (atC s.source) (atC s.arg) (atC s.depth) (atC s.result) := by
  obtain ⟨row, value, ht, hx, hy, hz⟩ :=
    Apps.expr_at store live (start := s.source) (by simp [compound, Site.member, List.zipIdx])
  obtain ⟨row', result, ht', hx', hy', hz'⟩ :=
    Apps.expr_at store live (start := s.result) (by simp [compound, Site.member, List.zipIdx])
  have inTag := live.column (col := s.source+1) (rhs := k 8) (by simp [compound, Site.member, List.zipIdx])
  have outTag := live.column (col := s.result+1) (rhs := k 8) (by simp [compound, Site.member, List.zipIdx])
  have inX := live.column (col := s.source+4) (rhs := c x) (by simp [compound, Site.member, List.zipIdx])
  have outX := live.column (col := s.result+4) (rhs := c x') (by simp [compound, Site.member, List.zipIdx])
  have owner := live.column (col := s.result+2) (rhs := c (s.source+2)) (by simp [compound, Site.member, List.zipIdx])
  have index := live.column (col := s.result+3) (rhs := c (s.source+3)) (by simp [compound, Site.member, List.zipIdx])
  simp only [total] at inTag outTag inX outX owner index
  simp [construct, ht, hx, hy, hz, inTag, inX] at value
  simp [construct, ht', hx', hy', hz', outTag, outX, owner, index] at result
  have cx := child_of_live live rec (old := x) (new := x') (bind := false) (by simp)
    (by simp [readTerm, value, term])
  simp only [ite_false, Bool.false_eq_true] at cx
  cases w <;> simp only [Walk.apply, readTerm] at cx <;>
    simp [Meaning, readTerm, Walk.apply, value, result, term, ConLeche.Expr.instantiate1,
      ConLeche.Expr.instantiateList, ← cx]

end VLean.K.Nested.Shift
