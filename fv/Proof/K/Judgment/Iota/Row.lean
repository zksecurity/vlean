import Proof.K.Judgment.Iota.Layout
import Proof.K.Judgment.Iota.Premises
import Proof.K.Judgment.LiteralTyping.Reads

/-! Reading one active iota row. The lemmas here hold for any rule layout
and name the cells of a record by its first column. -/

set_option autoImplicit false
namespace VLean.K.Judgment.Iota
open Swirl Core Core.Families Expressions JudgmentRouting
open Application (Store)
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {Γ : Context} {r : Frame} {l : Rule.Layout}

/-- A request gated by the live flag alone. -/
theorem request (h : Rule.Active l params events r) {bus : Nat} {cols : List Nat}
    (mem : .request bus cols (c 0) ∈ l.reqs) : ((bus, cols.map (cell r.cur)), (1 : F)) ∈ events :=
  h.checked.requestAt mem h.checked.live

/-- An exactly registered interaction whose count is the live flag. -/
theorem sent (h : Rule.Active l params events r) {it : Interaction} (mem : it ∈ l.inst)
    (count : it.count = c 0) :
    ((it.bus, it.message.map (total params r)), (1 : F)) ∈ events := by
  have out := h.extra it mem
  rw [emit, count] at out
  have live : total params r (c 0) = 1 := h.checked.live
  rwa [live] at out

/-- The length of an expression array and its last step. -/
theorem arrayRead (h : Rule.Active l params events r)
    (store : Store key params pvs heights traces events d) {start : Nat}
    (mem : array start ∈ l.reqs) :
    (Arrays.readArray d traces (cell r.cur start)).length = (cell r.cur (start+4)).val ∧
    ((cell r.cur (start+1) = 0 ∧ Arrays.readArray d traces (cell r.cur start) = []) ∨
     (cell r.cur (start+1) = 1 ∧ Arrays.readArray d traces (cell r.cur start) =
        Arrays.readArray d traces (cell r.cur (start+2)) ++
          [readExpr d traces (cell r.cur (start+3))])) := by
  have record : ((5, [cell r.cur start, cell r.cur (start+1), cell r.cur (start+2),
      cell r.cur (start+3), cell r.cur (start+4), cell r.cur (start+5), cell r.cur (start+6)]),
      (1 : F)) ∈ events := request h mem
  obtain ⟨len, _, _, cases⟩ :=
    Arrays.expression_array store.batch store.expressions store.arrays store.agrees record
  exact ⟨len, cases.imp id fun ⟨on, _, snoc⟩ => ⟨on, snoc⟩⟩

theorem arrayLength (h : Rule.Active l params events r)
    (store : Store key params pvs heights traces events d) {start : Nat}
    (mem : array start ∈ l.reqs) :
    (cell r.cur (start+4)).val = (Arrays.readArray d traces (cell r.cur start)).length :=
  (arrayRead h store mem).1.symm

/-- The identifier, kind, universe arity and type of a slot record. -/
theorem slotRead (h : Rule.Active l params events r) {start : Nat} (mem : slot start ∈ l.reqs) :
    ((7, cell r.cur start :: cell r.cur (start+1) :: cell r.cur (start+2) ::
      cell r.cur (start+3) :: L.cols r.cur (start+4) 20), (1 : F)) ∈ events :=
  request h mem

theorem levelsLength (h : Rule.Active l params events r)
    (store : Store key params pvs heights traces events d)
    (levelArrays : ∀ i, d.readLevels i = (Arrays.Kind.level.read traces i).map d.readLevel)
    {start : Nat} (mem : levels start ∈ l.reqs) :
    (d.readLevels (cell r.cur start)).length = (cell r.cur (start+4)).val := by
  have record : ((6, [cell r.cur start, cell r.cur (start+1), cell r.cur (start+2),
      cell r.cur (start+3), cell r.cur (start+4), cell r.cur (start+5)]), (1 : F)) ∈ events :=
    request h mem
  have array := Arrays.view (b := .level) store.batch store.arrays record
  simpa [levelArrays] using array.length

/-- A record whose kind is the constant tag. -/
theorem constRead (h : Rule.Active l params events r)
    (store : Store key params pvs heights traces events d) {start : Nat}
    (mem : Rule.record start ∈ l.reqs) (tag : equalWhen 0 (start+1) (k 3) ∈ l.reqs) :
    readExpr d traces (cell r.cur start) =
      .const (d.slot (cell r.cur (start+2))) (d.readLevels (cell r.cur (start+3))) :=
  Normal.const_read store (h.expr mem) (h.col (v := k 3) tag)

/-- A checked gap puts a range-checked rank strictly below the row's own
rank. The split may be gated. -/
theorem rankBelow (h : Rule.Active l params events r) {gate : Swirl.Expr} {child lo hi : Nat}
    (mem : .split gate (Rule.gap l.rank child) lo hi ∈ l.reqs) (active : total #[] r gate = 1)
    (bound : (cell r.cur child).val < 2 ^ 28) :
    (cell r.cur child).val < (cell r.cur l.rank).val :=
  (Range.lt28 bound h.rank (h.checked.splitAt mem active)
    (by simp only [Rule.gap, total]; grind)).1

/-- A checked gap below the row's own rank gives the hypotheses at the
smaller rank. The split may be gated. -/
theorem below (h : Rule.Active l params events r)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ (cell r.cur l.rank).val)
    {gate : Swirl.Expr} {child lo hi : Nat}
    (mem : .split gate (Rule.gap l.rank child) lo hi ∈ l.reqs) (active : total #[] r gate = 1)
    (bound : (cell r.cur child).val < 2 ^ 28) :
    (cell r.cur child).val < (cell r.cur l.rank).val ∧
    Point.Below key params pvs traces events (d.reading traces) Γ (cell r.cur child).val := by
  have lt := rankBelow h mem active bound
  exact ⟨lt, ⟨fun s => ih.check (s.trans lt), fun s => ih.infer (s.trans lt),
    fun s => ih.red (s.trans lt), fun s => ih.defeq (s.trans lt)⟩⟩

/-- An ungated Infer premise with its own checked gap. -/
theorem inferBelow (h : Rule.Active l params events r)
    (routing : Routing key params pvs traces events)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ (cell r.cur l.rank).val)
    {x ty rank : Nat} (read : .request 19 [x, ty, rank] (c 0) ∈ l.reqs)
    (gap : Rule.smaller l.rank rank ∈ l.reqs) :
    Infer Γ.1 Γ.2 (readExpr d traces (cell r.cur x)) (readExpr d traces (cell r.cur ty)) := by
  obtain ⟨lt, provider⟩ := h.descent routing (bus := 19) (child := rank)
    (pre := [cell r.cur x, cell r.cur ty]) (by decide) (request h read) gap
  exact ih.infer lt provider

/-- Unless its two cells agree, an optional premise is enabled. -/
theorem Optional.enabled {reqs : List Requirement} (h : Checked events reqs r) {s : Optional}
    (tests : ∀ q ∈ s.tests, q ∈ reqs) :
    cell r.cur s.left = cell r.cur s.right ∨ cell r.cur s.gate = 1 := by
  by_cases same : cell r.cur s.left = cell r.cur s.right
  · exact .inl same
  · have test := h.zeroTestAt (gate := c 0) (value := s.difference) (bit := s.bit)
      (inverse := s.bit+1) (fun q mem => tests q (List.mem_append_left _ mem)) h.live
    have off : cell r.cur s.bit = 0 := test.2 (by
      intro z
      apply same
      simp only [Optional.difference, total] at z
      grind)
    have gate := h.zeroAt (poly := c 0 *ₑ (k 1 +ₑ c s.bit *ₑ k (-1)) -ₑ c s.gate)
      (tests _ (List.mem_append_right _ (List.mem_singleton_self _)))
    simp only [total] at gate
    rw [h.live, off] at gate
    exact .inr (by grind)

/-- An optional reduction: equal identifiers, or a Red premise at a smaller rank. -/
theorem optionalRed (h : Rule.Active l params events r)
    (routing : Routing key params pvs traces events)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ (cell r.cur l.rank).val)
    {s : Optional} (mem : ∀ q ∈ s.red l.rank, q ∈ l.reqs) :
    readExpr d traces (cell r.cur s.left) = readExpr d traces (cell r.cur s.right) ∨
    Red Γ.1 Γ.2 (readExpr d traces (cell r.cur s.left)) (readExpr d traces (cell r.cur s.right)) := by
  rcases Optional.enabled h.checked (s := s) (fun q qm => mem q (List.mem_append_left _ qm)) with
    same | on
  · exact .inl (congrArg _ same)
  · have premise : ((20, [cell r.cur s.left, cell r.cur s.right, cell r.cur s.rank]), (1 : F)) ∈
        events :=
      h.checked.requestAt (gate := c s.gate) (cols := [s.left, s.right, s.rank])
        (mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)))) on
    obtain ⟨bound, provider⟩ := routing.ranked (bus := 20)
      (pre := [cell r.cur s.left, cell r.cur s.right]) (by decide) premise
    obtain ⟨lt, _⟩ := below h ih (gate := c s.gate) (child := s.rank)
      (mem _ (List.mem_append_right _ List.mem_cons_self)) on bound
    exact .inr (ih.red lt provider)

end VLean.K.Judgment.Iota
