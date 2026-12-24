import Proof.K.Slot.FamilyIds.Coordinates

/-! The interface root of a block opens to an ordered list of members.

Every state of the fold absorbs one digest for each earlier member. The step
row checks that a member comes after the last one in the order of the role,
the index and the ordinal, so no two members of the list have the same
coordinates. -/

set_option autoImplicit false
namespace VLean.K.Slot.FamilyIds
open Swirl J0 Expressions ExportCore
open LevelNorm (Member on)
open Judgment.Normal (Active)
open Nested.Publication (digest_total opened)
open Family.Seal (Row)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

/-- The order of the members in an interface root. -/
def Before (x y : Coords) : Prop :=
  x.1.val < y.1.val ∨ (x.1 = y.1 ∧
    (x.2.1.val < y.2.1.val ∨ (x.2.1 = y.2.1 ∧ x.2.2.val < y.2.2.val)))

theorem Before.ne {x y : Coords} (h : Before x y) : x ≠ y := by
  rintro rfl
  rcases h with h | ⟨_, h | ⟨_, h⟩⟩ <;> exact Nat.lt_irrefl _ h

theorem Before.trans {x y z : Coords} (h : Before x y) (h' : Before y z) : Before x z := by
  unfold Before at *
  rcases h with h | ⟨e, h | ⟨e', h⟩⟩ <;> rcases h' with g | ⟨f, g | ⟨f', g⟩⟩
  · exact .inl (Nat.lt_trans h g)
  · exact .inl (f ▸ h)
  · exact .inl (f ▸ h)
  · exact .inl (e ▸ g)
  · exact .inr ⟨e.trans f, .inl (Nat.lt_trans h g)⟩
  · exact .inr ⟨e.trans f, .inl (f' ▸ h)⟩
  · exact .inl (e ▸ g)
  · exact .inr ⟨e.trans f, .inl (e' ▸ g)⟩
  · exact .inr ⟨e.trans f, .inr ⟨e'.trans f', Nat.lt_trans h g⟩⟩

/-- A member of an interface root. -/
structure Item where
  coords : Coords
  info : Digest
  digest : Digest

def Item.Opens (log : Log) (x : Item) : Prop :=
  Absorb log zero [[59, x.coords.1, x.coords.2.1, x.coords.2.2, 0, 0, 0, 0], x.info] x.digest

/-- The state of the fold after the listed members. -/
structure Fold (log : Log) (total position : F) (last : Coords) (state : Digest) (items : List Item) :
    Prop where
  size : position.val = items.length
  opens : ∀ x ∈ items, x.Opens log
  sorted : items.Pairwise fun x y => Before x.coords y.coords
  upto : ∀ x ∈ items, x.coords = last ∨ Before x.coords last
  small : position ≠ 0 → last.Small
  chain : Absorb log zero ([61, total, 0, 0, 0, 0, 0, 0] :: items.map Item.digest) state

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event} {log : Log}
  {r : Frame}

/-- The message of a fold state. -/
def message (q total position : F) (last : Coords) (state : Digest) : List F :=
  [q, total, position, last.1, last.2.1, last.2.2] ++ state

theorem message_inj {q q' t t' n n' : F} {x x' : Coords} {d d' : Digest}
    (h : message q t n x d = message q' t' n' x' d') :
    q = q' ∧ t = t' ∧ n = n' ∧ x = x' ∧ d = d' := by
  simp only [message, List.cons_append, List.nil_append, List.cons.injEq] at h
  obtain ⟨a, b, e, f, g, i, j⟩ := h
  exact ⟨a, b, e, Prod.ext f (Prod.ext g i), j⟩

/-- The flag of the test `left = right`. -/
theorem same_flag (h : Active params events step r) {left right flag : Nat}
    (mem : ∀ e ∈ same left right flag, e ∈ step.zeros) :
    (cell r.cur left = cell r.cur right ∧ cell r.cur flag = 1) ∨ cell r.cur flag = 0 := by
  have product := h.poly (mem _ List.mem_cons_self)
  have inverse := h.poly (mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  simp only [total] at product inverse
  by_cases eq : cell r.cur left = cell r.cur right
  · refine .inl ⟨eq, ?_⟩
    rw [eq] at inverse
    grind
  · refine .inr ((babyBear_mul_eq_zero _ _).mp product |>.resolve_left ?_)
    intro z
    exact eq (by grind)

/-- The step row orders its member after the last one. -/
theorem step_order (h : Active params events step r) (position : cell r.cur 3 ≠ 0)
    (last : Coords.Small (cell r.cur 10, cell r.cur 11, cell r.cur 12))
    (next : Coords.Small (cell r.cur 13, cell r.cur 14, cell r.cur 15)) :
    Before (cell r.cur 10, cell r.cur 11, cell r.cur 12)
      (cell r.cur 13, cell r.cur 14, cell r.cur 15) := by
  have first := h.poly (e := c 3 *ₑ c 24) (by decide)
  have later := h.zero (e := c 0 *ₑ (k 1 +ₑ c 24 *ₑ k (-1)) -ₑ c 26) (by decide)
  have e29 := h.zero (e := c 26 *ₑ (k 1 +ₑ c 27 *ₑ k (-1)) -ₑ c 29) (by decide)
  have e32 := h.zero (e := c 26 *ₑ c 27 -ₑ c 32) (by decide)
  have e35 := h.zero (e := c 32 *ₑ (k 1 +ₑ c 33 *ₑ k (-1)) -ₑ c 35) (by decide)
  have e38 := h.zero (e := c 32 *ₑ c 33 -ₑ c 38) (by decide)
  have e41 := h.zero (e := c 38 *ₑ (k 1 +ₑ c 39 *ₑ k (-1)) -ₑ c 41) (by decide)
  have e44 := h.zero (e := c 38 *ₑ c 39 -ₑ c 44) (by decide)
  have never := h.poly (e := c 44) (by decide)
  have live : cell r.cur 0 = 1 := h.live
  simp only [total] at first later e29 e32 e35 e38 e41 e44 never
  have z24 := ((babyBear_mul_eq_zero _ _).mp first).resolve_left position
  have one : cell r.cur 26 = 1 := by rw [z24, live] at later; grind
  have less {gate left right low : Nat} (mem : above gate left right low ∈ step.splits)
      (on : cell r.cur gate = 1) (bl : (cell r.cur left).val < 2 ^ 28)
      (br : (cell r.cur right).val < 2 ^ 28) : (cell r.cur right).val < (cell r.cur left).val := by
    have bound := h.bound mem on
    exact (Range.lt28 br bl bound (by simp only [above, total]; grind)).1
  unfold Before
  rcases same_flag h (left := 13) (right := 10) (flag := 27) (by decide) with ⟨eq, on⟩ | off
  · rcases same_flag h (left := 14) (right := 11) (flag := 33) (by decide) with ⟨eq', on'⟩ | off'
    · rcases same_flag h (left := 15) (right := 12) (flag := 39) (by decide) with ⟨eq'', on''⟩ | off''
      · grind
      · exact .inr ⟨eq.symm, .inr ⟨eq'.symm, less (gate := 41) (low := 42) (by decide) (by grind)
          next.2.2 last.2.2⟩⟩
    · exact .inr ⟨eq.symm, .inl (less (gate := 35) (low := 36) (by decide) (by grind)
        next.2.1 last.2.1)⟩
  · exact .inl (less (gate := 29) (low := 30) (by decide) (by grind) next.1 last.1)

/-- The member that a step row absorbs. -/
def stepItem (r : Frame) : Item :=
  ⟨(cell r.cur 13, cell r.cur 14, cell r.cur 15), rowDigest r 45, rowDigest r 61⟩

theorem step_message (r : Frame) (params : Array F) :
    stepTake.map (total params r) = message (cell r.cur 1) (cell r.cur 2) (cell r.cur 3)
      (cell r.cur 10, cell r.cur 11, cell r.cur 12) (rowDigest r 16) ∧
    stepGive.map (total params r) = message (cell r.cur 1) (cell r.cur 2) (1 + cell r.cur 3)
      (cell r.cur 13, cell r.cur 14, cell r.cur 15) (rowDigest r 69) := by
  constructor <;>
    simp only [stepTake, stepGive, List.map_append, List.map_cons, List.map_nil, total, digest_total,
      message]

/-- The coordinates and the interface of a requested member. -/
theorem item_row (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) (get : Arrays.checkGet key = true)
    {q role i j : F} {info : Digest} (sent : ((137, [q, role, i, j] ++ info), (1 : F)) ∈ events) :
    Coords.Small (role, i, j) := by
  obtain ⟨p, listed, flow, r, uses⟩ :=
    provider_of_request batch (bus_checked checked (bus := 137) (ports := items) (by simp [buses]))
      (by decide) sent
  rw [items, List.mem_cons] at listed
  rcases listed with rfl | listed
  · exact (flow rfl).elim
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp listed
  obtain ⟨_, row⟩ := uses.row
  have message := uses.message
  simp only [once, Kind.give, List.map_cons, total, List.cons_append,
    List.nil_append, List.cons.injEq] at message
  obtain ⟨rfl, rfl, rfl, rfl, _⟩ := message
  have read := row.active.request (bus := 132) (message := x.coordinates) (by
    refine List.mem_append_left _ (List.mem_cons_of_mem _ ?_)
    simp [Kind.reads, once, Kind.rule, FamilyIds.rule])
  exact coordinates_small batch checked get read

/-- A step row extends the fold of the state that it requests. -/
theorem Fold.step (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) (get : Arrays.checkGet key = true)
    (compress : UnitCompressLogged log events) (h : Active params events step r) {items : List Item}
    (fold : Fold log (cell r.cur 2) (cell r.cur 3) (cell r.cur 10, cell r.cur 11, cell r.cur 12)
      (rowDigest r 16) items) :
    Fold log (cell r.cur 2) (1 + cell r.cur 3) (cell r.cur 13, cell r.cur 14, cell r.cur 15)
      (rowDigest r 69) (items ++ [stepItem r]) := by
  have bound : (cell r.cur 3).val < 2 ^ 28 :=
    h.bound (s := Nested.Header.splitAt 0 (c 3) 6) (by decide) h.live
  have next := item_row batch checked get (q := cell r.cur 1) (info := rowDigest r 45) (by
    simpa only [List.map_append, List.map_cons, List.map_nil, total, digest_total] using
      h.request (bus := 137) (message := [c 1, c 13, c 14, c 15] ++ Nested.Publication.digest 45)
        (by decide))
  have order : ∀ x ∈ items, Before x.coords (stepItem r).coords := by
    intro x mem
    have position : cell r.cur 3 ≠ 0 := by
      intro z
      have size := fold.size
      rw [z] at size
      have empty : items = [] := List.eq_nil_of_length_eq_zero size.symm
      rw [empty] at mem
      contradiction
    have after := step_order h position (fold.small position) next
    rcases fold.upto x mem with eq | less
    · rw [eq]; exact after
    · exact less.trans after
  have head := opened h (state := 53) compress
    (fields := [k 59, c 13, c 14, c 15, k 0, k 0, k 0, k 0]) rfl (by decide)
  have info := absorbed h (left := 53) (right := 45) (next := 61) compress (by decide)
  have state := absorbed h (left := 16) (right := 61) (next := 69) compress (by decide)
  refine ⟨?_, ?_, ?_, ?_, fun _ => next, ?_⟩
  · rw [valAddOne bound, fold.size, List.length_append]
    rfl
  · intro x mem
    rcases List.mem_append.mp mem with old | new
    · exact fold.opens x old
    · rw [List.mem_singleton.mp new]
      exact .step head (.step info .done)
  · rw [List.pairwise_append]
    refine ⟨fold.sorted, List.pairwise_singleton _ _, ?_⟩
    intro x mem y new
    rw [List.mem_singleton.mp new]
    exact order x mem
  · intro x mem
    rcases List.mem_append.mp mem with old | new
    · exact .inr (order x old)
    · rw [List.mem_singleton.mp new]
      exact .inl rfl
  · rw [List.map_append, ← List.cons_append]
    exact Literals.absorb_snoc fold.chain state

/-- Every requested state of the fold opens to an ordered list of members. -/
theorem fold_of_request (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) (get : Arrays.checkGet key = true)
    (compress : UnitCompressLogged log events) {q total position : F} {last : Coords} {state : Digest}
    (sent : ((138, message q total position last state), (1 : F)) ∈ events) :
    ∃ items, Fold log total position last state items := by
  generalize size : position.val = n
  induction n using Nat.strong_induction_on generalizing position last state with
  | ind n ih =>
  obtain ⟨p, listed, flow, r, uses⟩ :=
    provider_of_request batch (bus_checked checked (bus := 138) (ports := folds) (by simp [buses]))
      (by decide) sent
  obtain ⟨_, row⟩ := uses.row
  have text := uses.message
  simp only [folds, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl
  · have eq : rootGive.map (Swirl.total params r) =
        message (cell r.cur 1) (cell r.cur 2) 0 (0, 0, 0) (rowDigest r 10) := by
      simp only [rootGive, List.map_append, List.map_cons, List.map_nil, Swirl.total, digest_total, message]
    obtain ⟨_, rfl, rfl, rfl, rfl⟩ := message_inj (eq.symm.trans text)
    refine ⟨[], rfl, by simp, .nil, by simp, fun ne => (ne rfl).elim, ?_⟩
    exact .step (opened row.active (state := 10) compress
      (fields := [k 61, c 2, k 0, k 0, k 0, k 0, k 0, k 0]) rfl (by decide)) .done
  · exact (flow rfl).elim
  · exact (flow rfl).elim
  · have h : Active params events step r := row.active
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := message_inj ((step_message r params).2.symm.trans text)
    have bound : (cell r.cur 3).val < 2 ^ 28 :=
      h.bound (s := Nested.Header.splitAt 0 (c 3) 6) (by decide) h.live
    have request := h.request (bus := 138) (message := stepTake) (by decide)
    rw [(step_message r params).1] at request
    have less : (cell r.cur 3).val < n := by rw [← size, valAddOne bound]; omega
    obtain ⟨items, fold⟩ := ih _ less request rfl
    exact ⟨_, fold.step batch checked get compress h⟩

/-! ## From a member to the root -/

theorem given {m : Member} (h : Active params events m r) (gate : m.selector = 0) {bus : Nat}
    {message : List Swirl.Expr} (mem : give bus message ∈ m.reads) :
    ((bus, message.map (total params r)), (-1 : F)) ∈ events := by
  have live : cell r.cur 0 = 1 := gate ▸ h.live
  simpa only [emit, give, total, live] using h.send mem

/-- A provided state of the fold is part of the root of its rank. -/
theorem reach (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) (get : Arrays.checkGet key = true)
    (compress : UnitCompressLogged log events) {q total position : F} {last : Coords} {state : Digest}
    {items : List Item} (sent : ((138, message q total position last state), (-1 : F)) ∈ events)
    (fold : Fold log total position last state items) :
    ∃ j r, Row key params pvs traces events root j r ∧ cell r.cur 1 = q ∧
      ∃ last more, Fold log (cell r.cur 2) (cell r.cur 2) last (rowDigest r 18) (items ++ more) := by
  generalize size : total.val - position.val = n
  induction n using Nat.strong_induction_on generalizing position last state items with
  | ind n ih =>
  obtain ⟨p, listed, flow, r, uses⟩ :=
    consumer_of_provided batch (bus_checked checked (bus := 138) (ports := folds) (by simp [buses]))
      (by decide) (by decide) sent
  obtain ⟨j, row⟩ := uses.row
  have text := uses.message
  simp only [folds, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl
  · exact absurd flow (by decide)
  · have eq : rootTake.map (Swirl.total params r) = message (cell r.cur 1) (cell r.cur 2) (cell r.cur 2)
        (cell r.cur 26, cell r.cur 27, cell r.cur 28) (rowDigest r 18) := by
      simp only [rootTake, List.map_append, List.map_cons, List.map_nil, Swirl.total, digest_total, message]
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := message_inj (eq.symm.trans text)
    exact ⟨j, r, row, rfl, _, [], by rwa [List.append_nil]⟩
  · have h : Active params events step r := row.active
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := message_inj ((step_message r params).1.symm.trans text)
    have total28 : (cell r.cur 2).val < 2 ^ 28 :=
      h.bound (s := Nested.Header.splitAt 0 (c 2) 4) (by decide) h.live
    have bound : (cell r.cur 3).val < 2 ^ 28 :=
      h.bound (s := Nested.Header.splitAt 0 (c 3) 6) (by decide) h.live
    have rest := h.bound (s := Nested.Header.splitAt 0 ((k (-1) +ₑ c 2) +ₑ c 3 *ₑ k (-1)) 8)
      (by decide) h.live
    have less := (Range.lt28 bound total28 rest (by
      simp only [Nested.Header.splitAt, Swirl.total]; grind)).1
    have next := given h rfl (bus := 138) (message := stepGive) (by decide)
    rw [(step_message r params).2] at next
    obtain ⟨j', r', root, rank, last, more, whole⟩ :=
      ih _ (by rw [← size, valAddOne bound]; omega) next (fold.step batch checked get compress h) rfl
    exact ⟨j', r', root, rank, last, _, by rwa [List.append_assoc] at whole⟩
  · exact absurd flow (by decide)

open private admission_request_unique from Proof.K.Nested.Header.Anchor in
/-- One root for each rank. -/
theorem root_unique (batch : Batch key params pvs heights traces events)
    (header : Nested.Header.checkInventory key = true) {j j' : Nat} {r r' : Frame}
    (h : Row key params pvs traces events root j r) (h' : Row key params pvs traces events root j' r')
    (rank : cell r.cur 1 = cell r'.cur 1) (content : (key.circuit.airs[70]?).any (Nested.Header.contains root) = true) :
    r = r' := by
  have asks : ∀ {j r}, Row key params pvs traces events root j r →
      ∃ n, Nested.Header.Emits key params pvs traces ⟨70, j, n⟩ ((131, [cell r.cur 1]), 1) := by
    intro j r h
    obtain ⟨a, at_⟩ := h.place
    have at_ : Nested.Header.RowAt key pvs traces 70 j a r := at_
    rw [at_.1, Option.any_some] at content
    simp only [Nested.Header.contains, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at content
    obtain ⟨n, reg⟩ := List.getElem?_of_mem (content.1.2 (LevelNorm.need 0 131 [c 1]) (by decide))
    have live : cell r.cur 0 = 1 := h.active.live
    exact ⟨n, a, r, _, at_, reg, by simp only [emit, LevelNorm.need, List.map_cons, List.map_nil, total, live]⟩
  obtain ⟨n, ask⟩ := asks h
  obtain ⟨n', ask'⟩ := asks h'
  rw [← rank] at ask'
  have site := admission_request_unique batch header ask ask'
  have eq : j = j' := congrArg Nested.Header.Site.row site
  subst eq
  exact h.frame_eq h' rfl

end VLean.K.Slot.FamilyIds
