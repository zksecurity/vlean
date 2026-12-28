import Proof.K.Nested.Gates.Inventory
import Proof.K.Nested.Header

/-! The requests behind a published nested certificate.

`np-seal-certified` provides `NpCertified(block, first)` and reads the ten
records `NpOk(block, first, g)`. Every group has one row, so each record
returns the requests of its group. The header columns that a group row
copies are the columns of the header row of `Header.tables_of_read`. -/

set_option autoImplicit false
namespace VLean.K.Nested.Gates
open Swirl Expressions
open LevelNorm (Member need natural)
open Judgment.Normal (Active provider_of_request)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}

/-- A unit request. -/
abbrev Sent (events : List Event) (bus : Nat) (args : List F) : Prop := ((bus, args), (1 : F)) ∈ events

/-- The ten groups of `NpOk`. -/
def groups : List F := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]

/-- The certificate reads every group at its own key. -/
theorem groups_of_certified (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) {b f : F} (sent : Sent events 408 [b, f]) :
    ∀ g ∈ groups, Sent events 407 [b, f, g] := by
  obtain ⟨m, among, r, live, msg⟩ :=
    provider_of_request batch (checkedBus checked (bus := 408) (rows := bus408) (by simp [buses])) (by decide) sent
  cases List.mem_singleton.mp among
  change [_, _] = _ at msg
  simp only [total, List.cons.injEq, and_true] at msg
  obtain ⟨rfl, rfl⟩ := msg
  intro g mem
  exact live.request (bus := 407) (message := [c 56, c 63, k g])
    (List.mem_cons_of_mem _ (List.mem_map_of_mem (f := fun g => need 45 407 [c 56, c 63, k g]) mem))

/-- The scalar header that a group row reads. -/
def Scalars (events : List Event) (r : Frame) : Prop := Sent events 222 (okColumns.map (cell r.cur))

/-- What each group row requests, in the columns of that row. -/
theorem requests_of_group (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) {b f g : F} (sent : Sent events 407 [b, f, g]) :
    ∃ r, cell r.cur 56 = b ∧ cell r.cur 63 = f ∧
      ((g = 0 ∧ Scalars events r) ∨
        (g = 1 ∧ Scalars events r ∧ Sent events 414 [b, f, cell r.cur 69]) ∨
        (g = 2 ∧ Scalars events r ∧ Sent events 415 [b, f, cell r.cur 69, 0] ∧
          Sent events 406 [b, f, 0, 0, cell r.cur 108]) ∨
        (g = 3 ∧ Sent events 349 [b, f]) ∨
        (g = 4 ∧ Scalars events r ∧ Sent events 300 [b, f] ∧ Sent events 416 [b, f, cell r.cur 78]) ∨
        (g = 5 ∧ Sent events 371 [b, f]) ∨
        (g = 6 ∧ Sent events 384 [b, f]) ∨
        (g = 7 ∧ Sent events 400 [b, f]) ∨
        (g = 8 ∧ Scalars events r ∧ Sent events 394 [b, f, cell r.cur 87, 0]) ∨
        (g = 9 ∧ Scalars events r ∧ Sent events 417 [b, f, cell r.cur 75])) := by
  obtain ⟨m, among, r, live, msg⟩ :=
    provider_of_request batch (checkedBus checked (bus := 407) (rows := bus407) (by simp [buses])) (by decide) sent
  simp only [bus407, List.mem_cons, List.not_mem_nil, or_false] at among
  refine ⟨r, ?_⟩
  rcases among with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    change [_, _, _] = _ at msg
    simp only [total, List.cons.injEq, and_true] at msg
    obtain ⟨rfl, rfl, rfl⟩ := msg
    refine ⟨rfl, rfl, ?_⟩
  · exact .inl ⟨rfl, live.request (bus := 222) (message := okColumns.map c) (by decide)⟩
  · exact .inr <| .inl ⟨rfl, live.request (bus := 222) (message := okColumns.map c) (by decide),
      live.request (bus := 414) (message := [c 56, c 63, c 69]) (by decide)⟩
  · exact .inr <| .inr <| .inl ⟨rfl, live.request (bus := 222) (message := okColumns.map c) (by decide),
      live.request (bus := 415) (message := [c 56, c 63, c 69, k 0]) (by decide),
      live.request (bus := 406) (message := [c 56, c 63, k 0, k 0, c 108]) (by decide)⟩
  · exact .inr <| .inr <| .inr <| .inl ⟨rfl, live.request (bus := 349) (message := [c 56, c 63]) (by decide)⟩
  · exact .inr <| .inr <| .inr <| .inr <| .inl ⟨rfl,
      live.request (bus := 222) (message := okColumns.map c) (by decide),
      live.request (bus := 300) (message := [c 56, c 63]) (by decide),
      live.request (bus := 416) (message := [c 56, c 63, c 78]) (by decide)⟩
  · exact .inr <| .inr <| .inr <| .inr <| .inr <| .inl ⟨rfl,
      live.request (bus := 371) (message := [c 56, c 63]) (by decide)⟩
  · exact .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl ⟨rfl,
      live.request (bus := 384) (message := [c 56, c 63]) (by decide)⟩
  · exact .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl ⟨rfl,
      live.request (bus := 400) (message := [c 56, c 63]) (by decide)⟩
  · exact .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl ⟨rfl,
      live.request (bus := 222) (message := okColumns.map c) (by decide),
      live.request (bus := 394) (message := [c 56, c 63, c 87, k 0]) (by decide)⟩
  · exact .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr ⟨rfl,
      live.request (bus := 222) (message := okColumns.map c) (by decide),
      live.request (bus := 417) (message := [c 56, c 63, c 75]) (by decide)⟩

/-- The gate premises of a certificate at the header row `r`. The columns are
`k` 99, `nRecs` 124, `nAux` 112, `nCls` 115 and `recursive` 186. -/
structure Released (events : List Event) (r : Frame) : Prop where
  members : Sent events 414 [cell r.cur 56, cell r.cur 80, cell r.cur 99]
  ctors : Sent events 415 [cell r.cur 56, cell r.cur 80, cell r.cur 99, 0]
  flag : Sent events 406 [cell r.cur 56, cell r.cur 80, 0, 0, cell r.cur 186]
  classes : Sent events 349 [cell r.cur 56, cell r.cur 80]
  root : Sent events 300 [cell r.cur 56, cell r.cur 80]
  seeds : Sent events 416 [cell r.cur 56, cell r.cur 80, cell r.cur 115]
  gen : Sent events 371 [cell r.cur 56, cell r.cur 80]
  recs : Sent events 384 [cell r.cur 56, cell r.cur 80]
  tables : Sent events 400 [cell r.cur 56, cell r.cur 80]
  iota : Sent events 394 [cell r.cur 56, cell r.cur 80, cell r.cur 124, 0]
  aux : Sent events 417 [cell r.cur 56, cell r.cur 80, cell r.cur 112]

/-- The counts that a group row reads are the counts of the header row. -/
private theorem scalars_eq (batch : Batch key params pvs heights traces events)
    (header : Header.checkInventory key = true) {j : Nat} {r r' : Frame}
    (row : Header.Row key params pvs traces events Header.hdr j r) (read : Scalars events r')
    (first : cell r'.cur 63 = cell r.cur 80) :
    cell r'.cur 69 = cell r.cur 99 ∧ cell r'.cur 87 = cell r.cur 124 ∧ cell r'.cur 75 = cell r.cur 112 ∧
      cell r'.cur 78 = cell r.cur 115 ∧ cell r'.cur 108 = cell r.cur 186 := by
  have same := Header.header_read batch header row (b := cell r'.cur 56) read first
  simp only [Header.hdr, Header.member, List.map_cons, List.map_nil, total, List.cons.injEq] at same
  obtain ⟨_, _, _, _, _, _, h69, h87, h75, _, h78, _, _, _, _, _, _, h108, _⟩ := same
  exact ⟨h69, h87, h75, h78, h108⟩

/-- A certificate at the key of a header row releases every gate at the
counts of this row. -/
theorem released_of_certified (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) (header : Header.checkInventory key = true) {j : Nat} {r : Frame}
    (row : Header.Row key params pvs traces events Header.hdr j r)
    (sent : Sent events 408 [cell r.cur 56, cell r.cur 80]) : Released events r := by
  have all := groups_of_certified batch checked sent
  have at_ (g : F) (mem : g ∈ groups) := requests_of_group batch checked (all g mem)
  have one := at_ 1 (by decide)
  have two := at_ 2 (by decide)
  have three := at_ 3 (by decide)
  have four := at_ 4 (by decide)
  have five := at_ 5 (by decide)
  have six := at_ 6 (by decide)
  have seven := at_ 7 (by decide)
  have eight := at_ 8 (by decide)
  have nine := at_ 9 (by decide)
  simp (decide := true) only [false_and, true_and, false_or, or_false] at one two three four five six seven eight nine
  obtain ⟨r1, _, f1, s1, members⟩ := one
  obtain ⟨r2, _, f2, s2, ctors, flag⟩ := two
  obtain ⟨_, _, _, classes⟩ := three
  obtain ⟨r4, _, f4, s4, root, seeds⟩ := four
  obtain ⟨_, _, _, gen⟩ := five
  obtain ⟨_, _, _, recs⟩ := six
  obtain ⟨_, _, _, tables⟩ := seven
  obtain ⟨r8, _, f8, s8, iota⟩ := eight
  obtain ⟨r9, _, f9, s9, aux⟩ := nine
  have e1 := scalars_eq batch header row s1 f1
  have e2 := scalars_eq batch header row s2 f2
  have e4 := scalars_eq batch header row s4 f4
  have e8 := scalars_eq batch header row s8 f8
  have e9 := scalars_eq batch header row s9 f9
  rw [e1.1] at members
  rw [e2.1] at ctors
  rw [e2.2.2.2.2] at flag
  rw [e4.2.2.2.1] at seeds
  rw [e8.2.1] at iota
  rw [e9.2.2.1] at aux
  exact ⟨members, ctors, flag, classes, root, seeds, gen, recs, tables, iota, aux⟩

/-- **The certificate row.** A unit `NpCertified` request has one header row
at its key, one pair of tables for it, and every gate premise at the counts
of this row. -/
theorem gates_of_certified (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) (header : Header.checkInventory key = true) {b f : F}
    (sent : Sent events 408 [b, f]) :
    ∃ j r T, Header.Row key params pvs traces events Header.hdr j r ∧ cell r.cur 56 = b ∧ cell r.cur 80 = f ∧
      Header.Recovers key params pvs traces events r T ∧ (∀ g ∈ groups, Sent events 407 [b, f, g]) ∧
      Released events r := by
  have all := groups_of_certified batch checked sent
  have zero := requests_of_group batch checked (all 0 (by decide))
  simp (decide := true) only [false_and, true_and, or_false] at zero
  obtain ⟨r', rfl, rfl, read⟩ := zero
  obtain ⟨j, r, T, row, hb, hf, tables, _⟩ := Header.tables_of_read batch header
    (b := cell r'.cur 56) (f := cell r'.cur 63) (rest := (okColumns.drop 2).map (cell r'.cur)) read
  exact ⟨j, r, T, row, hb, hf, tables, all,
    released_of_certified batch checked header row (by rw [hb, hf]; exact sent)⟩

end VLean.K.Nested.Gates
