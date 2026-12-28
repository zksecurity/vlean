import Proof.K.History.Evidence.DirectFields.Loop
import Proof.K.Family.RecFields
import Proof.EndToEnd.Readback.Recursors.Direct

/-! The header row of a decoded direct block, as the row that declares its former
and its recursor. A decoded block does not record this row, and its K flag and
its recursion flag come from a request of some header row at the same key. Every
header row at this key has the counts and the flags of the block: the
constructor array is in the key, and the loop at the whole array determines
which constructors are recursive. -/

set_option autoImplicit false
namespace VLean.K.History.Direct
open Swirl J0 Expressions
open Judgment.Normal (Active)
open Nested.Header (RowAt)
open Family.DirectBatch (DirectBlock)
open Family.Constructors (Item)
open Family.Direct (Kind)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

variable {key : OracleCircuit} {params : Array F} {log : Log} {b : Batch key params log}
  {ids : Assignment} {K : Family.Constructors.Key} {last first : F}

/-- Row `j` of AIR 213 is a header row of the block. -/
structure HeadRow (x : DirectBlock b ids K last first) (t : Kind) (j : Nat) (a : Air) (r : Frame) : Prop where
  place : RowAt key b.w.publicValues b.w.traces 213 j a r
  live : cell r.cur t.selector = 1
  former : cell r.cur 8 = K.former
  recursor : cell r.cur 48 = K.recursor
  count : (cell r.cur 36).val = x.items.length
  recursive : (cell r.cur (204 + t.early)).val = (x.items.any (·.recursive)).toNat
  isK : (total params r t.kFlag).val = (x.kFlag == 1).toNat
  supplied : ∀ y ∈ x.items, ∃ z, Supplied key params b.events z ∧
    (b.localReader ids).slot z.slot = (b.localReader ids).slot y.slot ∧ z.fields = y.fields

section
variable (layout : Layout key) (setup : Setup params log) (checks : Checks key)
include layout setup checks

/-- **The header row.** Every direct block has a header row with its counts and
its flags, and every constructor of the block has a row that declares it. -/
theorem head_row (x : DirectBlock b ids K last first) : ∃ t j a r, HeadRow x t j a r := by
  have set := checks.direct.setting layout setup b ids
  obtain ⟨rest, sent⟩ := EndToEnd.Recursors.Direct.header_requested layout setup checks x
  have routes := Family.Constructors.bus_of_inventory set.checked (bus := 52)
    (members := Family.Constructors.blockMembers) (by simp [Family.Constructors.buses])
  obtain ⟨m, among, j, a, r, place, on_, message⟩ := Family.Decoded.place_of_request b.evaluated
    routes (by decide) sent
  have live := active_of_place b.evaluated routes among place on_
  have closing := x.decoded.closing.choose_spec.isK
  have flagged := x.decoded.flag
  have large := x.decoded.header.elimination
  -- The loop at the whole array has the items of the block.
  have finish {isK rules result flag : F} {chain : List F}
      (loop : ((51, K.fields ++ [isK, K.ctors, rules, result, flag] ++ chain), (1 : F)) ∈ b.events) :
      flag = x.flag ∧ ∀ y ∈ x.items, ∃ z, Supplied key params b.events z ∧
        (b.localReader ids).slot z.slot = (b.localReader ids).slot y.slot ∧ z.fields = y.fields := by
    obtain ⟨rows, found⟩ := loop_rows set x.decoded.header loop
    have same := items_agree x.decoded.whole rfl found
    have flags := congrArg (List.any · (·.2.2)) same
    simp only [List.any_map, Function.comp_def] at flags
    refine ⟨by rw [found.flag, flagged, flags], fun y mem => ?_⟩
    obtain ⟨z, inside, eq⟩ := List.mem_map.mp (same ▸ List.mem_map_of_mem mem)
    simp only [Prod.mk.injEq] at eq
    exact ⟨z, found.supplied z inside, eq.1, eq.2.1⟩
  have bit : x.flag.val = (x.items.any (·.recursive)).toNat := by
    rw [flagged]
    cases x.items.any (·.recursive) <;> rfl
  have entries : (Arrays.readArray (b.localReader ids) b.w.traces K.ctors).length = x.items.length := by
    simp [x.decoded.whole.entries]
  rw [entries] at large
  obtain ⟨former, recursor, ctors, plain, head, major, prop⟩ := K
  simp only [Family.Constructors.blockMembers, List.mem_cons, List.not_mem_nil, or_false] at among
  rcases among with rfl | rfl <;>
    simp only [Family.Constructors.admDirect, Family.Constructors.admProp, List.map_cons, total,
      Family.Constructors.Key.fields, List.cons_append, List.nil_append, List.cons.injEq] at message <;>
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, _⟩ := message
  · have array := Family.Constructors.list_of_live set.store live (id := 32) (start := 33) (by decide)
    obtain ⟨flag, supplied⟩ := finish (live.request (bus := 51) (message := [c 8, c 48, c 32, c 42, c 72, c 121,
      k 0, k 0, c 32, c 90, c 171, c 204, c 205, c 206, c 207, c 208, c 209, c 210, c 211, c 212, c 213,
      c 214, c 215, c 216, c 217, c 218, c 219, c 220]) (by decide))
    have count : (cell r.cur 36).val = x.items.length := array.1.symm.trans entries
    refine ⟨.positive, j, a, r, place, on_, rfl, rfl, count,
      (congrArg Fin.val flag).trans bit, ?_, supplied⟩
    rcases closing with ⟨_, prop, _⟩ | ⟨off, _⟩
    · exact absurd (show (0 : F) = 1 from prop) (by decide)
    · rw [off]; rfl
  · have array := Family.Constructors.list_of_live set.store live (id := 32) (start := 33) (by decide)
    obtain ⟨flag, supplied⟩ := finish (live.request (bus := 51) (message := [c 8, c 48, c 32, c 42, c 72, c 123,
      k 1, c 207, c 32, c 90, c 173, c 206, c 208, c 209, c 210, c 211, c 212, c 213, c 214, c 215, c 216,
      c 217, c 218, c 219, c 220, c 221, c 222, c 223]) (by decide))
    have count : (cell r.cur 36).val = x.items.length := array.1.symm.trans entries
    refine ⟨.prop, j, a, r, place, on_, rfl, rfl, count,
      (congrArg Fin.val flag).trans bit, ?_, supplied⟩
    -- The row computes the K flag from the number of constructors and the recursion flag.
    have test := live.test (value := k (-1) +ₑ c 36) (bit := 104) (inverse := 105) (by decide)
    have isK := live.poly (e := c 104 *ₑ (k 1 +ₑ (c 206 *ₑ k (-1))) -ₑ c 207) (by decide)
    change cell r.cur 206 = x.flag at flag
    simp only [total, flag] at isK
    change (cell r.cur 207).val = _
    obtain ⟨_, _, large⟩ := large.resolve_left fun h =>
      absurd (show (1 : F) = 0 from h.1) (by decide)
    have single : total params r (k (-1) +ₑ c 36) = 0 ↔ x.large = true := by
      change -1 + cell r.cur 36 = 0 ↔ _
      rw [large, beq_iff_eq, ← count]
      constructor
      · intro zero
        rw [show cell r.cur 36 = 1 by grind]
        rfl
      · intro one
        rw [show cell r.cur 36 = 1 from Fin.ext one]
        decide
    rcases closing with ⟨on, _, wide, off⟩ | ⟨off, reason⟩
    · rw [ite_eq_left (single.mpr wide)] at test
      rw [show cell r.cur 207 = 1 by rw [test, off] at isK; grind, on]
      rfl
    · have zero : cell r.cur 207 = 0 := by
        rcases reason with prop | narrow | loops
        · exact absurd (show (1 : F) = 0 from prop) (by decide)
        · rw [ite_eq_right (fun h => by rw [single.mp h] at narrow; cases narrow)] at test
          rw [test] at isK
          grind
        · rw [loops] at isK
          grind
      rw [zero, off]
      rfl

end
end VLean.K.History.Direct
