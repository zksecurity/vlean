import Proof.K.Family.Assembly.Rows

/-! The numeric columns of a sealed block. The columns that a member row and a
constructor row provide on the data buses hold the counts of the decoded block:
its parameters, the indices and constructors of a member, the fields of a
constructor, the recursive flag, the motives and the minor premises. The proof
reads the stored arrays and the context of the seal. It does not look at the
multiplicity of a data message. -/

set_option autoImplicit false
namespace VLean.K.History.StagedFields
open Swirl Expressions
open Family
open Family.Seal (Row Rows valuesAt memberContext sealContext)
open Judgment.Normal (Active record)

local notation "c" => Swirl.Expr.cur

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {labels : Nat → ConLeche.Name} {r : Frame} {es : List Seal.Entry} {e : Seal.Entry}
  {i j : Nat}

/-- The length column of an array record is the length of the decoded array. -/
theorem array_length (batch : Batch key params pvs heights traces events)
    (arrays : Arrays.checkInventory key = true) {m : LevelNorm.Member} {f : Frame}
    (live : Active params events m f) {start : Nat} (mem : record m.selector 5 start 7 ∈ m.reads) :
    (Arrays.readArray d traces (cell f.cur start)).length = (cell f.cur (start + 4)).val := by
  have view := Arrays.view (b := .expr) (id := cell f.cur start) (len := cell f.cur (start + 4)) batch arrays
    (live.record mem)
  simpa [Arrays.readArray] using view.length

/-- The recursive flag 434 of a member row is the flag 120 of its seal. The
member row requests its context with this flag, and one seal has the rank. -/
theorem recursive_flag (batch : Batch key params pvs heights traces events)
    (checked : Seal.checkInventory key = true) (row : Row key params pvs traces events Seal.group j r)
    {n : Nat} {m : Frame} (own : Row key params pvs traces events Seal.member n m)
    (rank : cell m.cur 372 = cell r.cur 90) : cell m.cur 434 = cell r.cur 120 := by
  have sent := own.active.request (bus := 72) (message := memberContext.map c ++ [c 434]) (by decide)
  obtain ⟨g, among, _, s, found, msg⟩ :=
    Seal.row_of_request batch checked (members := [Seal.group]) (by simp [Seal.buses]) (by decide) sent
  obtain rfl := List.mem_singleton.mp among
  have at_ (n : Nat) := congrArg (fun l : List F => l[n]?) msg
  have same : cell s.cur 90 = cell m.cur 372 := Option.some.inj (at_ 12)
  obtain ⟨-, rfl⟩ := Seal.seal_unique batch checked found row (same.trans rank)
  exact (Option.some.inj (at_ 22)).symm

/-- The number of constructors of the decoded block. -/
theorem constructors_length : (Decoded.block d traces labels r es).constructors.length =
    (Seal.allCtors es).length := by
  have go : ∀ (l : List Core.Families.Member) (n : Nat),
      ((l.zipIdx n).map fun x => x.1.ctors.length).sum = (l.map fun m => m.ctors.length).sum := by
    intro l
    induction l with
    | nil => simp
    | cons m l ih => intro n; simp [ih]
  rw [Core.Families.Block.constructors, List.length_flatMap, Seal.allCtors, List.length_flatMap]
  simp only [List.length_map, List.length_zipIdx]
  rw [go]
  simp [Decoded.block, Decoded.member, Function.comp_def]

/-- The columns of a member row with the counts of the decoded block `b` and
its member `m`. -/
structure MemberColumns (b : Core.Families.Block) (m : Core.Families.Member) (f : Frame) : Prop where
  numParams : (cell f.cur 223).val = b.numParams
  numIndices : (cell f.cur 114).val = m.numIndices
  ctors : (cell f.cur 66).val = m.ctors.length
  recursive : (cell f.cur 434).val = b.recursive.toNat
  motives : (cell f.cur 26).val = b.members.length
  minors : (cell f.cur 163).val = b.constructors.length
  isK : (cell f.cur 86).val = m.isK.toNat

private theorem bit_val {x : F} (h : x = 0 ∨ x = 1) : x.val = (decide (x = 1)).toNat := by
  rcases h with rfl | rfl <;> decide

section Block
variable (batch : Batch key params pvs heights traces events) (arrays : Arrays.checkInventory key = true)
  (sealed : Seal.Block key params pvs d traces events r es)
include batch arrays sealed

theorem member_columns (checked : Seal.checkInventory key = true) (members : Member.checkInventory key = true)
    (row : Row key params pvs traces events Seal.group j r) (at_ : es[i]? = some e) :
    MemberColumns (Decoded.block d traces labels r es) (Decoded.member d traces labels e) e.row.2 := by
  have own := (sealed.rows.entry at_).1
  have same := Decoded.shared_at sealed.rows at_
  have mem := List.mem_of_getElem? at_
  have live := Decoded.active members batch own
  have flag := row.active.poly (e := .mul (c 120) (.add (.lit (-1)) (c 120))) (by decide)
  simp only [total] at flag
  have flag : cell r.cur 120 = 0 ∨ cell r.cur 120 = 1 :=
    ((babyBear_mul_eq_zero _ _).mp flag).imp_right fun h => by grind
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← array_length (d := d) batch arrays live (start := 219) (by decide), same.params]
    rfl
  · exact (array_length (d := d) batch arrays live (start := 110) (by decide)).symm
  · rw [← (sealed.rows.constructors e mem).length]
    exact (List.length_map _).symm
  · rw [recursive_flag batch checked row own same.rank]
    exact bit_val flag
  · rw [← array_length (d := d) batch arrays own.active (start := 22) (by decide), same.types,
      sealed.lists.former_terms]
    simp [Decoded.block]
  · rw [← array_length (d := d) batch arrays own.active (start := 159) (by decide), same.minors,
      array_length batch arrays row.active (start := 39) (by decide), constructors_length]
    exact sealed.flags.minors.symm
  · exact bit_val (sealed.placed e mem).facts.isK_bit

/-- The parameter count of a constructor row is the count of the block. Its
field count 117 is the field count of the decoded constructor. -/
theorem ctor_params (constructors : Constructor.checkInventory key = true) (at_ : es[i]? = some e)
    {n : Nat} {x : Nat × Frame} (listed : e.ctors[n]? = some x) :
    (cell x.2.cur 283).val = (Decoded.block d traces labels r es).numParams := by
  obtain ⟨own, _, same⟩ := (sealed.rows.constructors e (List.mem_of_getElem? at_)).row listed
  have live := Assembly.active_ctor constructors batch own
  rw [← array_length (d := d) batch arrays live (start := 279) (by decide),
    (Assembly.rowContext sealed.rows at_ same).params]
  rfl

end Block
end VLean.K.History.StagedFields
