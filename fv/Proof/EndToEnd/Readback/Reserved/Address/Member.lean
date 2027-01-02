import Proof.J0.AddressHeader
import Proof.EndToEnd.Readback.Reserved.Address.Name
import Proof.EndToEnd.Readback.Pins.Address

/-! A member address selects the first item of its family interface with the
same role and indices. The rows below open the items up to that match. -/
set_option autoImplicit false
set_option maxRecDepth 3000
namespace VLean.EndToEnd.ReservedNames
open Swirl K J0 Encoder
open K.Expressions (blocks)
variable {arena : Nat → Vector F 8} {params : Array F} {log : J0.Log}
  (replay : ExportCore.SetupReplay arena params log) (good : ¬J0.Bad log)
local notation "d" n => Vector.toList (arena n)

/-- The name read at an address that does not open to a recursor. -/
def Reads (log : J0.Log) (x : J0.Digest) (name : ConLeche.Name) : Prop :=
  addressName log x = name ∧ ((blocks log x).headD []).take 6 ≠ address![54, 2]

def Selects (log : J0.Log) (fields : J0.Digest) (items : List J0.Digest) (x : J0.Digest) : Prop :=
  items.find? (fun y => ((blocks log y).headD []).tail == fields) = some x

omit arena in
theorem here {fields x : J0.Digest} {tag : F} {items tail : List J0.Digest}
    (opened : blocks log x = (tag :: fields) :: tail) : Selects log fields (x :: items) x := by
  rw [Selects, List.find?_cons, opened]
  simp

omit arena in
theorem skip {fields other x y : J0.Digest} {tag : F} {items tail : List J0.Digest}
    (opened : blocks log x = (tag :: other) :: tail) (ne : other ≠ fields)
    (rest : Selects log fields items y) : Selects log fields (x :: items) y := by
  have differs : (other == fields) = false := beq_eq_false_iff_ne.mpr ne
  rw [Selects, List.find?_cons, opened]
  change (match other == fields with | true => some x | false => _) = _
  rw [differs]
  exact rest

omit arena in
theorem member {x block sort root item info parent : J0.Digest} {role i j : F}
    {head rootHead itemHead infoHead : J0.Digest} {tail blockTail items itemTail infoTail : List J0.Digest}
    {name : ConLeche.Name}
    (address : blocks log x = address![54, role, i, j] :: block :: tail) (kind : role ≠ 2)
    (family : blocks log block = head :: sort :: root :: blockTail)
    (table : blocks log root = rootHead :: items)
    (selected : Selects log [role, i, j, 0, 0, 0, 0] items item)
    (entry : blocks log item = itemHead :: info :: itemTail)
    (record : blocks log info = infoHead :: parent :: infoTail)
    (named : ReadsName log parent name) : Reads log x name := by
  refine ⟨?_, ?_⟩
  · rw [addressName, address]
    change memberName log [role, i, j, 0, 0, 0, 0] block = _
    rw [memberName, family]
    change nameAt log ((blocks log ((blocks log (((blocks log root).tail.find?
      (fun y => ((blocks log y).headD []).tail == [role, i, j, 0, 0, 0, 0])).getD []))[1]?.getD []))[1]?.getD []) = _
    rw [table]
    change nameAt log ((blocks log ((blocks log ((items.find?
      (fun y => ((blocks log y).headD []).tail == [role, i, j, 0, 0, 0, 0])).getD []))[1]?.getD []))[1]?.getD []) = _
    rw [selected]
    change nameAt log ((blocks log ((blocks log item)[1]?.getD []))[1]?.getD []) = _
    rw [entry]
    change nameAt log ((blocks log info)[1]?.getD []) = _
    rw [record]
    exact named.eq
  · rw [address]
    simpa using kind

omit arena in
theorem point {x parent : J0.Digest} {tag version : F} {rest : J0.Digest} {tail : List J0.Digest}
    {name : ConLeche.Name} (address : blocks log x = (tag :: version :: rest) :: parent :: tail)
    (kind : tag ∈ [48, 49, 50]) (named : ReadsName log parent name) : Reads log x name := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at kind
  refine ⟨?_, ?_⟩
  · rw [addressName, address]
    rcases kind with rfl | rfl | rfl <;> exact named.eq
  · rw [address]
    rcases kind with rfl | rfl | rfl <;> simp

include replay good

private theorem path838 : blocks log (d 838) =
    [address![54, 0, 0, 0], (d 837)] :=
  read_path replay good 838 [15, 837] (by decide)

private theorem path837 : blocks log (d 837) =
    [[58, 0, 0, 0, 0, 0, 0, 0], (d 722), (d 836)] :=
  Pins.read_path replay good 837 [18, 722, 836] (by decide)

private theorem path836 : blocks log (d 836) =
    [[61, 4, 0, 0, 0, 0, 0, 0], (d 727), (d 736), (d 747), (d 835)] :=
  Pins.read_path replay good 836 [40, 727, 736, 747, 835] (by decide)

private theorem path727 : blocks log (d 727) =
    [[59, 0, 0, 0, 0, 0, 0, 0], (d 726)] :=
  Pins.read_path replay good 727 [41, 726] (by decide)

private theorem path726 : blocks log (d 726) =
    [[68, 1, 1, 0, 2, 1, 0, 0], (d 700), (d 695)] :=
  read_path replay good 726 [77, 700, 695] (by decide)

theorem address838 : Reads log (d 838) (.str .anonymous "List") :=
  member (path838 replay good) (by decide)
    (path837 replay good) (path836 replay good)
    (here (path727 replay good))
    (path727 replay good) (path726 replay good) (Pins.name700 replay good)

private theorem path2592 : blocks log (d 2592) =
    [address![54, 0, 0, 0], (d 2591)] :=
  read_path replay good 2592 [15, 2591] (by decide)

private theorem path2591 : blocks log (d 2591) =
    [[58, 0, 0, 0, 0, 0, 0, 0], (d 2564), (d 2590)] :=
  read_path replay good 2591 [18, 2564, 2590] (by decide)

private theorem path2590 : blocks log (d 2590) =
    [[61, 3, 0, 0, 0, 0, 0, 0], (d 2568), (d 2573), (d 2589)] :=
  read_path replay good 2590 [86, 2568, 2573, 2589] (by decide)

private theorem path2568 : blocks log (d 2568) =
    [[59, 0, 0, 0, 0, 0, 0, 0], (d 2567)] :=
  read_path replay good 2568 [41, 2567] (by decide)

private theorem path2567 : blocks log (d 2567) =
    [[68, 0, 0, 0, 1, 0, 0, 0], (d 682), (d 500)] :=
  read_path replay good 2567 [171, 682, 500] (by decide)

theorem address2592 : Reads log (d 2592) (.str .anonymous "ByteArray") :=
  member (path2592 replay good) (by decide)
    (path2591 replay good) (path2590 replay good)
    (here (path2568 replay good))
    (path2568 replay good) (path2567 replay good) (name682 replay good)

private theorem path2657 : blocks log (d 2657) =
    [address![54, 0, 0, 0], (d 2656)] :=
  read_path replay good 2657 [15, 2656] (by decide)

private theorem path2656 : blocks log (d 2656) =
    [[58, 0, 0, 0, 0, 0, 0, 0], (d 2629), (d 2655)] :=
  read_path replay good 2656 [18, 2629, 2655] (by decide)

private theorem path2655 : blocks log (d 2655) =
    [[61, 3, 0, 0, 0, 0, 0, 0], (d 2633), (d 2638), (d 2654)] :=
  read_path replay good 2655 [86, 2633, 2638, 2654] (by decide)

private theorem path2633 : blocks log (d 2633) =
    [[59, 0, 0, 0, 0, 0, 0, 0], (d 2632)] :=
  read_path replay good 2633 [41, 2632] (by decide)

private theorem path2632 : blocks log (d 2632) =
    [[68, 0, 0, 0, 1, 0, 0, 0], (d 2614), (d 500)] :=
  read_path replay good 2632 [171, 2614, 500] (by decide)

theorem address2657 : Reads log (d 2657) (.str .anonymous "UInt32") :=
  member (path2657 replay good) (by decide)
    (path2656 replay good) (path2655 replay good)
    (here (path2633 replay good))
    (path2633 replay good) (path2632 replay good) (name2614 replay good)

private theorem path2845 : blocks log (d 2845) =
    [address![54, 0, 0, 0], (d 2844)] :=
  read_path replay good 2845 [15, 2844] (by decide)

private theorem path2844 : blocks log (d 2844) =
    [[58, 0, 0, 0, 0, 0, 0, 0], (d 2794), (d 2843)] :=
  read_path replay good 2844 [18, 2794, 2843] (by decide)

private theorem path2843 : blocks log (d 2843) =
    [[61, 3, 0, 0, 0, 0, 0, 0], (d 2799), (d 2809), (d 2842)] :=
  read_path replay good 2843 [86, 2799, 2809, 2842] (by decide)

private theorem path2799 : blocks log (d 2799) =
    [[59, 0, 0, 0, 0, 0, 0, 0], (d 2798)] :=
  read_path replay good 2799 [41, 2798] (by decide)

private theorem path2798 : blocks log (d 2798) =
    [[68, 0, 2, 0, 1, 0, 0, 0], (d 2781), (d 2678)] :=
  read_path replay good 2798 [190, 2781, 2678] (by decide)

theorem address2845 : Reads log (d 2845) (.str .anonymous "And") :=
  member (path2845 replay good) (by decide)
    (path2844 replay good) (path2843 replay good)
    (here (path2799 replay good))
    (path2799 replay good) (path2798 replay good) (name2781 replay good)

private theorem path4387 : blocks log (d 4387) =
    [address![54, 0, 0, 0], (d 668)] :=
  read_path replay good 4387 [15, 668] (by decide)

private theorem path668 : blocks log (d 668) =
    [[58, 0, 0, 0, 0, 0, 0, 0], (d 631), (d 667)] :=
  Pins.read_path replay good 668 [18, 631, 667] (by decide)

private theorem path667 : blocks log (d 667) =
    [[61, 4, 0, 0, 0, 0, 0, 0], (d 636), (d 640), (d 644), (d 666)] :=
  Pins.read_path replay good 667 [40, 636, 640, 644, 666] (by decide)

private theorem path636 : blocks log (d 636) =
    [[59, 0, 0, 0, 0, 0, 0, 0], (d 635)] :=
  Pins.read_path replay good 636 [41, 635] (by decide)

private theorem path635 : blocks log (d 635) =
    [[68, 0, 0, 0, 2, 0, 0, 0], (d 621), (d 500)] :=
  read_path replay good 635 [64, 621, 500] (by decide)

theorem address4387 : Reads log (d 4387) (.str .anonymous "Bool") :=
  member (path4387 replay good) (by decide)
    (path668 replay good) (path667 replay good)
    (here (path636 replay good))
    (path636 replay good) (path635 replay good) (Pins.name621 replay good)

private theorem path5253 : blocks log (d 5253) =
    [address![54, 1, 0, 0], (d 3071)] :=
  read_path replay good 5253 [59, 3071] (by decide)

private theorem path3071 : blocks log (d 3071) =
    [[58, 0, 0, 0, 0, 0, 0, 0], (d 3016), (d 3070)] :=
  Pins.read_path replay good 3071 [18, 3016, 3070] (by decide)

private theorem path3070 : blocks log (d 3070) =
    [[61, 3, 0, 0, 0, 0, 0, 0], (d 3021), (d 3032), (d 3069)] :=
  Pins.read_path replay good 3070 [86, 3021, 3032, 3069] (by decide)

private theorem path3021 : blocks log (d 3021) =
    [[59, 0, 0, 0, 0, 0, 0, 0], (d 3020)] :=
  Pins.read_path replay good 3021 [41, 3020] (by decide)

private theorem path3032 : blocks log (d 3032) =
    [[59, 1, 0, 0, 0, 0, 0, 0], (d 3031)] :=
  read_path replay good 3032 [43, 3031] (by decide)

private theorem path3031 : blocks log (d 3031) =
    [[69, 1, 2, 0, 0, 0, 0, 0], (d 3007), (d 3030)] :=
  read_path replay good 3031 [202, 3007, 3030] (by decide)

theorem address5253 : Reads log (d 5253) (.str (.str .anonymous "Eq") "refl") :=
  member (path5253 replay good) (by decide)
    (path3071 replay good) (path3070 replay good)
    (skip (path3021 replay good) (by decide)
      (here (path3032 replay good)))
    (path3032 replay good) (path3031 replay good) (name3007 replay good)

private theorem path6991 : blocks log (d 6991) =
    [address![54, 0, 0, 0], (d 6990)] :=
  read_path replay good 6991 [15, 6990] (by decide)

private theorem path6990 : blocks log (d 6990) =
    [[58, 0, 0, 0, 0, 0, 0, 0], (d 6946), (d 6989)] :=
  read_path replay good 6990 [18, 6946, 6989] (by decide)

private theorem path6989 : blocks log (d 6989) =
    [[61, 3, 0, 0, 0, 0, 0, 0], (d 6950), (d 6957), (d 6988)] :=
  read_path replay good 6989 [86, 6950, 6957, 6988] (by decide)

private theorem path6950 : blocks log (d 6950) =
    [[59, 0, 0, 0, 0, 0, 0, 0], (d 6949)] :=
  read_path replay good 6950 [41, 6949] (by decide)

private theorem path6949 : blocks log (d 6949) =
    [[68, 0, 1, 0, 1, 0, 0, 0], (d 2598), (d 2600)] :=
  read_path replay good 6949 [111, 2598, 2600] (by decide)

theorem address6991 : Reads log (d 6991) (.str (.str .anonymous "ByteArray") "IsValidUTF8") :=
  member (path6991 replay good) (by decide)
    (path6990 replay good) (path6989 replay good)
    (here (path6950 replay good))
    (path6950 replay good) (path6949 replay good) (name2598 replay good)

private theorem path7039 : blocks log (d 7039) =
    [address![54, 1, 0, 0], (d 7030)] :=
  read_path replay good 7039 [59, 7030] (by decide)

private theorem path7030 : blocks log (d 7030) =
    [[58, 0, 0, 0, 0, 0, 0, 0], (d 7000), (d 7029)] :=
  Pins.read_path replay good 7030 [18, 7000, 7029] (by decide)

private theorem path7029 : blocks log (d 7029) =
    [[61, 3, 0, 0, 0, 0, 0, 0], (d 7004), (d 7010), (d 7028)] :=
  Pins.read_path replay good 7029 [86, 7004, 7010, 7028] (by decide)

private theorem path7004 : blocks log (d 7004) =
    [[59, 0, 0, 0, 0, 0, 0, 0], (d 7003)] :=
  Pins.read_path replay good 7004 [41, 7003] (by decide)

private theorem path7010 : blocks log (d 7010) =
    [[59, 1, 0, 0, 0, 0, 0, 0], (d 7009)] :=
  read_path replay good 7010 [43, 7009] (by decide)

private theorem path7009 : blocks log (d 7009) =
    [[69, 0, 0, 2, 0, 0, 0, 0], (d 678), (d 7008)] :=
  read_path replay good 7009 [199, 678, 7008] (by decide)

theorem address7039 : Reads log (d 7039) (.str (.str .anonymous "String") "ofByteArray") :=
  member (path7039 replay good) (by decide)
    (path7030 replay good) (path7029 replay good)
    (skip (path7004 replay good) (by decide)
      (here (path7010 replay good)))
    (path7010 replay good) (path7009 replay good) (name678 replay good)

private theorem path7243 : blocks log (d 7243) =
    [address![54, 1, 0, 0], (d 2996)] :=
  read_path replay good 7243 [59, 2996] (by decide)

private theorem path2996 : blocks log (d 2996) =
    [[58, 0, 0, 0, 0, 0, 0, 0], (d 2962), (d 2995)] :=
  Pins.read_path replay good 2996 [18, 2962, 2995] (by decide)

private theorem path2995 : blocks log (d 2995) =
    [[61, 3, 0, 0, 0, 0, 0, 0], (d 2966), (d 2973), (d 2994)] :=
  Pins.read_path replay good 2995 [86, 2966, 2973, 2994] (by decide)

private theorem path2966 : blocks log (d 2966) =
    [[59, 0, 0, 0, 0, 0, 0, 0], (d 2965)] :=
  Pins.read_path replay good 2966 [41, 2965] (by decide)

private theorem path2973 : blocks log (d 2973) =
    [[59, 1, 0, 0, 0, 0, 0, 0], (d 2972)] :=
  read_path replay good 2973 [43, 2972] (by decide)

private theorem path2972 : blocks log (d 2972) =
    [[69, 0, 0, 2, 0, 0, 0, 0], (d 2611), (d 2971)] :=
  read_path replay good 2972 [199, 2611, 2971] (by decide)

theorem address7243 : Reads log (d 7243) (.str (.str .anonymous "Char") "mk") :=
  member (path7243 replay good) (by decide)
    (path2996 replay good) (path2995 replay good)
    (skip (path2966 replay good) (by decide)
      (here (path2973 replay good)))
    (path2973 replay good) (path2972 replay good) (name2611 replay good)

private theorem path7247 : blocks log (d 7247) =
    [address![54, 1, 0, 0], (d 2656)] :=
  read_path replay good 7247 [59, 2656] (by decide)

private theorem path2638 : blocks log (d 2638) =
    [[59, 1, 0, 0, 0, 0, 0, 0], (d 2637)] :=
  read_path replay good 2638 [43, 2637] (by decide)

private theorem path2637 : blocks log (d 2637) =
    [[69, 0, 0, 1, 0, 0, 0, 0], (d 2618), (d 2636)] :=
  read_path replay good 2637 [47, 2618, 2636] (by decide)

theorem address7247 : Reads log (d 7247) (.str (.str .anonymous "UInt32") "ofBitVec") :=
  member (path7247 replay good) (by decide)
    (path2656 replay good) (path2655 replay good)
    (skip (path2633 replay good) (by decide)
      (here (path2638 replay good)))
    (path2638 replay good) (path2637 replay good) (name2618 replay good)

private theorem path7904 : blocks log (d 7904) =
    [address![54, 1, 0, 0], (d 7457)] :=
  read_path replay good 7904 [59, 7457] (by decide)

private theorem path7457 : blocks log (d 7457) =
    [[58, 0, 0, 0, 0, 0, 0, 0], (d 7418), (d 7456)] :=
  read_path replay good 7457 [18, 7418, 7456] (by decide)

private theorem path7456 : blocks log (d 7456) =
    [[61, 3, 0, 0, 0, 0, 0, 0], (d 7422), (d 7430), (d 7455)] :=
  read_path replay good 7456 [86, 7422, 7430, 7455] (by decide)

private theorem path7422 : blocks log (d 7422) =
    [[59, 0, 0, 0, 0, 0, 0, 0], (d 7421)] :=
  read_path replay good 7422 [41, 7421] (by decide)

private theorem path7430 : blocks log (d 7430) =
    [[59, 1, 0, 0, 0, 0, 0, 0], (d 7429)] :=
  read_path replay good 7430 [43, 7429] (by decide)

private theorem path7429 : blocks log (d 7429) =
    [[69, 2, 2, 2, 0, 0, 0, 0], (d 7410), (d 7428)] :=
  read_path replay good 7429 [148, 7410, 7428] (by decide)

theorem address7904 : Reads log (d 7904) (.str (.str .anonymous "PSigma") "mk") :=
  member (path7904 replay good) (by decide)
    (path7457 replay good) (path7456 replay good)
    (skip (path7422 replay good) (by decide)
      (here (path7430 replay good)))
    (path7430 replay good) (path7429 replay good) (name7410 replay good)

private theorem path9640 : blocks log (d 9640) =
    [address![54, 0, 0, 0], (d 9639)] :=
  read_path replay good 9640 [15, 9639] (by decide)

private theorem path9639 : blocks log (d 9639) =
    [[58, 0, 0, 0, 0, 0, 0, 0], (d 9248), (d 9638)] :=
  read_path replay good 9639 [18, 9248, 9638] (by decide)

private theorem path9638 : blocks log (d 9638) =
    [[61, 8, 0, 0, 0, 0, 0, 0], (d 9254), (d 9258), (d 9267), (d 9272), (d 9281), (d 9483), (d 9544), (d 9637)] :=
  read_path replay good 9638 [442, 9254, 9258, 9267, 9272, 9281, 9483, 9544, 9637] (by decide)

private theorem path9254 : blocks log (d 9254) =
    [[59, 0, 0, 0, 0, 0, 0, 0], (d 9253)] :=
  read_path replay good 9254 [41, 9253] (by decide)

private theorem path9253 : blocks log (d 9253) =
    [[68, 0, 0, 0, 4, 1, 0, 0], (d 8783), (d 500)] :=
  read_path replay good 9253 [443, 8783, 500] (by decide)

theorem address9640 : Reads log (d 9640) (.str (.str .anonymous "Lean") "Syntax") :=
  member (path9640 replay good) (by decide)
    (path9639 replay good) (path9638 replay good)
    (here (path9254 replay good))
    (path9254 replay good) (path9253 replay good) (name8783 replay good)

private theorem path9258 : blocks log (d 9258) =
    [[59, 1, 0, 0, 0, 0, 0, 0], (d 9257)] :=
  read_path replay good 9258 [43, 9257] (by decide)

private theorem path9257 : blocks log (d 9257) =
    [[69, 0, 0, 0, 0, 0, 0, 0], (d 8788), (d 528)] :=
  read_path replay good 9257 [44, 8788, 528] (by decide)

theorem missing {x : J0.Digest}
    (opened : Absorb log J0.zero [address![54, 1, 0, 0], d 9639] x) :
    Reads log x (.str (.str (.str .anonymous "Lean") "Syntax") "missing") :=
  member (K.Expressions.blocks_of_absorb good opened) (by decide)
    (path9639 replay good) (path9638 replay good)
    (skip (path9254 replay good) (by decide)
      (here (path9258 replay good)))
    (path9258 replay good) (path9257 replay good) (name8788 replay good)

private theorem path9267 : blocks log (d 9267) =
    [[59, 1, 0, 1, 0, 0, 0, 0], (d 9266)] :=
  read_path replay good 9267 [46, 9266] (by decide)

private theorem path9266 : blocks log (d 9266) =
    [[69, 0, 0, 3, 0, 0, 0, 0], (d 8792), (d 9265)] :=
  read_path replay good 9266 [415, 8792, 9265] (by decide)

theorem node {x : J0.Digest}
    (opened : Absorb log J0.zero [address![54, 1, 0, 1], d 9639] x) :
    Reads log x (.str (.str (.str .anonymous "Lean") "Syntax") "node") :=
  member (K.Expressions.blocks_of_absorb good opened) (by decide)
    (path9639 replay good) (path9638 replay good)
    (skip (path9254 replay good) (by decide)
      (skip (path9258 replay good) (by decide)
      (here (path9267 replay good))))
    (path9267 replay good) (path9266 replay good) (name8792 replay good)

end VLean.EndToEnd.ReservedNames
