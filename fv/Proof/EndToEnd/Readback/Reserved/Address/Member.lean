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
  addressName log x = name ∧ ((blocks log x).headD []).take 2 ≠ [54, 2]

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
theorem member {x block sort root item info parent : J0.Digest} {role : F} {fields : J0.Digest}
    {head rootHead itemHead infoHead : J0.Digest} {tail blockTail items itemTail infoTail : List J0.Digest}
    {name : ConLeche.Name}
    (address : blocks log x = (54 :: role :: fields) :: block :: tail) (kind : role ≠ 2)
    (family : blocks log block = head :: sort :: root :: blockTail)
    (table : blocks log root = rootHead :: items)
    (selected : Selects log (role :: fields) items item)
    (entry : blocks log item = itemHead :: info :: itemTail)
    (record : blocks log info = infoHead :: parent :: infoTail)
    (named : ReadsName log parent name) : Reads log x name := by
  refine ⟨?_, ?_⟩
  · rw [addressName, address]
    change memberName log (role :: fields) block = _
    rw [memberName, family]
    change nameAt log ((blocks log ((blocks log (((blocks log root).tail.find?
      (fun y => ((blocks log y).headD []).tail == role :: fields)).getD []))[1]?.getD []))[1]?.getD []) = _
    rw [table]
    change nameAt log ((blocks log ((blocks log ((items.find?
      (fun y => ((blocks log y).headD []).tail == role :: fields)).getD []))[1]?.getD []))[1]?.getD []) = _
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

private theorem path837 : blocks log (d 837) =
    [[54, 0, 0, 0, 0, 0, 0, 0], (d 836)] :=
  read_path replay good 837 [15, 836] (by decide)

private theorem path836 : blocks log (d 836) =
    [[58, 0, 0, 0, 0, 0, 0, 0], (d 721), (d 835)] :=
  Pins.read_path replay good 836 [18, 721, 835] (by decide)

private theorem path835 : blocks log (d 835) =
    [[61, 4, 0, 0, 0, 0, 0, 0], (d 726), (d 735), (d 746), (d 834)] :=
  Pins.read_path replay good 835 [40, 726, 735, 746, 834] (by decide)

private theorem path726 : blocks log (d 726) =
    [[59, 0, 0, 0, 0, 0, 0, 0], (d 725)] :=
  Pins.read_path replay good 726 [41, 725] (by decide)

private theorem path725 : blocks log (d 725) =
    [[68, 1, 1, 0, 2, 1, 0, 0], (d 699), (d 694)] :=
  read_path replay good 725 [77, 699, 694] (by decide)

theorem address837 : Reads log (d 837) (.str .anonymous "List") :=
  member (path837 replay good) (by decide)
    (path836 replay good) (path835 replay good)
    (here (path726 replay good))
    (path726 replay good) (path725 replay good) (Pins.name699 replay good)

private theorem path2591 : blocks log (d 2591) =
    [[54, 0, 0, 0, 0, 0, 0, 0], (d 2590)] :=
  read_path replay good 2591 [15, 2590] (by decide)

private theorem path2590 : blocks log (d 2590) =
    [[58, 0, 0, 0, 0, 0, 0, 0], (d 2563), (d 2589)] :=
  read_path replay good 2590 [18, 2563, 2589] (by decide)

private theorem path2589 : blocks log (d 2589) =
    [[61, 3, 0, 0, 0, 0, 0, 0], (d 2567), (d 2572), (d 2588)] :=
  read_path replay good 2589 [86, 2567, 2572, 2588] (by decide)

private theorem path2567 : blocks log (d 2567) =
    [[59, 0, 0, 0, 0, 0, 0, 0], (d 2566)] :=
  read_path replay good 2567 [41, 2566] (by decide)

private theorem path2566 : blocks log (d 2566) =
    [[68, 0, 0, 0, 1, 0, 0, 0], (d 681), (d 499)] :=
  read_path replay good 2566 [170, 681, 499] (by decide)

theorem address2591 : Reads log (d 2591) (.str .anonymous "ByteArray") :=
  member (path2591 replay good) (by decide)
    (path2590 replay good) (path2589 replay good)
    (here (path2567 replay good))
    (path2567 replay good) (path2566 replay good) (name681 replay good)

private theorem path2656 : blocks log (d 2656) =
    [[54, 0, 0, 0, 0, 0, 0, 0], (d 2655)] :=
  read_path replay good 2656 [15, 2655] (by decide)

private theorem path2655 : blocks log (d 2655) =
    [[58, 0, 0, 0, 0, 0, 0, 0], (d 2628), (d 2654)] :=
  read_path replay good 2655 [18, 2628, 2654] (by decide)

private theorem path2654 : blocks log (d 2654) =
    [[61, 3, 0, 0, 0, 0, 0, 0], (d 2632), (d 2637), (d 2653)] :=
  read_path replay good 2654 [86, 2632, 2637, 2653] (by decide)

private theorem path2632 : blocks log (d 2632) =
    [[59, 0, 0, 0, 0, 0, 0, 0], (d 2631)] :=
  read_path replay good 2632 [41, 2631] (by decide)

private theorem path2631 : blocks log (d 2631) =
    [[68, 0, 0, 0, 1, 0, 0, 0], (d 2613), (d 499)] :=
  read_path replay good 2631 [170, 2613, 499] (by decide)

theorem address2656 : Reads log (d 2656) (.str .anonymous "UInt32") :=
  member (path2656 replay good) (by decide)
    (path2655 replay good) (path2654 replay good)
    (here (path2632 replay good))
    (path2632 replay good) (path2631 replay good) (name2613 replay good)

private theorem path2844 : blocks log (d 2844) =
    [[54, 0, 0, 0, 0, 0, 0, 0], (d 2843)] :=
  read_path replay good 2844 [15, 2843] (by decide)

private theorem path2843 : blocks log (d 2843) =
    [[58, 0, 0, 0, 0, 0, 0, 0], (d 2793), (d 2842)] :=
  read_path replay good 2843 [18, 2793, 2842] (by decide)

private theorem path2842 : blocks log (d 2842) =
    [[61, 3, 0, 0, 0, 0, 0, 0], (d 2798), (d 2808), (d 2841)] :=
  read_path replay good 2842 [86, 2798, 2808, 2841] (by decide)

private theorem path2798 : blocks log (d 2798) =
    [[59, 0, 0, 0, 0, 0, 0, 0], (d 2797)] :=
  read_path replay good 2798 [41, 2797] (by decide)

private theorem path2797 : blocks log (d 2797) =
    [[68, 0, 2, 0, 1, 0, 0, 0], (d 2780), (d 2677)] :=
  read_path replay good 2797 [189, 2780, 2677] (by decide)

theorem address2844 : Reads log (d 2844) (.str .anonymous "And") :=
  member (path2844 replay good) (by decide)
    (path2843 replay good) (path2842 replay good)
    (here (path2798 replay good))
    (path2798 replay good) (path2797 replay good) (name2780 replay good)

private theorem path4386 : blocks log (d 4386) =
    [[54, 0, 0, 0, 0, 0, 0, 0], (d 667)] :=
  read_path replay good 4386 [15, 667] (by decide)

private theorem path667 : blocks log (d 667) =
    [[58, 0, 0, 0, 0, 0, 0, 0], (d 630), (d 666)] :=
  Pins.read_path replay good 667 [18, 630, 666] (by decide)

private theorem path666 : blocks log (d 666) =
    [[61, 4, 0, 0, 0, 0, 0, 0], (d 635), (d 639), (d 643), (d 665)] :=
  Pins.read_path replay good 666 [40, 635, 639, 643, 665] (by decide)

private theorem path635 : blocks log (d 635) =
    [[59, 0, 0, 0, 0, 0, 0, 0], (d 634)] :=
  Pins.read_path replay good 635 [41, 634] (by decide)

private theorem path634 : blocks log (d 634) =
    [[68, 0, 0, 0, 2, 0, 0, 0], (d 620), (d 499)] :=
  read_path replay good 634 [64, 620, 499] (by decide)

theorem address4386 : Reads log (d 4386) (.str .anonymous "Bool") :=
  member (path4386 replay good) (by decide)
    (path667 replay good) (path666 replay good)
    (here (path635 replay good))
    (path635 replay good) (path634 replay good) (Pins.name620 replay good)

private theorem path5252 : blocks log (d 5252) =
    [[54, 1, 0, 0, 0, 0, 0, 0], (d 3070)] :=
  read_path replay good 5252 [59, 3070] (by decide)

private theorem path3070 : blocks log (d 3070) =
    [[58, 0, 0, 0, 0, 0, 0, 0], (d 3015), (d 3069)] :=
  Pins.read_path replay good 3070 [18, 3015, 3069] (by decide)

private theorem path3069 : blocks log (d 3069) =
    [[61, 3, 0, 0, 0, 0, 0, 0], (d 3020), (d 3031), (d 3068)] :=
  Pins.read_path replay good 3069 [86, 3020, 3031, 3068] (by decide)

private theorem path3020 : blocks log (d 3020) =
    [[59, 0, 0, 0, 0, 0, 0, 0], (d 3019)] :=
  Pins.read_path replay good 3020 [41, 3019] (by decide)

private theorem path3031 : blocks log (d 3031) =
    [[59, 1, 0, 0, 0, 0, 0, 0], (d 3030)] :=
  read_path replay good 3031 [43, 3030] (by decide)

private theorem path3030 : blocks log (d 3030) =
    [[69, 1, 2, 0, 0, 0, 0, 0], (d 3006), (d 3029)] :=
  read_path replay good 3030 [201, 3006, 3029] (by decide)

theorem address5252 : Reads log (d 5252) (.str (.str .anonymous "Eq") "refl") :=
  member (path5252 replay good) (by decide)
    (path3070 replay good) (path3069 replay good)
    (skip (path3020 replay good) (by decide)
      (here (path3031 replay good)))
    (path3031 replay good) (path3030 replay good) (name3006 replay good)

private theorem path6990 : blocks log (d 6990) =
    [[54, 0, 0, 0, 0, 0, 0, 0], (d 6989)] :=
  read_path replay good 6990 [15, 6989] (by decide)

private theorem path6989 : blocks log (d 6989) =
    [[58, 0, 0, 0, 0, 0, 0, 0], (d 6945), (d 6988)] :=
  read_path replay good 6989 [18, 6945, 6988] (by decide)

private theorem path6988 : blocks log (d 6988) =
    [[61, 3, 0, 0, 0, 0, 0, 0], (d 6949), (d 6956), (d 6987)] :=
  read_path replay good 6988 [86, 6949, 6956, 6987] (by decide)

private theorem path6949 : blocks log (d 6949) =
    [[59, 0, 0, 0, 0, 0, 0, 0], (d 6948)] :=
  read_path replay good 6949 [41, 6948] (by decide)

private theorem path6948 : blocks log (d 6948) =
    [[68, 0, 1, 0, 1, 0, 0, 0], (d 2597), (d 2599)] :=
  read_path replay good 6948 [111, 2597, 2599] (by decide)

theorem address6990 : Reads log (d 6990) (.str (.str .anonymous "ByteArray") "IsValidUTF8") :=
  member (path6990 replay good) (by decide)
    (path6989 replay good) (path6988 replay good)
    (here (path6949 replay good))
    (path6949 replay good) (path6948 replay good) (name2597 replay good)

private theorem path7038 : blocks log (d 7038) =
    [[54, 1, 0, 0, 0, 0, 0, 0], (d 7029)] :=
  read_path replay good 7038 [59, 7029] (by decide)

private theorem path7029 : blocks log (d 7029) =
    [[58, 0, 0, 0, 0, 0, 0, 0], (d 6999), (d 7028)] :=
  Pins.read_path replay good 7029 [18, 6999, 7028] (by decide)

private theorem path7028 : blocks log (d 7028) =
    [[61, 3, 0, 0, 0, 0, 0, 0], (d 7003), (d 7009), (d 7027)] :=
  Pins.read_path replay good 7028 [86, 7003, 7009, 7027] (by decide)

private theorem path7003 : blocks log (d 7003) =
    [[59, 0, 0, 0, 0, 0, 0, 0], (d 7002)] :=
  Pins.read_path replay good 7003 [41, 7002] (by decide)

private theorem path7009 : blocks log (d 7009) =
    [[59, 1, 0, 0, 0, 0, 0, 0], (d 7008)] :=
  read_path replay good 7009 [43, 7008] (by decide)

private theorem path7008 : blocks log (d 7008) =
    [[69, 0, 0, 2, 0, 0, 0, 0], (d 677), (d 7007)] :=
  read_path replay good 7008 [198, 677, 7007] (by decide)

theorem address7038 : Reads log (d 7038) (.str (.str .anonymous "String") "ofByteArray") :=
  member (path7038 replay good) (by decide)
    (path7029 replay good) (path7028 replay good)
    (skip (path7003 replay good) (by decide)
      (here (path7009 replay good)))
    (path7009 replay good) (path7008 replay good) (name677 replay good)

private theorem path7242 : blocks log (d 7242) =
    [[54, 1, 0, 0, 0, 0, 0, 0], (d 2995)] :=
  read_path replay good 7242 [59, 2995] (by decide)

private theorem path2995 : blocks log (d 2995) =
    [[58, 0, 0, 0, 0, 0, 0, 0], (d 2961), (d 2994)] :=
  Pins.read_path replay good 2995 [18, 2961, 2994] (by decide)

private theorem path2994 : blocks log (d 2994) =
    [[61, 3, 0, 0, 0, 0, 0, 0], (d 2965), (d 2972), (d 2993)] :=
  Pins.read_path replay good 2994 [86, 2965, 2972, 2993] (by decide)

private theorem path2965 : blocks log (d 2965) =
    [[59, 0, 0, 0, 0, 0, 0, 0], (d 2964)] :=
  Pins.read_path replay good 2965 [41, 2964] (by decide)

private theorem path2972 : blocks log (d 2972) =
    [[59, 1, 0, 0, 0, 0, 0, 0], (d 2971)] :=
  read_path replay good 2972 [43, 2971] (by decide)

private theorem path2971 : blocks log (d 2971) =
    [[69, 0, 0, 2, 0, 0, 0, 0], (d 2610), (d 2970)] :=
  read_path replay good 2971 [198, 2610, 2970] (by decide)

theorem address7242 : Reads log (d 7242) (.str (.str .anonymous "Char") "mk") :=
  member (path7242 replay good) (by decide)
    (path2995 replay good) (path2994 replay good)
    (skip (path2965 replay good) (by decide)
      (here (path2972 replay good)))
    (path2972 replay good) (path2971 replay good) (name2610 replay good)

private theorem path7246 : blocks log (d 7246) =
    [[54, 1, 0, 0, 0, 0, 0, 0], (d 2655)] :=
  read_path replay good 7246 [59, 2655] (by decide)

private theorem path2637 : blocks log (d 2637) =
    [[59, 1, 0, 0, 0, 0, 0, 0], (d 2636)] :=
  read_path replay good 2637 [43, 2636] (by decide)

private theorem path2636 : blocks log (d 2636) =
    [[69, 0, 0, 1, 0, 0, 0, 0], (d 2617), (d 2635)] :=
  read_path replay good 2636 [47, 2617, 2635] (by decide)

theorem address7246 : Reads log (d 7246) (.str (.str .anonymous "UInt32") "ofBitVec") :=
  member (path7246 replay good) (by decide)
    (path2655 replay good) (path2654 replay good)
    (skip (path2632 replay good) (by decide)
      (here (path2637 replay good)))
    (path2637 replay good) (path2636 replay good) (name2617 replay good)

private theorem path7903 : blocks log (d 7903) =
    [[54, 1, 0, 0, 0, 0, 0, 0], (d 7456)] :=
  read_path replay good 7903 [59, 7456] (by decide)

private theorem path7456 : blocks log (d 7456) =
    [[58, 0, 0, 0, 0, 0, 0, 0], (d 7417), (d 7455)] :=
  read_path replay good 7456 [18, 7417, 7455] (by decide)

private theorem path7455 : blocks log (d 7455) =
    [[61, 3, 0, 0, 0, 0, 0, 0], (d 7421), (d 7429), (d 7454)] :=
  read_path replay good 7455 [86, 7421, 7429, 7454] (by decide)

private theorem path7421 : blocks log (d 7421) =
    [[59, 0, 0, 0, 0, 0, 0, 0], (d 7420)] :=
  read_path replay good 7421 [41, 7420] (by decide)

private theorem path7429 : blocks log (d 7429) =
    [[59, 1, 0, 0, 0, 0, 0, 0], (d 7428)] :=
  read_path replay good 7429 [43, 7428] (by decide)

private theorem path7428 : blocks log (d 7428) =
    [[69, 2, 2, 2, 0, 0, 0, 0], (d 7409), (d 7427)] :=
  read_path replay good 7428 [148, 7409, 7427] (by decide)

theorem address7903 : Reads log (d 7903) (.str (.str .anonymous "PSigma") "mk") :=
  member (path7903 replay good) (by decide)
    (path7456 replay good) (path7455 replay good)
    (skip (path7421 replay good) (by decide)
      (here (path7429 replay good)))
    (path7429 replay good) (path7428 replay good) (name7409 replay good)

private theorem path9639 : blocks log (d 9639) =
    [[54, 0, 0, 0, 0, 0, 0, 0], (d 9638)] :=
  read_path replay good 9639 [15, 9638] (by decide)

private theorem path9638 : blocks log (d 9638) =
    [[58, 0, 0, 0, 0, 0, 0, 0], (d 9247), (d 9637)] :=
  read_path replay good 9638 [18, 9247, 9637] (by decide)

private theorem path9637 : blocks log (d 9637) =
    [[61, 8, 0, 0, 0, 0, 0, 0], (d 9253), (d 9257), (d 9266), (d 9271), (d 9280), (d 9482), (d 9543), (d 9636)] :=
  read_path replay good 9637 [441, 9253, 9257, 9266, 9271, 9280, 9482, 9543, 9636] (by decide)

private theorem path9253 : blocks log (d 9253) =
    [[59, 0, 0, 0, 0, 0, 0, 0], (d 9252)] :=
  read_path replay good 9253 [41, 9252] (by decide)

private theorem path9252 : blocks log (d 9252) =
    [[68, 0, 0, 0, 4, 1, 0, 0], (d 8782), (d 499)] :=
  read_path replay good 9252 [442, 8782, 499] (by decide)

theorem address9639 : Reads log (d 9639) (.str (.str .anonymous "Lean") "Syntax") :=
  member (path9639 replay good) (by decide)
    (path9638 replay good) (path9637 replay good)
    (here (path9253 replay good))
    (path9253 replay good) (path9252 replay good) (name8782 replay good)

private theorem path9257 : blocks log (d 9257) =
    [[59, 1, 0, 0, 0, 0, 0, 0], (d 9256)] :=
  read_path replay good 9257 [43, 9256] (by decide)

private theorem path9256 : blocks log (d 9256) =
    [[69, 0, 0, 0, 0, 0, 0, 0], (d 8787), (d 527)] :=
  read_path replay good 9256 [44, 8787, 527] (by decide)

theorem missing {x : J0.Digest}
    (opened : Absorb log J0.zero [[54, 1, 0, 0, 0, 0, 0, 0], d 9638] x) :
    Reads log x (.str (.str (.str .anonymous "Lean") "Syntax") "missing") :=
  member (K.Expressions.blocks_of_absorb good opened) (by decide)
    (path9638 replay good) (path9637 replay good)
    (skip (path9253 replay good) (by decide)
      (here (path9257 replay good)))
    (path9257 replay good) (path9256 replay good) (name8787 replay good)

private theorem path9266 : blocks log (d 9266) =
    [[59, 1, 0, 1, 0, 0, 0, 0], (d 9265)] :=
  read_path replay good 9266 [46, 9265] (by decide)

private theorem path9265 : blocks log (d 9265) =
    [[69, 0, 0, 3, 0, 0, 0, 0], (d 8791), (d 9264)] :=
  read_path replay good 9265 [414, 8791, 9264] (by decide)

theorem node {x : J0.Digest}
    (opened : Absorb log J0.zero [[54, 1, 0, 1, 0, 0, 0, 0], d 9638] x) :
    Reads log x (.str (.str (.str .anonymous "Lean") "Syntax") "node") :=
  member (K.Expressions.blocks_of_absorb good opened) (by decide)
    (path9638 replay good) (path9637 replay good)
    (skip (path9253 replay good) (by decide)
      (skip (path9257 replay good) (by decide)
      (here (path9266 replay good))))
    (path9266 replay good) (path9265 replay good) (name8791 replay good)

end VLean.EndToEnd.ReservedNames
