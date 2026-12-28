import Proof.EndToEnd.Readback.Pins.Name

/-! Address preimages of the setup pins. A member reads its own
item in the family interface. Quotient indices select the basis
records. The ordinary declarations carry their names directly. -/

set_option autoImplicit false
set_option maxRecDepth 3000
namespace VLean.EndToEnd.Pins
open Swirl K J0 Encoder
open K.Expressions (blocks)
variable {arena : Nat → Vector F 8} {params : Array F} {log : J0.Log}
  (replay : ExportCore.SetupReplay arena params log) (good : ¬J0.Bad log)
local notation "d" n => Vector.toList (arena n)

include replay good

private theorem path613 : blocks log (d 613) = [[54, 0, 0, 0, 0, 0, 0, 0], (d 612)] :=
  read_path replay good 613 [15, 612] (by decide)

private theorem path612 : blocks log (d 612) = [[58, 0, 0, 0, 0, 0, 0, 0], (d 513), (d 611)] :=
  read_path replay good 612 [18, 513, 611] (by decide)

private theorem path611 : blocks log (d 611) = [[61, 4, 0, 0, 0, 0, 0, 0], (d 520), (d 529), (d 537), (d 610)] :=
  read_path replay good 611 [40, 520, 529, 537, 610] (by decide)

private theorem path520 : blocks log (d 520) = [[59, 0, 0, 0, 0, 0, 0, 0], (d 519)] :=
  read_path replay good 520 [41, 519] (by decide)

private theorem path519 : blocks log (d 519) = [[68, 0, 0, 0, 2, 1, 0, 0], (d 494), (d 499)] :=
  read_path replay good 519 [42, 494, 499] (by decide)

theorem address613 : addressName log (d 613) = (.str .anonymous "Nat") := by
  rw [addressName, path613 replay good]
  change memberName log [0, 0, 0, 0, 0, 0, 0] (d 612) = _
  rw [memberName, path612 replay good]
  change nameAt log ((blocks log ((blocks log
    (((blocks log (d 611)).tail.find? (fun x =>
      ((blocks log x).headD []).tail == [0, 0, 0, 0, 0, 0, 0])).getD []))[1]?.getD []))[1]?.getD []) = _
  rw [path611 replay good]
  change nameAt log ((blocks log ((blocks log
    (([(d 520), (d 529), (d 537), (d 610)].find? (fun x =>
      ((blocks log x).headD []).tail == [0, 0, 0, 0, 0, 0, 0])).getD []))[1]?.getD []))[1]?.getD []) = _
  rw [List.find?_cons, path520 replay good]
  change nameAt log ((blocks log ((blocks log (d 520))[1]?.getD []))[1]?.getD []) = _
  rw [path520 replay good]
  change nameAt log ((blocks log (d 519))[1]?.getD []) = _
  rw [path519 replay good]
  exact (name494 replay good).eq

private theorem path615 : blocks log (d 615) = [[54, 1, 0, 0, 0, 0, 0, 0], (d 612)] :=
  read_path replay good 615 [59, 612] (by decide)

private theorem path529 : blocks log (d 529) = [[59, 1, 0, 0, 0, 0, 0, 0], (d 528)] :=
  read_path replay good 529 [43, 528] (by decide)

private theorem path528 : blocks log (d 528) = [[69, 0, 0, 0, 0, 0, 0, 0], (d 502), (d 527)] :=
  read_path replay good 528 [44, 502, 527] (by decide)

theorem address615 : addressName log (d 615) = (.str (.str .anonymous "Nat") "zero") := by
  rw [addressName, path615 replay good]
  change memberName log [1, 0, 0, 0, 0, 0, 0] (d 612) = _
  rw [memberName, path612 replay good]
  change nameAt log ((blocks log ((blocks log
    (((blocks log (d 611)).tail.find? (fun x =>
      ((blocks log x).headD []).tail == [1, 0, 0, 0, 0, 0, 0])).getD []))[1]?.getD []))[1]?.getD []) = _
  rw [path611 replay good]
  change nameAt log ((blocks log ((blocks log
    (([(d 520), (d 529), (d 537), (d 610)].find? (fun x =>
      ((blocks log x).headD []).tail == [1, 0, 0, 0, 0, 0, 0])).getD []))[1]?.getD []))[1]?.getD []) = _
  rw [List.find?_cons, path520 replay good]
  change nameAt log ((blocks log ((blocks log
    (([(d 529), (d 537), (d 610)].find? (fun x =>
      ((blocks log x).headD []).tail == [1, 0, 0, 0, 0, 0, 0])).getD []))[1]?.getD []))[1]?.getD []) = _
  rw [List.find?_cons, path529 replay good]
  change nameAt log ((blocks log ((blocks log (d 529))[1]?.getD []))[1]?.getD []) = _
  rw [path529 replay good]
  change nameAt log ((blocks log (d 528))[1]?.getD []) = _
  rw [path528 replay good]
  exact (name502 replay good).eq

private theorem path617 : blocks log (d 617) = [[54, 1, 0, 1, 0, 0, 0, 0], (d 612)] :=
  read_path replay good 617 [60, 612] (by decide)

private theorem path537 : blocks log (d 537) = [[59, 1, 0, 1, 0, 0, 0, 0], (d 536)] :=
  read_path replay good 537 [46, 536] (by decide)

private theorem path536 : blocks log (d 536) = [[69, 0, 0, 1, 0, 0, 0, 0], (d 508), (d 535)] :=
  read_path replay good 536 [47, 508, 535] (by decide)

theorem address617 : addressName log (d 617) = (.str (.str .anonymous "Nat") "succ") := by
  rw [addressName, path617 replay good]
  change memberName log [1, 0, 1, 0, 0, 0, 0] (d 612) = _
  rw [memberName, path612 replay good]
  change nameAt log ((blocks log ((blocks log
    (((blocks log (d 611)).tail.find? (fun x =>
      ((blocks log x).headD []).tail == [1, 0, 1, 0, 0, 0, 0])).getD []))[1]?.getD []))[1]?.getD []) = _
  rw [path611 replay good]
  change nameAt log ((blocks log ((blocks log
    (([(d 520), (d 529), (d 537), (d 610)].find? (fun x =>
      ((blocks log x).headD []).tail == [1, 0, 1, 0, 0, 0, 0])).getD []))[1]?.getD []))[1]?.getD []) = _
  rw [List.find?_cons, path520 replay good]
  change nameAt log ((blocks log ((blocks log
    (([(d 529), (d 537), (d 610)].find? (fun x =>
      ((blocks log x).headD []).tail == [1, 0, 1, 0, 0, 0, 0])).getD []))[1]?.getD []))[1]?.getD []) = _
  rw [List.find?_cons, path529 replay good]
  change nameAt log ((blocks log ((blocks log
    (([(d 537), (d 610)].find? (fun x =>
      ((blocks log x).headD []).tail == [1, 0, 1, 0, 0, 0, 0])).getD []))[1]?.getD []))[1]?.getD []) = _
  rw [List.find?_cons, path537 replay good]
  change nameAt log ((blocks log ((blocks log (d 537))[1]?.getD []))[1]?.getD []) = _
  rw [path537 replay good]
  change nameAt log ((blocks log (d 536))[1]?.getD []) = _
  rw [path536 replay good]
  exact (name508 replay good).eq

private theorem path668 : blocks log (d 668) = [[54, 1, 0, 1, 0, 0, 0, 0], (d 667)] :=
  read_path replay good 668 [60, 667] (by decide)

private theorem path667 : blocks log (d 667) = [[58, 0, 0, 0, 0, 0, 0, 0], (d 630), (d 666)] :=
  read_path replay good 667 [18, 630, 666] (by decide)

private theorem path666 : blocks log (d 666) = [[61, 4, 0, 0, 0, 0, 0, 0], (d 635), (d 639), (d 643), (d 665)] :=
  read_path replay good 666 [40, 635, 639, 643, 665] (by decide)

private theorem path635 : blocks log (d 635) = [[59, 0, 0, 0, 0, 0, 0, 0], (d 634)] :=
  read_path replay good 635 [41, 634] (by decide)

private theorem path639 : blocks log (d 639) = [[59, 1, 0, 0, 0, 0, 0, 0], (d 638)] :=
  read_path replay good 639 [43, 638] (by decide)

private theorem path643 : blocks log (d 643) = [[59, 1, 0, 1, 0, 0, 0, 0], (d 642)] :=
  read_path replay good 643 [46, 642] (by decide)

private theorem path642 : blocks log (d 642) = [[69, 0, 0, 0, 0, 0, 0, 0], (d 621), (d 527)] :=
  read_path replay good 642 [44, 621, 527] (by decide)

theorem address668 : addressName log (d 668) = (.str (.str .anonymous "Bool") "true") := by
  rw [addressName, path668 replay good]
  change memberName log [1, 0, 1, 0, 0, 0, 0] (d 667) = _
  rw [memberName, path667 replay good]
  change nameAt log ((blocks log ((blocks log
    (((blocks log (d 666)).tail.find? (fun x =>
      ((blocks log x).headD []).tail == [1, 0, 1, 0, 0, 0, 0])).getD []))[1]?.getD []))[1]?.getD []) = _
  rw [path666 replay good]
  change nameAt log ((blocks log ((blocks log
    (([(d 635), (d 639), (d 643), (d 665)].find? (fun x =>
      ((blocks log x).headD []).tail == [1, 0, 1, 0, 0, 0, 0])).getD []))[1]?.getD []))[1]?.getD []) = _
  rw [List.find?_cons, path635 replay good]
  change nameAt log ((blocks log ((blocks log
    (([(d 639), (d 643), (d 665)].find? (fun x =>
      ((blocks log x).headD []).tail == [1, 0, 1, 0, 0, 0, 0])).getD []))[1]?.getD []))[1]?.getD []) = _
  rw [List.find?_cons, path639 replay good]
  change nameAt log ((blocks log ((blocks log
    (([(d 643), (d 665)].find? (fun x =>
      ((blocks log x).headD []).tail == [1, 0, 1, 0, 0, 0, 0])).getD []))[1]?.getD []))[1]?.getD []) = _
  rw [List.find?_cons, path643 replay good]
  change nameAt log ((blocks log ((blocks log (d 643))[1]?.getD []))[1]?.getD []) = _
  rw [path643 replay good]
  change nameAt log ((blocks log (d 642))[1]?.getD []) = _
  rw [path642 replay good]
  exact (name621 replay good).eq

private theorem path669 : blocks log (d 669) = [[54, 1, 0, 0, 0, 0, 0, 0], (d 667)] :=
  read_path replay good 669 [59, 667] (by decide)

private theorem path638 : blocks log (d 638) = [[69, 0, 0, 0, 0, 0, 0, 0], (d 625), (d 527)] :=
  read_path replay good 638 [44, 625, 527] (by decide)

theorem address669 : addressName log (d 669) = (.str (.str .anonymous "Bool") "false") := by
  rw [addressName, path669 replay good]
  change memberName log [1, 0, 0, 0, 0, 0, 0] (d 667) = _
  rw [memberName, path667 replay good]
  change nameAt log ((blocks log ((blocks log
    (((blocks log (d 666)).tail.find? (fun x =>
      ((blocks log x).headD []).tail == [1, 0, 0, 0, 0, 0, 0])).getD []))[1]?.getD []))[1]?.getD []) = _
  rw [path666 replay good]
  change nameAt log ((blocks log ((blocks log
    (([(d 635), (d 639), (d 643), (d 665)].find? (fun x =>
      ((blocks log x).headD []).tail == [1, 0, 0, 0, 0, 0, 0])).getD []))[1]?.getD []))[1]?.getD []) = _
  rw [List.find?_cons, path635 replay good]
  change nameAt log ((blocks log ((blocks log
    (([(d 639), (d 643), (d 665)].find? (fun x =>
      ((blocks log x).headD []).tail == [1, 0, 0, 0, 0, 0, 0])).getD []))[1]?.getD []))[1]?.getD []) = _
  rw [List.find?_cons, path639 replay good]
  change nameAt log ((blocks log ((blocks log (d 639))[1]?.getD []))[1]?.getD []) = _
  rw [path639 replay good]
  change nameAt log ((blocks log (d 638))[1]?.getD []) = _
  rw [path638 replay good]
  exact (name625 replay good).eq

private theorem path7030 : blocks log (d 7030) = [[54, 0, 0, 0, 0, 0, 0, 0], (d 7029)] :=
  read_path replay good 7030 [15, 7029] (by decide)

private theorem path7029 : blocks log (d 7029) = [[58, 0, 0, 0, 0, 0, 0, 0], (d 6999), (d 7028)] :=
  read_path replay good 7029 [18, 6999, 7028] (by decide)

private theorem path7028 : blocks log (d 7028) = [[61, 3, 0, 0, 0, 0, 0, 0], (d 7003), (d 7009), (d 7027)] :=
  read_path replay good 7028 [86, 7003, 7009, 7027] (by decide)

private theorem path7003 : blocks log (d 7003) = [[59, 0, 0, 0, 0, 0, 0, 0], (d 7002)] :=
  read_path replay good 7003 [41, 7002] (by decide)

private theorem path7002 : blocks log (d 7002) = [[68, 0, 0, 0, 1, 0, 0, 0], (d 671), (d 499)] :=
  read_path replay good 7002 [170, 671, 499] (by decide)

theorem address7030 : addressName log (d 7030) = (.str .anonymous "String") := by
  rw [addressName, path7030 replay good]
  change memberName log [0, 0, 0, 0, 0, 0, 0] (d 7029) = _
  rw [memberName, path7029 replay good]
  change nameAt log ((blocks log ((blocks log
    (((blocks log (d 7028)).tail.find? (fun x =>
      ((blocks log x).headD []).tail == [0, 0, 0, 0, 0, 0, 0])).getD []))[1]?.getD []))[1]?.getD []) = _
  rw [path7028 replay good]
  change nameAt log ((blocks log ((blocks log
    (([(d 7003), (d 7009), (d 7027)].find? (fun x =>
      ((blocks log x).headD []).tail == [0, 0, 0, 0, 0, 0, 0])).getD []))[1]?.getD []))[1]?.getD []) = _
  rw [List.find?_cons, path7003 replay good]
  change nameAt log ((blocks log ((blocks log (d 7003))[1]?.getD []))[1]?.getD []) = _
  rw [path7003 replay good]
  change nameAt log ((blocks log (d 7002))[1]?.getD []) = _
  rw [path7002 replay good]
  exact (name671 replay good).eq

private theorem path7056 : blocks log (d 7056) = [[49, 0, 0, 0, 0, 0, 0, 0], (d 7032), (d 7036), (d 7055)] :=
  read_path replay good 7056 [101, 7032, 7036, 7055] (by decide)

theorem address7056 : addressName log (d 7056) = (.str (.str .anonymous "String") "ofList") := by
  rw [addressName, path7056 replay good]
  exact (name7032 replay good).eq

private theorem path2996 : blocks log (d 2996) = [[54, 0, 0, 0, 0, 0, 0, 0], (d 2995)] :=
  read_path replay good 2996 [15, 2995] (by decide)

private theorem path2995 : blocks log (d 2995) = [[58, 0, 0, 0, 0, 0, 0, 0], (d 2961), (d 2994)] :=
  read_path replay good 2995 [18, 2961, 2994] (by decide)

private theorem path2994 : blocks log (d 2994) = [[61, 3, 0, 0, 0, 0, 0, 0], (d 2965), (d 2972), (d 2993)] :=
  read_path replay good 2994 [86, 2965, 2972, 2993] (by decide)

private theorem path2965 : blocks log (d 2965) = [[59, 0, 0, 0, 0, 0, 0, 0], (d 2964)] :=
  read_path replay good 2965 [41, 2964] (by decide)

private theorem path2964 : blocks log (d 2964) = [[68, 0, 0, 0, 1, 0, 0, 0], (d 2607), (d 499)] :=
  read_path replay good 2964 [170, 2607, 499] (by decide)

theorem address2996 : addressName log (d 2996) = (.str .anonymous "Char") := by
  rw [addressName, path2996 replay good]
  change memberName log [0, 0, 0, 0, 0, 0, 0] (d 2995) = _
  rw [memberName, path2995 replay good]
  change nameAt log ((blocks log ((blocks log
    (((blocks log (d 2994)).tail.find? (fun x =>
      ((blocks log x).headD []).tail == [0, 0, 0, 0, 0, 0, 0])).getD []))[1]?.getD []))[1]?.getD []) = _
  rw [path2994 replay good]
  change nameAt log ((blocks log ((blocks log
    (([(d 2965), (d 2972), (d 2993)].find? (fun x =>
      ((blocks log x).headD []).tail == [0, 0, 0, 0, 0, 0, 0])).getD []))[1]?.getD []))[1]?.getD []) = _
  rw [List.find?_cons, path2965 replay good]
  change nameAt log ((blocks log ((blocks log (d 2965))[1]?.getD []))[1]?.getD []) = _
  rw [path2965 replay good]
  change nameAt log ((blocks log (d 2964))[1]?.getD []) = _
  rw [path2964 replay good]
  exact (name2607 replay good).eq

private theorem path7383 : blocks log (d 7383) = [[49, 0, 0, 0, 0, 0, 0, 0], (d 7057), (d 7059), (d 7382)] :=
  read_path replay good 7383 [101, 7057, 7059, 7382] (by decide)

theorem address7383 : addressName log (d 7383) = (.str (.str .anonymous "Char") "ofNat") := by
  rw [addressName, path7383 replay good]
  exact (name7057 replay good).eq

private theorem path3203 : blocks log (d 3203) = [[54, 1, 0, 0, 0, 0, 0, 0], (d 836)] :=
  read_path replay good 3203 [59, 836] (by decide)

private theorem path836 : blocks log (d 836) = [[58, 0, 0, 0, 0, 0, 0, 0], (d 721), (d 835)] :=
  read_path replay good 836 [18, 721, 835] (by decide)

private theorem path835 : blocks log (d 835) = [[61, 4, 0, 0, 0, 0, 0, 0], (d 726), (d 735), (d 746), (d 834)] :=
  read_path replay good 835 [40, 726, 735, 746, 834] (by decide)

private theorem path726 : blocks log (d 726) = [[59, 0, 0, 0, 0, 0, 0, 0], (d 725)] :=
  read_path replay good 726 [41, 725] (by decide)

private theorem path735 : blocks log (d 735) = [[59, 1, 0, 0, 0, 0, 0, 0], (d 734)] :=
  read_path replay good 735 [43, 734] (by decide)

private theorem path734 : blocks log (d 734) = [[69, 1, 1, 0, 0, 0, 0, 0], (d 703), (d 733)] :=
  read_path replay good 734 [78, 703, 733] (by decide)

theorem address3203 : addressName log (d 3203) = (.str (.str .anonymous "List") "nil") := by
  rw [addressName, path3203 replay good]
  change memberName log [1, 0, 0, 0, 0, 0, 0] (d 836) = _
  rw [memberName, path836 replay good]
  change nameAt log ((blocks log ((blocks log
    (((blocks log (d 835)).tail.find? (fun x =>
      ((blocks log x).headD []).tail == [1, 0, 0, 0, 0, 0, 0])).getD []))[1]?.getD []))[1]?.getD []) = _
  rw [path835 replay good]
  change nameAt log ((blocks log ((blocks log
    (([(d 726), (d 735), (d 746), (d 834)].find? (fun x =>
      ((blocks log x).headD []).tail == [1, 0, 0, 0, 0, 0, 0])).getD []))[1]?.getD []))[1]?.getD []) = _
  rw [List.find?_cons, path726 replay good]
  change nameAt log ((blocks log ((blocks log
    (([(d 735), (d 746), (d 834)].find? (fun x =>
      ((blocks log x).headD []).tail == [1, 0, 0, 0, 0, 0, 0])).getD []))[1]?.getD []))[1]?.getD []) = _
  rw [List.find?_cons, path735 replay good]
  change nameAt log ((blocks log ((blocks log (d 735))[1]?.getD []))[1]?.getD []) = _
  rw [path735 replay good]
  change nameAt log ((blocks log (d 734))[1]?.getD []) = _
  rw [path734 replay good]
  exact (name703 replay good).eq

private theorem path3237 : blocks log (d 3237) = [[54, 1, 0, 1, 0, 0, 0, 0], (d 836)] :=
  read_path replay good 3237 [60, 836] (by decide)

private theorem path746 : blocks log (d 746) = [[59, 1, 0, 1, 0, 0, 0, 0], (d 745)] :=
  read_path replay good 746 [46, 745] (by decide)

private theorem path745 : blocks log (d 745) = [[69, 1, 1, 2, 0, 0, 0, 0], (d 711), (d 744)] :=
  read_path replay good 745 [79, 711, 744] (by decide)

theorem address3237 : addressName log (d 3237) = (.str (.str .anonymous "List") "cons") := by
  rw [addressName, path3237 replay good]
  change memberName log [1, 0, 1, 0, 0, 0, 0] (d 836) = _
  rw [memberName, path836 replay good]
  change nameAt log ((blocks log ((blocks log
    (((blocks log (d 835)).tail.find? (fun x =>
      ((blocks log x).headD []).tail == [1, 0, 1, 0, 0, 0, 0])).getD []))[1]?.getD []))[1]?.getD []) = _
  rw [path835 replay good]
  change nameAt log ((blocks log ((blocks log
    (([(d 726), (d 735), (d 746), (d 834)].find? (fun x =>
      ((blocks log x).headD []).tail == [1, 0, 1, 0, 0, 0, 0])).getD []))[1]?.getD []))[1]?.getD []) = _
  rw [List.find?_cons, path726 replay good]
  change nameAt log ((blocks log ((blocks log
    (([(d 735), (d 746), (d 834)].find? (fun x =>
      ((blocks log x).headD []).tail == [1, 0, 1, 0, 0, 0, 0])).getD []))[1]?.getD []))[1]?.getD []) = _
  rw [List.find?_cons, path735 replay good]
  change nameAt log ((blocks log ((blocks log
    (([(d 746), (d 834)].find? (fun x =>
      ((blocks log x).headD []).tail == [1, 0, 1, 0, 0, 0, 0])).getD []))[1]?.getD []))[1]?.getD []) = _
  rw [List.find?_cons, path746 replay good]
  change nameAt log ((blocks log ((blocks log (d 746))[1]?.getD []))[1]?.getD []) = _
  rw [path746 replay good]
  change nameAt log ((blocks log (d 745))[1]?.getD []) = _
  rw [path745 replay good]
  exact (name711 replay good).eq

private theorem path3071 : blocks log (d 3071) = [[54, 0, 0, 0, 0, 0, 0, 0], (d 3070)] :=
  read_path replay good 3071 [15, 3070] (by decide)

private theorem path3070 : blocks log (d 3070) = [[58, 0, 0, 0, 0, 0, 0, 0], (d 3015), (d 3069)] :=
  read_path replay good 3070 [18, 3015, 3069] (by decide)

private theorem path3069 : blocks log (d 3069) = [[61, 3, 0, 0, 0, 0, 0, 0], (d 3020), (d 3031), (d 3068)] :=
  read_path replay good 3069 [86, 3020, 3031, 3068] (by decide)

private theorem path3020 : blocks log (d 3020) = [[59, 0, 0, 0, 0, 0, 0, 0], (d 3019)] :=
  read_path replay good 3020 [41, 3019] (by decide)

private theorem path3019 : blocks log (d 3019) = [[68, 1, 2, 1, 1, 0, 0, 0], (d 3002), (d 3004)] :=
  read_path replay good 3019 [200, 3002, 3004] (by decide)

theorem address3071 : addressName log (d 3071) = (.str .anonymous "Eq") := by
  rw [addressName, path3071 replay good]
  change memberName log [0, 0, 0, 0, 0, 0, 0] (d 3070) = _
  rw [memberName, path3070 replay good]
  change nameAt log ((blocks log ((blocks log
    (((blocks log (d 3069)).tail.find? (fun x =>
      ((blocks log x).headD []).tail == [0, 0, 0, 0, 0, 0, 0])).getD []))[1]?.getD []))[1]?.getD []) = _
  rw [path3069 replay good]
  change nameAt log ((blocks log ((blocks log
    (([(d 3020), (d 3031), (d 3068)].find? (fun x =>
      ((blocks log x).headD []).tail == [0, 0, 0, 0, 0, 0, 0])).getD []))[1]?.getD []))[1]?.getD []) = _
  rw [List.find?_cons, path3020 replay good]
  change nameAt log ((blocks log ((blocks log (d 3020))[1]?.getD []))[1]?.getD []) = _
  rw [path3020 replay good]
  change nameAt log ((blocks log (d 3019))[1]?.getD []) = _
  rw [path3019 replay good]
  exact (name3002 replay good).eq

private theorem path7393 : blocks log (d 7393) = [[49, 1, 0, 0, 0, 0, 0, 0], (d 7386), (d 7389), (d 7392)] :=
  read_path replay good 7393 [97, 7386, 7389, 7392] (by decide)

theorem address7393 : addressName log (d 7393) = (.str .anonymous "eagerReduce") := by
  rw [addressName, path7393 replay good]
  exact (name7386 replay good).eq

private theorem path2398 : blocks log (d 2398) = [[49, 0, 0, 0, 0, 0, 0, 0], (d 2339), (d 1731), (d 2397)] :=
  read_path replay good 2398 [101, 2339, 1731, 2397] (by decide)

theorem address2398 : addressName log (d 2398) = (.str (.str .anonymous "Nat") "add") := by
  rw [addressName, path2398 replay good]
  exact (name2339 replay good).eq

private theorem path4913 : blocks log (d 4913) = [[49, 0, 0, 0, 0, 0, 0, 0], (d 4785), (d 4788), (d 4912)] :=
  read_path replay good 4913 [101, 4785, 4788, 4912] (by decide)

theorem address4913 : addressName log (d 4913) = (.str (.str .anonymous "Nat") "ble") := by
  rw [addressName, path4913 replay good]
  exact (name4785 replay good).eq

private theorem path5831 : blocks log (d 5831) = [[49, 0, 0, 0, 0, 0, 0, 0], (d 5715), (d 4788), (d 5830)] :=
  read_path replay good 5831 [101, 5715, 4788, 5830] (by decide)

theorem address5831 : addressName log (d 5831) = (.str (.str .anonymous "Nat") "beq") := by
  rw [addressName, path5831 replay good]
  exact (name5715 replay good).eq

private theorem path6172 : blocks log (d 6172) = [[49, 0, 0, 0, 0, 0, 0, 0], (d 6126), (d 1731), (d 6171)] :=
  read_path replay good 6172 [101, 6126, 1731, 6171] (by decide)

theorem address6172 : addressName log (d 6172) = (.str (.str .anonymous "Nat") "sub") := by
  rw [addressName, path6172 replay good]
  exact (name6126 replay good).eq

private theorem path2422 : blocks log (d 2422) = [[49, 0, 0, 0, 0, 0, 0, 0], (d 2250), (d 1731), (d 2421)] :=
  read_path replay good 2422 [101, 2250, 1731, 2421] (by decide)

theorem address2422 : addressName log (d 2422) = (.str (.str .anonymous "Nat") "mul") := by
  rw [addressName, path2422 replay good]
  exact (name2250 replay good).eq

private theorem path6797 : blocks log (d 6797) = [[49, 0, 0, 0, 0, 0, 0, 0], (d 5357), (d 1731), (d 6796)] :=
  read_path replay good 6797 [101, 5357, 1731, 6796] (by decide)

theorem address6797 : addressName log (d 6797) = (.str (.str .anonymous "Nat") "div") := by
  rw [addressName, path6797 replay good]
  exact (name5357 replay good).eq

private theorem path6482 : blocks log (d 6482) = [[49, 0, 0, 0, 0, 0, 0, 0], (d 5175), (d 1731), (d 6481)] :=
  read_path replay good 6482 [101, 5175, 1731, 6481] (by decide)

theorem address6482 : addressName log (d 6482) = (.str (.str .anonymous "Nat") "mod") := by
  rw [addressName, path6482 replay good]
  exact (name5175 replay good).eq

private theorem path8132 : blocks log (d 8132) = [[49, 0, 0, 0, 0, 0, 0, 0], (d 7395), (d 1731), (d 8131)] :=
  read_path replay good 8132 [101, 7395, 1731, 8131] (by decide)

theorem address8132 : addressName log (d 8132) = (.str (.str .anonymous "Nat") "gcd") := by
  rw [addressName, path8132 replay good]
  exact (name7395 replay good).eq

private theorem path2445 : blocks log (d 2445) = [[49, 0, 0, 0, 0, 0, 0, 0], (d 1728), (d 1731), (d 2444)] :=
  read_path replay good 2445 [101, 1728, 1731, 2444] (by decide)

theorem address2445 : addressName log (d 2445) = (.str (.str .anonymous "Nat") "pow") := by
  rw [addressName, path2445 replay good]
  exact (name1728 replay good).eq

private theorem path8330 : blocks log (d 8330) = [[49, 0, 0, 0, 0, 0, 0, 0], (d 8134), (d 1731), (d 8329)] :=
  read_path replay good 8330 [101, 8134, 1731, 8329] (by decide)

theorem address8330 : addressName log (d 8330) = (.str (.str .anonymous "Nat") "land") := by
  rw [addressName, path8330 replay good]
  exact (name8134 replay good).eq

private theorem path8336 : blocks log (d 8336) = [[49, 0, 0, 0, 0, 0, 0, 0], (d 8332), (d 1731), (d 8335)] :=
  read_path replay good 8336 [101, 8332, 1731, 8335] (by decide)

theorem address8336 : addressName log (d 8336) = (.str (.str .anonymous "Nat") "lor") := by
  rw [addressName, path8336 replay good]
  exact (name8332 replay good).eq

private theorem path8476 : blocks log (d 8476) = [[49, 0, 0, 0, 0, 0, 0, 0], (d 8338), (d 1731), (d 8475)] :=
  read_path replay good 8476 [101, 8338, 1731, 8475] (by decide)

theorem address8476 : addressName log (d 8476) = (.str (.str .anonymous "Nat") "xor") := by
  rw [addressName, path8476 replay good]
  exact (name8338 replay good).eq

private theorem path8686 : blocks log (d 8686) = [[49, 0, 0, 0, 0, 0, 0, 0], (d 8479), (d 1731), (d 8685)] :=
  read_path replay good 8686 [101, 8479, 1731, 8685] (by decide)

theorem address8686 : addressName log (d 8686) = (.str (.str .anonymous "Nat") "shiftLeft") := by
  rw [addressName, path8686 replay good]
  exact (name8479 replay good).eq

private theorem path8715 : blocks log (d 8715) = [[49, 0, 0, 0, 0, 0, 0, 0], (d 8689), (d 1731), (d 8714)] :=
  read_path replay good 8715 [101, 8689, 1731, 8714] (by decide)

theorem address8715 : addressName log (d 8715) = (.str (.str .anonymous "Nat") "shiftRight") := by
  rw [addressName, path8715 replay good]
  exact (name8689 replay good).eq

private theorem path8721 : blocks log (d 8721) = [[56, 0, 0, 0, 0, 0, 0, 0], (d 8720)] :=
  read_path replay good 8721 [388, 8720] (by decide)

theorem address8721 : addressName log (d 8721) = (.str .anonymous "Quot") := by
  rw [addressName, path8721 replay good]
  rfl

private theorem path8724 : blocks log (d 8724) = [[56, 1, 0, 0, 0, 0, 0, 0], (d 8720)] :=
  read_path replay good 8724 [390, 8720] (by decide)

theorem address8724 : addressName log (d 8724) = (.str (.str .anonymous "Quot") "mk") := by
  rw [addressName, path8724 replay good]
  rfl

private theorem path8728 : blocks log (d 8728) = [[56, 2, 0, 0, 0, 0, 0, 0], (d 8720)] :=
  read_path replay good 8728 [392, 8720] (by decide)

theorem address8728 : addressName log (d 8728) = (.str (.str .anonymous "Quot") "lift") := by
  rw [addressName, path8728 replay good]
  rfl

private theorem path8732 : blocks log (d 8732) = [[56, 3, 0, 0, 0, 0, 0, 0], (d 8720)] :=
  read_path replay good 8732 [394, 8720] (by decide)

theorem address8732 : addressName log (d 8732) = (.str (.str .anonymous "Quot") "ind") := by
  rw [addressName, path8732 replay good]
  rfl

private theorem path8763 : blocks log (d 8763) = [[48, 1, 0, 0, 0, 0, 0, 0], (d 8734), (d 8762)] :=
  read_path replay good 8763 [396, 8734, 8762] (by decide)

theorem address8763 : addressName log (d 8763) = (.str (.str .anonymous "Quot") "sound") := by
  rw [addressName, path8763 replay good]
  exact (name8734 replay good).eq

private theorem path8773 : blocks log (d 8773) = [[49, 1, 0, 0, 0, 0, 0, 0], (d 8766), (d 8769), (d 8772)] :=
  read_path replay good 8773 [97, 8766, 8769, 8772] (by decide)

theorem address8773 : addressName log (d 8773) = (.str .anonymous "optParam") := by
  rw [addressName, path8773 replay good]
  exact (name8766 replay good).eq

private theorem path9649 : blocks log (d 9649) = [[49, 1, 0, 0, 0, 0, 0, 0], (d 8776), (d 9644), (d 9648)] :=
  read_path replay good 9649 [97, 8776, 9644, 9648] (by decide)

theorem address9649 : addressName log (d 9649) = (.str .anonymous "autoParam") := by
  rw [addressName, path9649 replay good]
  exact (name8776 replay good).eq

private theorem path1265 : blocks log (d 1265) = [[49, 1, 0, 0, 0, 0, 0, 0], (d 1258), (d 1261), (d 1264)] :=
  read_path replay good 1265 [97, 1258, 1261, 1264] (by decide)

theorem address1265 : addressName log (d 1265) = (.str .anonymous "outParam") := by
  rw [addressName, path1265 replay good]
  exact (name1258 replay good).eq

private theorem path9655 : blocks log (d 9655) = [[49, 1, 0, 0, 0, 0, 0, 0], (d 9652), (d 1261), (d 1264)] :=
  read_path replay good 9655 [97, 9652, 1261, 1264] (by decide)

theorem address9655 : addressName log (d 9655) = (.str .anonymous "semiOutParam") := by
  rw [addressName, path9655 replay good]
  exact (name9652 replay good).eq

end VLean.EndToEnd.Pins
