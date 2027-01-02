import Proof.J0.AddressHeader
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

private theorem path614 : blocks log (d 614) = [address![54, 0, 0, 0], (d 613)] :=
  read_path replay good 614 [15, 613] (by decide)

private theorem path613 : blocks log (d 613) = [[58, 0, 0, 0, 0, 0, 0, 0], (d 514), (d 612)] :=
  read_path replay good 613 [18, 514, 612] (by decide)

private theorem path612 : blocks log (d 612) = [[61, 4, 0, 0, 0, 0, 0, 0], (d 521), (d 530), (d 538), (d 611)] :=
  read_path replay good 612 [40, 521, 530, 538, 611] (by decide)

private theorem path521 : blocks log (d 521) = [[59, 0, 0, 0, 0, 0, 0, 0], (d 520)] :=
  read_path replay good 521 [41, 520] (by decide)

private theorem path520 : blocks log (d 520) = [[68, 0, 0, 0, 2, 1, 0, 0], (d 495), (d 500)] :=
  read_path replay good 520 [42, 495, 500] (by decide)

theorem address614 : addressName log (d 614) = (.str .anonymous "Nat") := by
  rw [addressName, path614 replay good]
  change memberName log [0, 0, 0, 0, 0, 0, 0] (d 613) = _
  rw [memberName, path613 replay good]
  change nameAt log ((blocks log ((blocks log
    (((blocks log (d 612)).tail.find? (fun x =>
      ((blocks log x).headD []).tail == [0, 0, 0, 0, 0, 0, 0])).getD []))[1]?.getD []))[1]?.getD []) = _
  rw [path612 replay good]
  change nameAt log ((blocks log ((blocks log
    (([(d 521), (d 530), (d 538), (d 611)].find? (fun x =>
      ((blocks log x).headD []).tail == [0, 0, 0, 0, 0, 0, 0])).getD []))[1]?.getD []))[1]?.getD []) = _
  rw [List.find?_cons, path521 replay good]
  change nameAt log ((blocks log ((blocks log (d 521))[1]?.getD []))[1]?.getD []) = _
  rw [path521 replay good]
  change nameAt log ((blocks log (d 520))[1]?.getD []) = _
  rw [path520 replay good]
  exact (name495 replay good).eq

private theorem path616 : blocks log (d 616) = [address![54, 1, 0, 0], (d 613)] :=
  read_path replay good 616 [59, 613] (by decide)

private theorem path530 : blocks log (d 530) = [[59, 1, 0, 0, 0, 0, 0, 0], (d 529)] :=
  read_path replay good 530 [43, 529] (by decide)

private theorem path529 : blocks log (d 529) = [[69, 0, 0, 0, 0, 0, 0, 0], (d 503), (d 528)] :=
  read_path replay good 529 [44, 503, 528] (by decide)

theorem address616 : addressName log (d 616) = (.str (.str .anonymous "Nat") "zero") := by
  rw [addressName, path616 replay good]
  change memberName log [1, 0, 0, 0, 0, 0, 0] (d 613) = _
  rw [memberName, path613 replay good]
  change nameAt log ((blocks log ((blocks log
    (((blocks log (d 612)).tail.find? (fun x =>
      ((blocks log x).headD []).tail == [1, 0, 0, 0, 0, 0, 0])).getD []))[1]?.getD []))[1]?.getD []) = _
  rw [path612 replay good]
  change nameAt log ((blocks log ((blocks log
    (([(d 521), (d 530), (d 538), (d 611)].find? (fun x =>
      ((blocks log x).headD []).tail == [1, 0, 0, 0, 0, 0, 0])).getD []))[1]?.getD []))[1]?.getD []) = _
  rw [List.find?_cons, path521 replay good]
  change nameAt log ((blocks log ((blocks log
    (([(d 530), (d 538), (d 611)].find? (fun x =>
      ((blocks log x).headD []).tail == [1, 0, 0, 0, 0, 0, 0])).getD []))[1]?.getD []))[1]?.getD []) = _
  rw [List.find?_cons, path530 replay good]
  change nameAt log ((blocks log ((blocks log (d 530))[1]?.getD []))[1]?.getD []) = _
  rw [path530 replay good]
  change nameAt log ((blocks log (d 529))[1]?.getD []) = _
  rw [path529 replay good]
  exact (name503 replay good).eq

private theorem path618 : blocks log (d 618) = [address![54, 1, 0, 1], (d 613)] :=
  read_path replay good 618 [60, 613] (by decide)

private theorem path538 : blocks log (d 538) = [[59, 1, 0, 1, 0, 0, 0, 0], (d 537)] :=
  read_path replay good 538 [46, 537] (by decide)

private theorem path537 : blocks log (d 537) = [[69, 0, 0, 1, 0, 0, 0, 0], (d 509), (d 536)] :=
  read_path replay good 537 [47, 509, 536] (by decide)

theorem address618 : addressName log (d 618) = (.str (.str .anonymous "Nat") "succ") := by
  rw [addressName, path618 replay good]
  change memberName log [1, 0, 1, 0, 0, 0, 0] (d 613) = _
  rw [memberName, path613 replay good]
  change nameAt log ((blocks log ((blocks log
    (((blocks log (d 612)).tail.find? (fun x =>
      ((blocks log x).headD []).tail == [1, 0, 1, 0, 0, 0, 0])).getD []))[1]?.getD []))[1]?.getD []) = _
  rw [path612 replay good]
  change nameAt log ((blocks log ((blocks log
    (([(d 521), (d 530), (d 538), (d 611)].find? (fun x =>
      ((blocks log x).headD []).tail == [1, 0, 1, 0, 0, 0, 0])).getD []))[1]?.getD []))[1]?.getD []) = _
  rw [List.find?_cons, path521 replay good]
  change nameAt log ((blocks log ((blocks log
    (([(d 530), (d 538), (d 611)].find? (fun x =>
      ((blocks log x).headD []).tail == [1, 0, 1, 0, 0, 0, 0])).getD []))[1]?.getD []))[1]?.getD []) = _
  rw [List.find?_cons, path530 replay good]
  change nameAt log ((blocks log ((blocks log
    (([(d 538), (d 611)].find? (fun x =>
      ((blocks log x).headD []).tail == [1, 0, 1, 0, 0, 0, 0])).getD []))[1]?.getD []))[1]?.getD []) = _
  rw [List.find?_cons, path538 replay good]
  change nameAt log ((blocks log ((blocks log (d 538))[1]?.getD []))[1]?.getD []) = _
  rw [path538 replay good]
  change nameAt log ((blocks log (d 537))[1]?.getD []) = _
  rw [path537 replay good]
  exact (name509 replay good).eq

private theorem path669 : blocks log (d 669) = [address![54, 1, 0, 1], (d 668)] :=
  read_path replay good 669 [60, 668] (by decide)

private theorem path668 : blocks log (d 668) = [[58, 0, 0, 0, 0, 0, 0, 0], (d 631), (d 667)] :=
  read_path replay good 668 [18, 631, 667] (by decide)

private theorem path667 : blocks log (d 667) = [[61, 4, 0, 0, 0, 0, 0, 0], (d 636), (d 640), (d 644), (d 666)] :=
  read_path replay good 667 [40, 636, 640, 644, 666] (by decide)

private theorem path636 : blocks log (d 636) = [[59, 0, 0, 0, 0, 0, 0, 0], (d 635)] :=
  read_path replay good 636 [41, 635] (by decide)

private theorem path640 : blocks log (d 640) = [[59, 1, 0, 0, 0, 0, 0, 0], (d 639)] :=
  read_path replay good 640 [43, 639] (by decide)

private theorem path644 : blocks log (d 644) = [[59, 1, 0, 1, 0, 0, 0, 0], (d 643)] :=
  read_path replay good 644 [46, 643] (by decide)

private theorem path643 : blocks log (d 643) = [[69, 0, 0, 0, 0, 0, 0, 0], (d 622), (d 528)] :=
  read_path replay good 643 [44, 622, 528] (by decide)

theorem address669 : addressName log (d 669) = (.str (.str .anonymous "Bool") "true") := by
  rw [addressName, path669 replay good]
  change memberName log [1, 0, 1, 0, 0, 0, 0] (d 668) = _
  rw [memberName, path668 replay good]
  change nameAt log ((blocks log ((blocks log
    (((blocks log (d 667)).tail.find? (fun x =>
      ((blocks log x).headD []).tail == [1, 0, 1, 0, 0, 0, 0])).getD []))[1]?.getD []))[1]?.getD []) = _
  rw [path667 replay good]
  change nameAt log ((blocks log ((blocks log
    (([(d 636), (d 640), (d 644), (d 666)].find? (fun x =>
      ((blocks log x).headD []).tail == [1, 0, 1, 0, 0, 0, 0])).getD []))[1]?.getD []))[1]?.getD []) = _
  rw [List.find?_cons, path636 replay good]
  change nameAt log ((blocks log ((blocks log
    (([(d 640), (d 644), (d 666)].find? (fun x =>
      ((blocks log x).headD []).tail == [1, 0, 1, 0, 0, 0, 0])).getD []))[1]?.getD []))[1]?.getD []) = _
  rw [List.find?_cons, path640 replay good]
  change nameAt log ((blocks log ((blocks log
    (([(d 644), (d 666)].find? (fun x =>
      ((blocks log x).headD []).tail == [1, 0, 1, 0, 0, 0, 0])).getD []))[1]?.getD []))[1]?.getD []) = _
  rw [List.find?_cons, path644 replay good]
  change nameAt log ((blocks log ((blocks log (d 644))[1]?.getD []))[1]?.getD []) = _
  rw [path644 replay good]
  change nameAt log ((blocks log (d 643))[1]?.getD []) = _
  rw [path643 replay good]
  exact (name622 replay good).eq

private theorem path670 : blocks log (d 670) = [address![54, 1, 0, 0], (d 668)] :=
  read_path replay good 670 [59, 668] (by decide)

private theorem path639 : blocks log (d 639) = [[69, 0, 0, 0, 0, 0, 0, 0], (d 626), (d 528)] :=
  read_path replay good 639 [44, 626, 528] (by decide)

theorem address670 : addressName log (d 670) = (.str (.str .anonymous "Bool") "false") := by
  rw [addressName, path670 replay good]
  change memberName log [1, 0, 0, 0, 0, 0, 0] (d 668) = _
  rw [memberName, path668 replay good]
  change nameAt log ((blocks log ((blocks log
    (((blocks log (d 667)).tail.find? (fun x =>
      ((blocks log x).headD []).tail == [1, 0, 0, 0, 0, 0, 0])).getD []))[1]?.getD []))[1]?.getD []) = _
  rw [path667 replay good]
  change nameAt log ((blocks log ((blocks log
    (([(d 636), (d 640), (d 644), (d 666)].find? (fun x =>
      ((blocks log x).headD []).tail == [1, 0, 0, 0, 0, 0, 0])).getD []))[1]?.getD []))[1]?.getD []) = _
  rw [List.find?_cons, path636 replay good]
  change nameAt log ((blocks log ((blocks log
    (([(d 640), (d 644), (d 666)].find? (fun x =>
      ((blocks log x).headD []).tail == [1, 0, 0, 0, 0, 0, 0])).getD []))[1]?.getD []))[1]?.getD []) = _
  rw [List.find?_cons, path640 replay good]
  change nameAt log ((blocks log ((blocks log (d 640))[1]?.getD []))[1]?.getD []) = _
  rw [path640 replay good]
  change nameAt log ((blocks log (d 639))[1]?.getD []) = _
  rw [path639 replay good]
  exact (name626 replay good).eq

private theorem path7031 : blocks log (d 7031) = [address![54, 0, 0, 0], (d 7030)] :=
  read_path replay good 7031 [15, 7030] (by decide)

private theorem path7030 : blocks log (d 7030) = [[58, 0, 0, 0, 0, 0, 0, 0], (d 7000), (d 7029)] :=
  read_path replay good 7030 [18, 7000, 7029] (by decide)

private theorem path7029 : blocks log (d 7029) = [[61, 3, 0, 0, 0, 0, 0, 0], (d 7004), (d 7010), (d 7028)] :=
  read_path replay good 7029 [86, 7004, 7010, 7028] (by decide)

private theorem path7004 : blocks log (d 7004) = [[59, 0, 0, 0, 0, 0, 0, 0], (d 7003)] :=
  read_path replay good 7004 [41, 7003] (by decide)

private theorem path7003 : blocks log (d 7003) = [[68, 0, 0, 0, 1, 0, 0, 0], (d 672), (d 500)] :=
  read_path replay good 7003 [171, 672, 500] (by decide)

theorem address7031 : addressName log (d 7031) = (.str .anonymous "String") := by
  rw [addressName, path7031 replay good]
  change memberName log [0, 0, 0, 0, 0, 0, 0] (d 7030) = _
  rw [memberName, path7030 replay good]
  change nameAt log ((blocks log ((blocks log
    (((blocks log (d 7029)).tail.find? (fun x =>
      ((blocks log x).headD []).tail == [0, 0, 0, 0, 0, 0, 0])).getD []))[1]?.getD []))[1]?.getD []) = _
  rw [path7029 replay good]
  change nameAt log ((blocks log ((blocks log
    (([(d 7004), (d 7010), (d 7028)].find? (fun x =>
      ((blocks log x).headD []).tail == [0, 0, 0, 0, 0, 0, 0])).getD []))[1]?.getD []))[1]?.getD []) = _
  rw [List.find?_cons, path7004 replay good]
  change nameAt log ((blocks log ((blocks log (d 7004))[1]?.getD []))[1]?.getD []) = _
  rw [path7004 replay good]
  change nameAt log ((blocks log (d 7003))[1]?.getD []) = _
  rw [path7003 replay good]
  exact (name672 replay good).eq

private theorem path7057 : blocks log (d 7057) = [address![49, 0, 0, 0], (d 7033), (d 7037), (d 7056)] :=
  read_path replay good 7057 [101, 7033, 7037, 7056] (by decide)

theorem address7057 : addressName log (d 7057) = (.str (.str .anonymous "String") "ofList") := by
  rw [addressName, path7057 replay good]
  exact (name7033 replay good).eq

private theorem path2997 : blocks log (d 2997) = [address![54, 0, 0, 0], (d 2996)] :=
  read_path replay good 2997 [15, 2996] (by decide)

private theorem path2996 : blocks log (d 2996) = [[58, 0, 0, 0, 0, 0, 0, 0], (d 2962), (d 2995)] :=
  read_path replay good 2996 [18, 2962, 2995] (by decide)

private theorem path2995 : blocks log (d 2995) = [[61, 3, 0, 0, 0, 0, 0, 0], (d 2966), (d 2973), (d 2994)] :=
  read_path replay good 2995 [86, 2966, 2973, 2994] (by decide)

private theorem path2966 : blocks log (d 2966) = [[59, 0, 0, 0, 0, 0, 0, 0], (d 2965)] :=
  read_path replay good 2966 [41, 2965] (by decide)

private theorem path2965 : blocks log (d 2965) = [[68, 0, 0, 0, 1, 0, 0, 0], (d 2608), (d 500)] :=
  read_path replay good 2965 [171, 2608, 500] (by decide)

theorem address2997 : addressName log (d 2997) = (.str .anonymous "Char") := by
  rw [addressName, path2997 replay good]
  change memberName log [0, 0, 0, 0, 0, 0, 0] (d 2996) = _
  rw [memberName, path2996 replay good]
  change nameAt log ((blocks log ((blocks log
    (((blocks log (d 2995)).tail.find? (fun x =>
      ((blocks log x).headD []).tail == [0, 0, 0, 0, 0, 0, 0])).getD []))[1]?.getD []))[1]?.getD []) = _
  rw [path2995 replay good]
  change nameAt log ((blocks log ((blocks log
    (([(d 2966), (d 2973), (d 2994)].find? (fun x =>
      ((blocks log x).headD []).tail == [0, 0, 0, 0, 0, 0, 0])).getD []))[1]?.getD []))[1]?.getD []) = _
  rw [List.find?_cons, path2966 replay good]
  change nameAt log ((blocks log ((blocks log (d 2966))[1]?.getD []))[1]?.getD []) = _
  rw [path2966 replay good]
  change nameAt log ((blocks log (d 2965))[1]?.getD []) = _
  rw [path2965 replay good]
  exact (name2608 replay good).eq

private theorem path7384 : blocks log (d 7384) = [address![49, 0, 0, 0], (d 7058), (d 7060), (d 7383)] :=
  read_path replay good 7384 [101, 7058, 7060, 7383] (by decide)

theorem address7384 : addressName log (d 7384) = (.str (.str .anonymous "Char") "ofNat") := by
  rw [addressName, path7384 replay good]
  exact (name7058 replay good).eq

private theorem path3204 : blocks log (d 3204) = [address![54, 1, 0, 0], (d 837)] :=
  read_path replay good 3204 [59, 837] (by decide)

private theorem path837 : blocks log (d 837) = [[58, 0, 0, 0, 0, 0, 0, 0], (d 722), (d 836)] :=
  read_path replay good 837 [18, 722, 836] (by decide)

private theorem path836 : blocks log (d 836) = [[61, 4, 0, 0, 0, 0, 0, 0], (d 727), (d 736), (d 747), (d 835)] :=
  read_path replay good 836 [40, 727, 736, 747, 835] (by decide)

private theorem path727 : blocks log (d 727) = [[59, 0, 0, 0, 0, 0, 0, 0], (d 726)] :=
  read_path replay good 727 [41, 726] (by decide)

private theorem path736 : blocks log (d 736) = [[59, 1, 0, 0, 0, 0, 0, 0], (d 735)] :=
  read_path replay good 736 [43, 735] (by decide)

private theorem path735 : blocks log (d 735) = [[69, 1, 1, 0, 0, 0, 0, 0], (d 704), (d 734)] :=
  read_path replay good 735 [78, 704, 734] (by decide)

theorem address3204 : addressName log (d 3204) = (.str (.str .anonymous "List") "nil") := by
  rw [addressName, path3204 replay good]
  change memberName log [1, 0, 0, 0, 0, 0, 0] (d 837) = _
  rw [memberName, path837 replay good]
  change nameAt log ((blocks log ((blocks log
    (((blocks log (d 836)).tail.find? (fun x =>
      ((blocks log x).headD []).tail == [1, 0, 0, 0, 0, 0, 0])).getD []))[1]?.getD []))[1]?.getD []) = _
  rw [path836 replay good]
  change nameAt log ((blocks log ((blocks log
    (([(d 727), (d 736), (d 747), (d 835)].find? (fun x =>
      ((blocks log x).headD []).tail == [1, 0, 0, 0, 0, 0, 0])).getD []))[1]?.getD []))[1]?.getD []) = _
  rw [List.find?_cons, path727 replay good]
  change nameAt log ((blocks log ((blocks log
    (([(d 736), (d 747), (d 835)].find? (fun x =>
      ((blocks log x).headD []).tail == [1, 0, 0, 0, 0, 0, 0])).getD []))[1]?.getD []))[1]?.getD []) = _
  rw [List.find?_cons, path736 replay good]
  change nameAt log ((blocks log ((blocks log (d 736))[1]?.getD []))[1]?.getD []) = _
  rw [path736 replay good]
  change nameAt log ((blocks log (d 735))[1]?.getD []) = _
  rw [path735 replay good]
  exact (name704 replay good).eq

private theorem path3238 : blocks log (d 3238) = [address![54, 1, 0, 1], (d 837)] :=
  read_path replay good 3238 [60, 837] (by decide)

private theorem path747 : blocks log (d 747) = [[59, 1, 0, 1, 0, 0, 0, 0], (d 746)] :=
  read_path replay good 747 [46, 746] (by decide)

private theorem path746 : blocks log (d 746) = [[69, 1, 1, 2, 0, 0, 0, 0], (d 712), (d 745)] :=
  read_path replay good 746 [79, 712, 745] (by decide)

theorem address3238 : addressName log (d 3238) = (.str (.str .anonymous "List") "cons") := by
  rw [addressName, path3238 replay good]
  change memberName log [1, 0, 1, 0, 0, 0, 0] (d 837) = _
  rw [memberName, path837 replay good]
  change nameAt log ((blocks log ((blocks log
    (((blocks log (d 836)).tail.find? (fun x =>
      ((blocks log x).headD []).tail == [1, 0, 1, 0, 0, 0, 0])).getD []))[1]?.getD []))[1]?.getD []) = _
  rw [path836 replay good]
  change nameAt log ((blocks log ((blocks log
    (([(d 727), (d 736), (d 747), (d 835)].find? (fun x =>
      ((blocks log x).headD []).tail == [1, 0, 1, 0, 0, 0, 0])).getD []))[1]?.getD []))[1]?.getD []) = _
  rw [List.find?_cons, path727 replay good]
  change nameAt log ((blocks log ((blocks log
    (([(d 736), (d 747), (d 835)].find? (fun x =>
      ((blocks log x).headD []).tail == [1, 0, 1, 0, 0, 0, 0])).getD []))[1]?.getD []))[1]?.getD []) = _
  rw [List.find?_cons, path736 replay good]
  change nameAt log ((blocks log ((blocks log
    (([(d 747), (d 835)].find? (fun x =>
      ((blocks log x).headD []).tail == [1, 0, 1, 0, 0, 0, 0])).getD []))[1]?.getD []))[1]?.getD []) = _
  rw [List.find?_cons, path747 replay good]
  change nameAt log ((blocks log ((blocks log (d 747))[1]?.getD []))[1]?.getD []) = _
  rw [path747 replay good]
  change nameAt log ((blocks log (d 746))[1]?.getD []) = _
  rw [path746 replay good]
  exact (name712 replay good).eq

private theorem path3072 : blocks log (d 3072) = [address![54, 0, 0, 0], (d 3071)] :=
  read_path replay good 3072 [15, 3071] (by decide)

private theorem path3071 : blocks log (d 3071) = [[58, 0, 0, 0, 0, 0, 0, 0], (d 3016), (d 3070)] :=
  read_path replay good 3071 [18, 3016, 3070] (by decide)

private theorem path3070 : blocks log (d 3070) = [[61, 3, 0, 0, 0, 0, 0, 0], (d 3021), (d 3032), (d 3069)] :=
  read_path replay good 3070 [86, 3021, 3032, 3069] (by decide)

private theorem path3021 : blocks log (d 3021) = [[59, 0, 0, 0, 0, 0, 0, 0], (d 3020)] :=
  read_path replay good 3021 [41, 3020] (by decide)

private theorem path3020 : blocks log (d 3020) = [[68, 1, 2, 1, 1, 0, 0, 0], (d 3003), (d 3005)] :=
  read_path replay good 3020 [201, 3003, 3005] (by decide)

theorem address3072 : addressName log (d 3072) = (.str .anonymous "Eq") := by
  rw [addressName, path3072 replay good]
  change memberName log [0, 0, 0, 0, 0, 0, 0] (d 3071) = _
  rw [memberName, path3071 replay good]
  change nameAt log ((blocks log ((blocks log
    (((blocks log (d 3070)).tail.find? (fun x =>
      ((blocks log x).headD []).tail == [0, 0, 0, 0, 0, 0, 0])).getD []))[1]?.getD []))[1]?.getD []) = _
  rw [path3070 replay good]
  change nameAt log ((blocks log ((blocks log
    (([(d 3021), (d 3032), (d 3069)].find? (fun x =>
      ((blocks log x).headD []).tail == [0, 0, 0, 0, 0, 0, 0])).getD []))[1]?.getD []))[1]?.getD []) = _
  rw [List.find?_cons, path3021 replay good]
  change nameAt log ((blocks log ((blocks log (d 3021))[1]?.getD []))[1]?.getD []) = _
  rw [path3021 replay good]
  change nameAt log ((blocks log (d 3020))[1]?.getD []) = _
  rw [path3020 replay good]
  exact (name3003 replay good).eq

private theorem path7394 : blocks log (d 7394) = [address![49, 1, 0, 0], (d 7387), (d 7390), (d 7393)] :=
  read_path replay good 7394 [97, 7387, 7390, 7393] (by decide)

theorem address7394 : addressName log (d 7394) = (.str .anonymous "eagerReduce") := by
  rw [addressName, path7394 replay good]
  exact (name7387 replay good).eq

private theorem path2399 : blocks log (d 2399) = [address![49, 0, 0, 0], (d 2340), (d 1732), (d 2398)] :=
  read_path replay good 2399 [101, 2340, 1732, 2398] (by decide)

theorem address2399 : addressName log (d 2399) = (.str (.str .anonymous "Nat") "add") := by
  rw [addressName, path2399 replay good]
  exact (name2340 replay good).eq

private theorem path4914 : blocks log (d 4914) = [address![49, 0, 0, 0], (d 4786), (d 4789), (d 4913)] :=
  read_path replay good 4914 [101, 4786, 4789, 4913] (by decide)

theorem address4914 : addressName log (d 4914) = (.str (.str .anonymous "Nat") "ble") := by
  rw [addressName, path4914 replay good]
  exact (name4786 replay good).eq

private theorem path5832 : blocks log (d 5832) = [address![49, 0, 0, 0], (d 5716), (d 4789), (d 5831)] :=
  read_path replay good 5832 [101, 5716, 4789, 5831] (by decide)

theorem address5832 : addressName log (d 5832) = (.str (.str .anonymous "Nat") "beq") := by
  rw [addressName, path5832 replay good]
  exact (name5716 replay good).eq

private theorem path6173 : blocks log (d 6173) = [address![49, 0, 0, 0], (d 6127), (d 1732), (d 6172)] :=
  read_path replay good 6173 [101, 6127, 1732, 6172] (by decide)

theorem address6173 : addressName log (d 6173) = (.str (.str .anonymous "Nat") "sub") := by
  rw [addressName, path6173 replay good]
  exact (name6127 replay good).eq

private theorem path2423 : blocks log (d 2423) = [address![49, 0, 0, 0], (d 2251), (d 1732), (d 2422)] :=
  read_path replay good 2423 [101, 2251, 1732, 2422] (by decide)

theorem address2423 : addressName log (d 2423) = (.str (.str .anonymous "Nat") "mul") := by
  rw [addressName, path2423 replay good]
  exact (name2251 replay good).eq

private theorem path6798 : blocks log (d 6798) = [address![49, 0, 0, 0], (d 5358), (d 1732), (d 6797)] :=
  read_path replay good 6798 [101, 5358, 1732, 6797] (by decide)

theorem address6798 : addressName log (d 6798) = (.str (.str .anonymous "Nat") "div") := by
  rw [addressName, path6798 replay good]
  exact (name5358 replay good).eq

private theorem path6483 : blocks log (d 6483) = [address![49, 0, 0, 0], (d 5176), (d 1732), (d 6482)] :=
  read_path replay good 6483 [101, 5176, 1732, 6482] (by decide)

theorem address6483 : addressName log (d 6483) = (.str (.str .anonymous "Nat") "mod") := by
  rw [addressName, path6483 replay good]
  exact (name5176 replay good).eq

private theorem path8133 : blocks log (d 8133) = [address![49, 0, 0, 0], (d 7396), (d 1732), (d 8132)] :=
  read_path replay good 8133 [101, 7396, 1732, 8132] (by decide)

theorem address8133 : addressName log (d 8133) = (.str (.str .anonymous "Nat") "gcd") := by
  rw [addressName, path8133 replay good]
  exact (name7396 replay good).eq

private theorem path2446 : blocks log (d 2446) = [address![49, 0, 0, 0], (d 1729), (d 1732), (d 2445)] :=
  read_path replay good 2446 [101, 1729, 1732, 2445] (by decide)

theorem address2446 : addressName log (d 2446) = (.str (.str .anonymous "Nat") "pow") := by
  rw [addressName, path2446 replay good]
  exact (name1729 replay good).eq

private theorem path8331 : blocks log (d 8331) = [address![49, 0, 0, 0], (d 8135), (d 1732), (d 8330)] :=
  read_path replay good 8331 [101, 8135, 1732, 8330] (by decide)

theorem address8331 : addressName log (d 8331) = (.str (.str .anonymous "Nat") "land") := by
  rw [addressName, path8331 replay good]
  exact (name8135 replay good).eq

private theorem path8337 : blocks log (d 8337) = [address![49, 0, 0, 0], (d 8333), (d 1732), (d 8336)] :=
  read_path replay good 8337 [101, 8333, 1732, 8336] (by decide)

theorem address8337 : addressName log (d 8337) = (.str (.str .anonymous "Nat") "lor") := by
  rw [addressName, path8337 replay good]
  exact (name8333 replay good).eq

private theorem path8477 : blocks log (d 8477) = [address![49, 0, 0, 0], (d 8339), (d 1732), (d 8476)] :=
  read_path replay good 8477 [101, 8339, 1732, 8476] (by decide)

theorem address8477 : addressName log (d 8477) = (.str (.str .anonymous "Nat") "xor") := by
  rw [addressName, path8477 replay good]
  exact (name8339 replay good).eq

private theorem path8687 : blocks log (d 8687) = [address![49, 0, 0, 0], (d 8480), (d 1732), (d 8686)] :=
  read_path replay good 8687 [101, 8480, 1732, 8686] (by decide)

theorem address8687 : addressName log (d 8687) = (.str (.str .anonymous "Nat") "shiftLeft") := by
  rw [addressName, path8687 replay good]
  exact (name8480 replay good).eq

private theorem path8716 : blocks log (d 8716) = [address![49, 0, 0, 0], (d 8690), (d 1732), (d 8715)] :=
  read_path replay good 8716 [101, 8690, 1732, 8715] (by decide)

theorem address8716 : addressName log (d 8716) = (.str (.str .anonymous "Nat") "shiftRight") := by
  rw [addressName, path8716 replay good]
  exact (name8690 replay good).eq

private theorem path8722 : blocks log (d 8722) = [address![56, 0, 0, 0], (d 8721)] :=
  read_path replay good 8722 [389, 8721] (by decide)

theorem address8722 : addressName log (d 8722) = (.str .anonymous "Quot") := by
  rw [addressName, path8722 replay good]
  rfl

private theorem path8725 : blocks log (d 8725) = [address![56, 1, 0, 0], (d 8721)] :=
  read_path replay good 8725 [391, 8721] (by decide)

theorem address8725 : addressName log (d 8725) = (.str (.str .anonymous "Quot") "mk") := by
  rw [addressName, path8725 replay good]
  rfl

private theorem path8729 : blocks log (d 8729) = [address![56, 2, 0, 0], (d 8721)] :=
  read_path replay good 8729 [393, 8721] (by decide)

theorem address8729 : addressName log (d 8729) = (.str (.str .anonymous "Quot") "lift") := by
  rw [addressName, path8729 replay good]
  rfl

private theorem path8733 : blocks log (d 8733) = [address![56, 3, 0, 0], (d 8721)] :=
  read_path replay good 8733 [395, 8721] (by decide)

theorem address8733 : addressName log (d 8733) = (.str (.str .anonymous "Quot") "ind") := by
  rw [addressName, path8733 replay good]
  rfl

private theorem path8764 : blocks log (d 8764) = [address![48, 1, 0, 0], (d 8735), (d 8763)] :=
  read_path replay good 8764 [397, 8735, 8763] (by decide)

theorem address8764 : addressName log (d 8764) = (.str (.str .anonymous "Quot") "sound") := by
  rw [addressName, path8764 replay good]
  exact (name8735 replay good).eq

private theorem path8774 : blocks log (d 8774) = [address![49, 1, 0, 0], (d 8767), (d 8770), (d 8773)] :=
  read_path replay good 8774 [97, 8767, 8770, 8773] (by decide)

theorem address8774 : addressName log (d 8774) = (.str .anonymous "optParam") := by
  rw [addressName, path8774 replay good]
  exact (name8767 replay good).eq

private theorem path9650 : blocks log (d 9650) = [address![49, 1, 0, 0], (d 8777), (d 9645), (d 9649)] :=
  read_path replay good 9650 [97, 8777, 9645, 9649] (by decide)

theorem address9650 : addressName log (d 9650) = (.str .anonymous "autoParam") := by
  rw [addressName, path9650 replay good]
  exact (name8777 replay good).eq

private theorem path1266 : blocks log (d 1266) = [address![49, 1, 0, 0], (d 1259), (d 1262), (d 1265)] :=
  read_path replay good 1266 [97, 1259, 1262, 1265] (by decide)

theorem address1266 : addressName log (d 1266) = (.str .anonymous "outParam") := by
  rw [addressName, path1266 replay good]
  exact (name1259 replay good).eq

private theorem path9656 : blocks log (d 9656) = [address![49, 1, 0, 0], (d 9653), (d 1262), (d 1265)] :=
  read_path replay good 9656 [97, 9653, 1262, 1265] (by decide)

theorem address9656 : addressName log (d 9656) = (.str .anonymous "semiOutParam") := by
  rw [addressName, path9656 replay good]
  exact (name9653 replay good).eq

end VLean.EndToEnd.Pins
