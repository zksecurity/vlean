import Proof.K.Slot.Reserved.Setup
import Proof.K.Expressions.Digest

/-! The projection of the setup transcript needed for reserved names.
Each row gives the output node and its sequence of absorbed inputs.
The reduction below checks every edge against the generated setup. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Pins
open Swirl K J0
open K.Expressions (blocks blocks_of_absorb)

def paths : List (Nat × List Nat) := [
  (471, [12]),
  (495, [34, 471]),
  (503, [37, 495]),
  (509, [39, 495]),
  (520, [42, 495, 500]),
  (521, [41, 520]),
  (529, [44, 503, 528]),
  (530, [43, 529]),
  (537, [47, 509, 536]),
  (538, [46, 537]),
  (612, [40, 521, 530, 538, 611]),
  (613, [18, 514, 612]),
  (614, [15, 613]),
  (616, [59, 613]),
  (618, [60, 613]),
  (621, [62, 471]),
  (622, [61, 621]),
  (626, [63, 621]),
  (636, [41, 635]),
  (639, [44, 626, 528]),
  (640, [43, 639]),
  (643, [44, 622, 528]),
  (644, [46, 643]),
  (667, [40, 636, 640, 644, 666]),
  (668, [18, 631, 667]),
  (669, [60, 668]),
  (670, [59, 668]),
  (672, [65, 471]),
  (700, [74, 471]),
  (704, [75, 700]),
  (712, [76, 700]),
  (727, [41, 726]),
  (735, [78, 704, 734]),
  (736, [43, 735]),
  (746, [79, 712, 745]),
  (747, [46, 746]),
  (836, [40, 727, 736, 747, 835]),
  (837, [18, 722, 836]),
  (1259, [116, 471, 117]),
  (1266, [97, 1259, 1262, 1265]),
  (1729, [133, 495]),
  (2251, [166, 495]),
  (2340, [167, 495]),
  (2399, [101, 2340, 1732, 2398]),
  (2423, [101, 2251, 1732, 2422]),
  (2446, [101, 1729, 1732, 2445]),
  (2608, [176, 471]),
  (2965, [171, 2608, 500]),
  (2966, [41, 2965]),
  (2995, [86, 2966, 2973, 2994]),
  (2996, [18, 2962, 2995]),
  (2997, [15, 2996]),
  (3003, [200, 471]),
  (3020, [201, 3003, 3005]),
  (3021, [41, 3020]),
  (3070, [86, 3021, 3032, 3069]),
  (3071, [18, 3016, 3070]),
  (3072, [15, 3071]),
  (3204, [59, 837]),
  (3238, [60, 837]),
  (4786, [248, 495]),
  (4914, [101, 4786, 4789, 4913]),
  (5176, [258, 495]),
  (5358, [264, 495]),
  (5716, [275, 495]),
  (5832, [101, 5716, 4789, 5831]),
  (6127, [283, 495]),
  (6173, [101, 6127, 1732, 6172]),
  (6483, [101, 5176, 1732, 6482]),
  (6798, [101, 5358, 1732, 6797]),
  (7003, [171, 672, 500]),
  (7004, [41, 7003]),
  (7029, [86, 7004, 7010, 7028]),
  (7030, [18, 7000, 7029]),
  (7031, [15, 7030]),
  (7033, [319, 672]),
  (7057, [101, 7033, 7037, 7056]),
  (7058, [154, 2608]),
  (7384, [101, 7058, 7060, 7383]),
  (7387, [345, 471, 346]),
  (7394, [97, 7387, 7390, 7393]),
  (7396, [347, 495]),
  (8133, [101, 7396, 1732, 8132]),
  (8135, [366, 495]),
  (8331, [101, 8135, 1732, 8330]),
  (8333, [371, 495]),
  (8337, [101, 8333, 1732, 8336]),
  (8339, [372, 495]),
  (8477, [101, 8339, 1732, 8476]),
  (8480, [378, 495, 379]),
  (8687, [101, 8480, 1732, 8686]),
  (8690, [386, 495, 387]),
  (8716, [101, 8690, 1732, 8715]),
  (8718, [388, 471]),
  (8722, [389, 8721]),
  (8723, [71, 8718]),
  (8725, [391, 8721]),
  (8727, [392, 8718]),
  (8729, [393, 8721]),
  (8731, [394, 8718]),
  (8733, [395, 8721]),
  (8735, [396, 8718]),
  (8764, [397, 8735, 8763]),
  (8767, [398, 471, 117]),
  (8774, [97, 8767, 8770, 8773]),
  (8777, [399, 471, 400]),
  (9650, [97, 8777, 9645, 9649]),
  (9653, [456, 471, 457]),
  (9656, [97, 9653, 1262, 1265])]

/-- Use the generated chunks during reduction so that a late lookup
does not recurse through every previous compression. -/
private def fetch : List (List (Nat × Nat)) → Nat → Option (Nat × Nat)
  | [], _ => none
  | chunk :: chunks, i =>
    if i < chunk.length then chunk[i]? else fetch chunks (i - chunk.length)

private theorem flat (cs : List (List (Nat × Nat))) : (fun i => cs.flatten[i]?) = fetch cs := by
  funext i
  induction cs generalizing i with
  | nil => simp [fetch]
  | cons c cs ih =>
    rw [List.flatten_cons, fetch]
    split
    · exact List.getElem?_append_left (by assumption)
    · rw [List.getElem?_append_right (by omega)]
      exact ih _

def check (step : Nat → Option (Nat × Nat)) : Nat → List Nat → Bool
  | n, [] => n == 0
  | n, r :: rest => 460 ≤ n && (step (n - 460)).any fun e =>
    e.2 == r && check step e.1 rest

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
theorem checked :
    paths.all (fun e => check (fun i => SetupData.steps.toList[i]?) e.1 e.2.reverse) = true := by
  rw [SetupData.steps, Array.toList_flatten, flat]
  decide

end VLean.EndToEnd.Pins
