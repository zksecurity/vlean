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
  (470, [12]),
  (494, [34, 470]),
  (502, [37, 494]),
  (508, [39, 494]),
  (519, [42, 494, 499]),
  (520, [41, 519]),
  (528, [44, 502, 527]),
  (529, [43, 528]),
  (536, [47, 508, 535]),
  (537, [46, 536]),
  (611, [40, 520, 529, 537, 610]),
  (612, [18, 513, 611]),
  (613, [15, 612]),
  (615, [59, 612]),
  (617, [60, 612]),
  (620, [62, 470]),
  (621, [61, 620]),
  (625, [63, 620]),
  (635, [41, 634]),
  (638, [44, 625, 527]),
  (639, [43, 638]),
  (642, [44, 621, 527]),
  (643, [46, 642]),
  (666, [40, 635, 639, 643, 665]),
  (667, [18, 630, 666]),
  (668, [60, 667]),
  (669, [59, 667]),
  (671, [65, 470]),
  (699, [74, 470]),
  (703, [75, 699]),
  (711, [76, 699]),
  (726, [41, 725]),
  (734, [78, 703, 733]),
  (735, [43, 734]),
  (745, [79, 711, 744]),
  (746, [46, 745]),
  (835, [40, 726, 735, 746, 834]),
  (836, [18, 721, 835]),
  (1258, [116, 470, 117]),
  (1265, [97, 1258, 1261, 1264]),
  (1728, [133, 494]),
  (2250, [165, 494]),
  (2339, [166, 494]),
  (2398, [101, 2339, 1731, 2397]),
  (2422, [101, 2250, 1731, 2421]),
  (2445, [101, 1728, 1731, 2444]),
  (2607, [175, 470]),
  (2964, [170, 2607, 499]),
  (2965, [41, 2964]),
  (2994, [86, 2965, 2972, 2993]),
  (2995, [18, 2961, 2994]),
  (2996, [15, 2995]),
  (3002, [199, 470]),
  (3019, [200, 3002, 3004]),
  (3020, [41, 3019]),
  (3069, [86, 3020, 3031, 3068]),
  (3070, [18, 3015, 3069]),
  (3071, [15, 3070]),
  (3203, [59, 836]),
  (3237, [60, 836]),
  (4785, [247, 494]),
  (4913, [101, 4785, 4788, 4912]),
  (5175, [257, 494]),
  (5357, [263, 494]),
  (5715, [274, 494]),
  (5831, [101, 5715, 4788, 5830]),
  (6126, [282, 494]),
  (6172, [101, 6126, 1731, 6171]),
  (6482, [101, 5175, 1731, 6481]),
  (6797, [101, 5357, 1731, 6796]),
  (7002, [170, 671, 499]),
  (7003, [41, 7002]),
  (7028, [86, 7003, 7009, 7027]),
  (7029, [18, 6999, 7028]),
  (7030, [15, 7029]),
  (7032, [318, 671]),
  (7056, [101, 7032, 7036, 7055]),
  (7057, [153, 2607]),
  (7383, [101, 7057, 7059, 7382]),
  (7386, [344, 470, 345]),
  (7393, [97, 7386, 7389, 7392]),
  (7395, [346, 494]),
  (8132, [101, 7395, 1731, 8131]),
  (8134, [365, 494]),
  (8330, [101, 8134, 1731, 8329]),
  (8332, [370, 494]),
  (8336, [101, 8332, 1731, 8335]),
  (8338, [371, 494]),
  (8476, [101, 8338, 1731, 8475]),
  (8479, [377, 494, 378]),
  (8686, [101, 8479, 1731, 8685]),
  (8689, [385, 494, 386]),
  (8715, [101, 8689, 1731, 8714]),
  (8717, [387, 470]),
  (8721, [388, 8720]),
  (8722, [71, 8717]),
  (8724, [390, 8720]),
  (8726, [391, 8717]),
  (8728, [392, 8720]),
  (8730, [393, 8717]),
  (8732, [394, 8720]),
  (8734, [395, 8717]),
  (8763, [396, 8734, 8762]),
  (8766, [397, 470, 117]),
  (8773, [97, 8766, 8769, 8772]),
  (8776, [398, 470, 399]),
  (9649, [97, 8776, 9644, 9648]),
  (9652, [455, 470, 456]),
  (9655, [97, 9652, 1261, 1264])]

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
  | n, r :: rest => 459 ≤ n && (step (n - 459)).any fun e =>
    e.2 == r && check step e.1 rest

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
theorem checked :
    paths.all (fun e => check (fun i => SetupData.steps.toList[i]?) e.1 e.2.reverse) = true := by
  rw [SetupData.steps, Array.toList_flatten, flat]
  decide

end VLean.EndToEnd.Pins
