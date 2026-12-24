import Proof.K.GroupedExport.Chain

/-! The recursor of a family member. Its own row computes the head of
the interface and starts bus 71. Each constructor row of the same AIR
absorbs the digest of one rule and counts it. The recursor's row
requests the state after the last rule. The fixed fields of the bus
include the recursor's Slot index, so the head belongs to the record
that the provider row reads. -/

set_option autoImplicit false
namespace VLean.K.GroupedExport.Family
open Swirl J0 Expressions ExportCore

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

/-- The head of the recursor, under selector 0 of AIR 212. -/
def head : Plan :=
  ⟨70, 112, 235, [c 223, c 114, c 26, c 163, c 86, c 66], 528, 241, 236, 520, 111⟩

/-- The fields of the family that every message of a chain repeats, in
the columns of the recursor's row. The eighth is the recursor's Slot
index. -/
def headKey : List Swirl.Expr :=
  [c 22, c 296, c 219, c 348, c 226, c 202, c 29, c 233, c 89, c 216, c 62, c 159, c 334, c 92,
    c 166, c 269, c 287, c 117, c 124, c 11, c 257, c 372, c 114] ++ (Limbs.row 425).exprs

/-- The same fields in the columns of a constructor's row. -/
def stepKey : List Swirl.Expr :=
  [c 31, c 338, c 279, c 409, c 286, c 259, c 38, c 293, c 148, c 269, c 96, c 243, c 402,
    c 151, c 250, c 320, c 329, c 199, c 206, c 20, c 317, c 424, c 266] ++ (Limbs.row 431).exprs

def start : Site :=
  ⟨212, 0, ⟨71, headKey ++ [k 0, c 552, k 0, k 1, k 1] ++ (Limbs.row 512).exprs ++
      (Limbs.row 544).exprs, .neg (c 765), 0⟩,
    fun a => head.head a 0 && a.interactions.any (bindsSlot a 0 233 235 236)⟩

/-- A constructor row requests the message with its own rule index. -/
def request : Interaction :=
  ⟨71, stepKey ++ [c 163, c 497, c 478, c 479, c 480] ++ (Limbs.row 481).exprs ++
    (Limbs.row 489).exprs, c 1, 1⟩

def next : Site :=
  ⟨212, 1, ⟨71, stepKey ++ [.add (k 1) (c 163), c 570,
      .add (.add (c 160) (c 478)) (.mul (c 566) (k (-1))), c 567, c 568] ++
      (Limbs.row 514).exprs ++ (Limbs.row 556).exprs, .neg (c 784), 0⟩,
    fun a => stepRegisters a request 1 489 548 556 &&
      Range.splitMatches a (c 1) (c 163) (c 164) (c 165)⟩

def sites : List Site := [start, next]

/-- The recursor's row requests the state after the last rule. Its Slot
record has the arity in column 235 and the type index in column 236. -/
def ending : Nat → Nat → Option Ending
  | 212, 159 => some ⟨⟨71, headKey ++ [c 66, c 435, c 406, c 407, c 408] ++
      (Limbs.row 409).exprs ++ (Limbs.row 417).exprs, c 0, 1⟩, 44, 235, 236⟩
  | _, _ => none

def keyed (e : Ending) (route : Route) : Bool :=
  e.request.bus == 71 && e.request.message[7]? == some (c route.occurrence)

def checkInventory (key : OracleCircuit) : Bool :=
  checkBus 71 sites key && checkEndings ending keyed key

/- Executable check against the decoded production fixture. -/
#guard Generated.candidateCircuit.any checkInventory

/- The head and the ending use the columns of the provider's own plan. -/
example : (plan 212 159).any (fun p => p.arity == 235 && p.typeIndex == 236 && p.state == 528 &&
    p.typeDigest == 520 && p.header == 112 && p.name == 241 && p.hash == 111 && p.tag == 70) =
  true := by decide

def fixed (m : List F) : List F := m.take 31
def rank (m : List F) : Nat := (m.getD 31 0).val
def state (m : List F) : Digest := m.drop 44

private theorem parts {xs ys d s : List F} {p : F} (hx : xs.length = 31) (hy : ys.length = 4)
    (hd : d.length = 8) :
    fixed (xs ++ p :: ys ++ d ++ s) = xs ∧ rank (xs ++ p :: ys ++ d ++ s) = p.val ∧
      state (xs ++ p :: ys ++ d ++ s) = s := by
  refine ⟨?_, ?_, ?_⟩
  · rw [fixed, List.append_assoc, List.append_assoc]
    exact List.take_left' hx
  · rw [rank, List.append_assoc, List.append_assoc, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by omega), hx]
    rfl
  · rw [state]
    exact List.drop_left' (by simp [hx, hy, hd])

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event} {log : Log}
  {a : Air} {r : Frame} {out : List Event}

/-- A message on bus 71 starts a chain, or follows the requested message
of the previous rule index by one rule. -/
theorem step (batch : Batch key params pvs heights traces events)
    (guard : checkBus 71 sites key = true) (compress : UnitCompressLogged log events)
    (message : List F) (sent : ((71, message), (1 : F)) ∈ events) :
    Origin key params events start message ∨
      ∃ prior rule, ((71, prior), (1 : F)) ∈ events ∧ rank prior < rank message ∧
        fixed prior = fixed message ∧ (⟨state prior, rule, state message⟩ : Call) ∈ log := by
  obtain ⟨s, listed, a, r, out, answer, eq⟩ := site_of_request batch guard (by decide) sent
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl
  · exact .inl ⟨a, r, out, answer, eq⟩
  right
  have inv : (stepRegisters a request 1 489 548 556 &&
      Range.splitMatches a (c 1) (c 163) (c 164) (c 165)) = true := answer.checked
  obtain ⟨registers, split⟩ := Bool.and_eq_true_iff.mp inv
  have live : cell r.cur 1 = 1 := answer.live
  obtain ⟨earlier, call⟩ := step_of_row registers answer.accepted answer.included live compress
  have bound : (cell r.cur 163).val < 2 ^ 28 :=
    (Range.split_of_row batch.bounds answer.accepted answer.included split live).2
  have width : (stepKey.map (total params r)).length = 31 := by simp [stepKey, Limbs.exprs]
  have provided : message = stepKey.map (total params r) ++
      (1 + cell r.cur 163) :: [cell r.cur 570, cell r.cur 160 + cell r.cur 478 +
        cell r.cur 566 * (-1), cell r.cur 567, cell r.cur 568] ++ rowDigest r 514 ++
        rowDigest r 556 := by
    rw [← eq]
    simp only [next, List.map_append, List.map_cons, List.map_nil, total, rowDigest,
      Limbs.exprs, List.map_map, Function.comp_def]
  have requested : request.message.map (total params r) = stepKey.map (total params r) ++
      cell r.cur 163 :: [cell r.cur 497, cell r.cur 478, cell r.cur 479, cell r.cur 480] ++
        rowDigest r 481 ++ rowDigest r 489 := by
    simp only [request, List.map_append, List.map_cons, List.map_nil, total, rowDigest,
      Limbs.exprs, List.map_map, Function.comp_def]
  have now := parts (xs := stepKey.map (total params r)) (p := 1 + cell r.cur 163)
    (ys := [cell r.cur 570, cell r.cur 160 + cell r.cur 478 + cell r.cur 566 * (-1),
      cell r.cur 567, cell r.cur 568]) (d := rowDigest r 514) (s := rowDigest r 556)
    width rfl (by simp [rowDigest])
  have past := parts (xs := stepKey.map (total params r)) (p := cell r.cur 163)
    (ys := [cell r.cur 497, cell r.cur 478, cell r.cur 479, cell r.cur 480])
    (d := rowDigest r 481) (s := rowDigest r 489) width rfl (by simp [rowDigest])
  refine ⟨_, rowDigest r 548, earlier, ?_, ?_, ?_⟩
  · rw [requested, provided, now.2.1, past.2.1, valAddOne bound]
    omega
  · rw [requested, provided, now.1, past.1]
  · rw [requested, provided, now.2.2, past.2.2]
    exact call

variable {route : Route} {bus : Nat} {occurrence : F} {core : Digest} {e : Ending}

/-- The export of a family member's recursor opens to the head of its
interface followed by the rules of its constructors. The arity and the
type index are those of the provider row's Slot record. -/
theorem member (batch : Batch key params pvs heights traces events)
    (inv : checkInventory key = true) (airMem : a ∈ key.circuit.airs)
    (provider : ProviderRow route a params r out events bus occurrence core)
    (ended : ending route.air route.register = some e)
    (compress : UnitCompressLogged log events) :
    Member log events (route.entry params r).info (cell r.cur e.arity)
      (cell r.cur e.typeIndex) := by
  simp only [checkInventory, Bool.and_eq_true] at inv
  obtain ⟨checked, field⟩ := ending_of_provider inv.2 airMem provider ended
  simp only [keyed, Bool.and_eq_true, beq_iff_eq] at field
  obtain ⟨sent, info⟩ := Ending.sent checked provider
  rw [field.1] at sent
  obtain ⟨origin, rules, ⟨a0, r0, out0, answer, eq0⟩, unchanged, chain⟩ :=
    chain_of_local rank fixed state (Origin key params events start)
      (step batch inv.1 compress) sent
  have checked0 : (head.head a0 0 && a0.interactions.any (bindsSlot a0 0 233 235 236)) = true :=
    answer.checked
  obtain ⟨headed, bound⟩ := Bool.and_eq_true_iff.mp checked0
  obtain ⟨slot0, mem0, binds0⟩ := List.any_eq_true.mp bound
  obtain ⟨kind0, rest0, _, _, sent0⟩ :=
    slot_of_row mem0 binds0 answer.accepted answer.included answer.live
  obtain ⟨kind, rest, sentSlot, _⟩ := Ending.slot checked provider
  have left : (fixed origin)[7]? = some (cell r0.cur 233) := by rw [← eq0]; rfl
  have right : (fixed (e.request.message.map (total params r)))[7]? =
      some (cell r.cur route.occurrence) := by
    simp only [fixed, List.getElem?_take, List.getElem?_map, field.2]
    rfl
  have id : cell r0.cur 233 = cell r.cur route.occurrence := by
    rw [unchanged, right] at left
    exact (Option.some.inj left).symm
  rw [id] at sent0
  have first : state origin = rowDigest r0 544 := by rw [← eq0]; rfl
  have last : state (e.request.message.map (total params r)) = (route.entry params r).info := by
    rw [← info]
    have at44 : e.stateAt = 44 := by
      unfold ending at ended
      split at ended <;> first | contradiction | (cases ended; rfl)
    rw [at44]
    rfl
  rw [first, last] at chain
  exact member_of_chain batch
    (head_of_row headed answer.accepted answer.included answer.live compress) rfl sent0
    sentSlot chain

/-- The provider row's Slot record for the recursor, with the exported address. -/
theorem slot_of_provider (inv : checkInventory key = true) (airMem : a ∈ key.circuit.airs)
    (provider : ProviderRow route a params r out events bus occurrence core)
    (ended : ending route.air route.register = some e) :
    ∃ (kind : F) (rest : List F),
      ((7, cell r.cur route.occurrence :: kind :: cell r.cur e.arity ::
        cell r.cur e.typeIndex :: rest), (1 : F)) ∈ events ∧
      rest.drop 12 = (route.entry params r).address := by
  simp only [checkInventory, Bool.and_eq_true] at inv
  exact Ending.slot (ending_of_provider inv.2 airMem provider ended).1 provider

end VLean.K.GroupedExport.Family
