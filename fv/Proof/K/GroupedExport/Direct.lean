import Proof.K.GroupedExport.Chain
import Proof.K.GroupedExport.Meaning

/-! Recursors of the direct families. The row that admits the family
computes the head of the recursor's interface and starts bus 51. Each
constructor row of AIR 214 absorbs the digest of its rule. The
recursor's provider row requests the last state. The recursor's Slot
index is a fixed field of the bus, so the head row and the provider row
read the same record. -/

set_option autoImplicit false
namespace VLean.K.GroupedExport.Direct
open Swirl J0 Expressions ExportCore

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

/-- The head of a direct recursor, under selector 5 of AIR 213. -/
def head : Plan := ⟨70, 322, 52, [k 0, k 0, k 1, c 101, c 104, c 101], 137, 58, 53, 129, 321⟩

def start : Site :=
  ⟨213, 5, ⟨51, [c 8, c 9, c 10, c 11, c 12, c 83, c 15, c 104, c 13, c 14, c 76, k 0] ++
      (Limbs.row 121).exprs ++ (Limbs.row 153).exprs, .neg (c 481), 0⟩,
    fun a => head.head a 5 && a.interactions.any (bindsSlot a 5 9 52 53)⟩

/-- A constructor shape of AIR 214. A message has eight fixed fields, the
index of the array of constructors seen so far, three more scalars, a
digest and the state. -/
structure Shape where
  gate : Nat
  fixed : List Swirl.Expr
  before : List Swirl.Expr
  digest : Nat
  left : Nat
  after : List Swirl.Expr
  next : Nat
  rule : Nat
  out : Nat
  count : Nat
  snoc : Nat

def Shape.request (s : Shape) : Interaction :=
  ⟨51, s.fixed ++ c 9 :: s.before ++ (Limbs.row s.digest).exprs ++ (Limbs.row s.left).exprs,
    c s.gate, 1⟩

def Shape.provider (s : Shape) : Interaction :=
  ⟨51, s.fixed ++ c 16 :: s.after ++ (Limbs.row s.next).exprs ++ (Limbs.row s.out).exprs,
    .neg (c s.count), 0⟩

def Shape.check (s : Shape) (a : Air) : Bool :=
  s.fixed.length == 8 && s.before.length == 3 && s.after.length == 3 &&
  stepRegisters a s.request s.gate s.left s.rule s.out && checkSnoc a s.gate 16 s.snoc 9

def Shape.site (s : Shape) : Site := ⟨214, s.gate, s.provider, s.check⟩

def shapes : List Shape :=
  [⟨0, [c 4, c 5, c 6, c 7, c 8, c 12, c 11, c 234], [c 10, c 18, c 217], 218, 226,
      [c 17, c 187, c 217], 259, 293, 301, 548, 167⟩,
   ⟨1, [c 4, c 5, c 6, c 7, c 8, c 12, c 11, c 330], [c 10, c 18, c 313], 314, 322,
      [c 17, c 195, k 1], 371, 405, 413, 557, 175⟩,
   ⟨2, [c 4, c 5, c 6, c 7, c 8, c 12, c 11, c 296], [c 10, c 18, c 279], 280, 288,
      [c 17, c 201, c 279], 345, 379, 387, 566, 181⟩]

def sites : List Site := start :: shapes.map Shape.site

/-- The request that ends the chain on the recursor's provider row. The
row reads the recursor's Slot record with the arity in column 50 and the
type index in column 51. -/
def ending : Nat → Nat → Option Ending
  | 213, 156 => some ⟨⟨51, [c 8, c 48, c 32, c 42, c 72, c 121, k 0, k 0, c 32, c 90, c 171,
      c 204] ++ (Limbs.row 205).exprs ++ (Limbs.row 213).exprs, c 1, 1⟩, 20, 50, 51⟩
  | 213, 239 => some ⟨⟨51, [c 8, c 48, c 32, c 42, c 72, c 123, k 1, c 207, c 32, c 90, c 173,
      c 206] ++ (Limbs.row 208).exprs ++ (Limbs.row 216).exprs, c 2, 1⟩, 20, 50, 51⟩
  | _, _ => none

/-- The second field of the closing request is the index of the
recursor's Slot record. -/
def keyed (e : Ending) (route : Route) : Bool :=
  e.request.bus == 51 && e.request.message[1]? == some (c route.occurrence)

def checkInventory (key : OracleCircuit) : Bool :=
  checkBus 51 sites key && checkEndings ending keyed key

/- Executable check against the decoded production fixture. -/
#guard Generated.candidateCircuit.any checkInventory

def fixed (m : List F) : List F := m.take 8
def rank (m : List F) : Nat := (m.getD 8 0).val
def state (m : List F) : Digest := m.drop 20

private theorem parts {xs ys d s : List F} {p : F} (hx : xs.length = 8) (hy : ys.length = 3)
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

/-- A message on bus 51 starts a chain, or follows a requested message
with a shorter array of constructors by one rule. -/
theorem step (batch : Batch key params pvs heights traces events)
    (guard : checkBus 51 sites key = true) (arrays : Arrays.checkInventory key = true)
    (compress : UnitCompressLogged log events) (message : List F)
    (sent : ((51, message), (1 : F)) ∈ events) :
    Origin key params events start message ∨
      ∃ prior rule, ((51, prior), (1 : F)) ∈ events ∧ rank prior < rank message ∧
        fixed prior = fixed message ∧ (⟨state prior, rule, state message⟩ : Call) ∈ log := by
  obtain ⟨s, listed, a, r, out, answer, eq⟩ := site_of_request batch guard (by decide) sent
  rcases List.mem_cons.mp listed with rfl | later
  · exact .inl ⟨a, r, out, answer, eq⟩
  obtain ⟨shape, _, rfl⟩ := List.mem_map.mp later
  right
  have inv : shape.check a = true := answer.checked
  simp only [Shape.check, Bool.and_eq_true, beq_iff_eq] at inv
  obtain ⟨⟨⟨⟨wide, before⟩, after⟩, registers⟩, snoc⟩ := inv
  have live : cell r.cur shape.gate = 1 := answer.live
  obtain ⟨earlier, call⟩ := step_of_row registers answer.accepted answer.included live compress
  have lt := snoc_lt batch arrays snoc answer.accepted answer.included live
  have provided : message = shape.fixed.map (total params r) ++
      cell r.cur 16 :: shape.after.map (total params r) ++ rowDigest r shape.next ++
        rowDigest r shape.out := by
    rw [← eq]
    simp only [Shape.site, Shape.provider, List.map_append, List.map_cons, total, rowDigest,
      Limbs.exprs, List.map_map, Function.comp_def]
  have requested : shape.request.message.map (total params r) =
      shape.fixed.map (total params r) ++ cell r.cur 9 :: shape.before.map (total params r) ++
        rowDigest r shape.digest ++ rowDigest r shape.left := by
    simp only [Shape.request, List.map_append, List.map_cons, total, rowDigest,
      Limbs.exprs, List.map_map, Function.comp_def]
  have now := parts (xs := shape.fixed.map (total params r)) (p := cell r.cur 16)
    (ys := shape.after.map (total params r)) (d := rowDigest r shape.next)
    (s := rowDigest r shape.out) (by simp [wide]) (by simp [after]) (by simp [rowDigest])
  have past := parts (xs := shape.fixed.map (total params r)) (p := cell r.cur 9)
    (ys := shape.before.map (total params r)) (d := rowDigest r shape.digest)
    (s := rowDigest r shape.left) (by simp [wide]) (by simp [before]) (by simp [rowDigest])
  refine ⟨_, rowDigest r shape.rule, earlier, ?_, ?_, ?_⟩
  · rw [requested, provided, now.2.1, past.2.1]
    exact lt
  · rw [requested, provided, now.1, past.1]
  · rw [requested, provided, now.2.2, past.2.2]
    exact call

variable {route : Route} {bus : Nat} {occurrence : F} {core : Digest} {e : Ending}

/-- The export of a direct recursor opens to the head computed when the
family was admitted, followed by the rules of its constructors. The
arity and the type index are those of the provider row's Slot record. -/
theorem member (batch : Batch key params pvs heights traces events)
    (inv : checkInventory key = true) (arrays : Arrays.checkInventory key = true)
    (airMem : a ∈ key.circuit.airs)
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
      (step batch inv.1 arrays compress) sent
  have checked0 : (head.head a0 5 && a0.interactions.any (bindsSlot a0 5 9 52 53)) = true :=
    answer.checked
  obtain ⟨headed, bound⟩ := Bool.and_eq_true_iff.mp checked0
  obtain ⟨slot0, mem0, binds0⟩ := List.any_eq_true.mp bound
  obtain ⟨kind0, rest0, _, _, sent0⟩ :=
    slot_of_row mem0 binds0 answer.accepted answer.included answer.live
  obtain ⟨kind, rest, sentSlot, _⟩ := Ending.slot checked provider
  have left : (fixed origin)[1]? = some (cell r0.cur 9) := by rw [← eq0]; rfl
  have right : (fixed (e.request.message.map (total params r)))[1]? =
      some (cell r.cur route.occurrence) := by
    simp only [fixed, List.getElem?_take, List.getElem?_map, field.2]
    rfl
  have id : cell r0.cur 9 = cell r.cur route.occurrence := by
    rw [unchanged, right] at left
    exact (Option.some.inj left).symm
  rw [id] at sent0
  have first : state origin = rowDigest r0 153 := by rw [← eq0]; rfl
  have last : state (e.request.message.map (total params r)) = (route.entry params r).info := by
    rw [← info]
    have at20 : e.stateAt = 20 := by
      unfold ending at ended
      split at ended <;> first | contradiction | (cases ended; rfl)
    rw [at20]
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

end VLean.K.GroupedExport.Direct
