import Proof.K.RecItem.Import
import Proof.K.GroupedExport.Direct
import Proof.K.GroupedExport.Family
import Proof.K.GroupedExport.Nested

/-! Local providers of the rule digest inserted in the family, direct, or nested rule chain. -/

set_option autoImplicit false
namespace VLean.K.RecItem
open Swirl J0 Expressions ExportCore GroupedExport
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

structure LocalPlan where
  air : Nat
  gate : Nat
  mult : Nat
  recursor : Nat
  index : Swirl.Expr
  count : Swirl.Expr
  ctor : Nat
  address : Nat
  rhs : Nat
  hash : Nat
  first : Nat
  second : Nat
  digest : Nat
  prior : Nat
  next : Nat
  request : Interaction
  /-- The direct rules start with an already logged setup header. -/
  seed : Option Nat
  snoc : Option Nat

def localPlans : List LocalPlan :=
  [⟨212, 1, 782, 293, c 163, c 117, 166, 182, 368, 524, 532, 540, 548, 489, 556,
     Family.request, none, none⟩,
   ⟨214, 0, 547, 5, .add (k (-1)) (c 170), k 0, 13, 87, 15, 277, 0, 285, 293, 226, 301,
     (Direct.shapes[0]'(by decide)).request, some 320, some 167⟩,
   ⟨214, 1, 556, 5, .add (k (-1)) (c 178), k 1, 13, 87, 15, 389, 0, 397, 405, 322, 413,
     (Direct.shapes[1]'(by decide)).request, some 336, some 175⟩,
   ⟨214, 2, 565, 5, .add (k (-1)) (c 184), k 1, 13, 88, 15, 363, 0, 371, 379, 288, 387,
     (Direct.shapes[2]'(by decide)).request, some 336, some 181⟩,
   ⟨242, 54, 619, 200, c 134, c 152, 74, 273, 242, 282, 290, 298, 306, 314, 322,
     (Nested.shapes[0]'(by decide)).request, none, none⟩,
   ⟨242, 55, 626, 179, c 116, c 131, 74, 252, 221, 261, 269, 277, 285, 293, 301,
     (Nested.shapes[1]'(by decide)).request, none, none⟩]

def LocalPlan.provider (p : LocalPlan) : Interaction :=
  ⟨82, [c p.recursor, p.index] ++ (Limbs.row p.digest).exprs, .neg (c p.mult), 0⟩

def LocalPlan.headerCall (p : LocalPlan) : Interaction :=
  ⟨2, List.replicate 8 (k 0) ++ (k 71 :: p.count :: List.replicate 6 (k 0)) ++
    (Limbs.row p.first).exprs, c p.gate, 1⟩

def seedRoute (gate : Nat) : Route := ⟨0, 0, 0, 0, 0, gate, .chain 0 (.row 0) (.row 0) (.row 0) 0⟩

def LocalPlan.checkHeader (p : LocalPlan) (a : Air) : Bool :=
  match p.seed with
  | none => a.interactions.contains p.headerCall &&
      a.interactions.contains (compressStep p.gate p.first p.address p.second)
  | some seed => (seed == 320 && p.count == k 0 || seed == 336 && p.count == k 1) &&
      a.interactions.contains ((seedRoute p.gate).seedStep seed (.row p.address) p.second)

def LocalPlan.ctorRequest (p : LocalPlan) : Interaction :=
  if p.air == 242 then
    ⟨28, c p.ctor :: (Limbs.row p.address).exprs, c p.gate, 1⟩
  else
    ⟨7, c p.ctor :: (List.range' (p.address - 15) 23).map c, c p.gate, 1⟩

def LocalPlan.recRequest (p : LocalPlan) : Interaction :=
  let first := if p.air == 214 && p.gate == 2 then 27
    else if p.air == 214 then 26 else p.recursor + 1
  ⟨7, c p.recursor :: (List.range' first 23).map c, c p.gate, 1⟩

/-- The family and direct chain keys carry the recursor slot themselves.
A nested chain carries the block, family, and member coordinates. Its
RecEntry request at those coordinates supplies the recursor slot. -/
def LocalPlan.checkOwner (p : LocalPlan) (a : Air) : Bool :=
  if p.air == 212 then p.request.message[7]? == some (c p.recursor)
  else if p.air == 214 then p.request.message[1]? == some (c p.recursor)
  else a.interactions.any fun it =>
    it.bus == 228 && it.count == c p.gate &&
    it.message.take 4 == p.request.message.take 3 ++ [c p.recursor]

def LocalPlan.checkIndex (p : LocalPlan) (a : Air) : Bool :=
  if p.air == 214 then
    p.snoc.any fun first =>
      p.index == .add (k (-1)) (c (first + 3)) &&
      p.request.message[8]? == some (c 9) && checkSnoc a p.gate 16 first 9
  else p.request.message[if p.air == 212 then 31 else 3]? == some p.index

def LocalPlan.check (p : LocalPlan) (a : Air) : Bool :=
  p.checkHeader a &&
  a.interactions.contains p.ctorRequest &&
  a.interactions.contains (hashRequest p.gate p.rhs p.hash) &&
  a.interactions.contains (compressStep p.gate p.second p.hash p.digest) &&
  stepRegisters a p.request p.gate p.prior p.digest p.next &&
  a.interactions.contains p.recRequest && p.checkOwner a && p.checkIndex a

def importProvider : Interaction :=
  ⟨82, [c 1, .add (k (-1)) (c 2)] ++ (Limbs.row 32).exprs, .neg (c 48), 0⟩

def importMask : Swirl.Expr :=
  .mul (.add (.add (k 1) (.mul (c 0) (k (-1)))) (c 23)) (c 48)

def checkImportProvider (a : Air) : Bool :=
  Slot.RecChain.checkAir a && a.interactions.contains Slot.RecChain.provider &&
  a.zeros.contains importMask

def checkItems (key : OracleCircuit) : Bool :=
  key.circuit.airs.all fun a => a.interactions.all fun it => it.bus != 82 ||
    Range.requestCountBit a.zeros it.count ||
    (a.id == 7 && it == importProvider && checkImportProvider a) ||
    localPlans.any fun p =>
      a.id == p.air && it == p.provider && liveWhen a p.gate it.count && p.check a

def checkInventory (key : OracleCircuit) : Bool :=
  checkItems key && checkChain key && Arrays.checkInventory key

section Setup
set_option maxRecDepth 4096

private theorem seed_call {arena : Nat → Vector F 8} {params : Array F} {log : Log}
    (replay : SetupReplay arena params log) {i : Nat} {n : F}
    (root : SetupData.roots[i]? = some (SetupData.literals.size + i))
    (step : SetupData.steps[i]? = some (0, i + 1))
    (lit' : SetupData.literals[i + 1]? = some #v[71, n, 0, 0, 0, 0, 0, 0]) :
    (⟨zero, header n, paramDigest params (16 * i)⟩ : Call) ∈ log := by
  rw [root_digest replay root]
  have logged := replay.step _ _ _ step
  rw [replay.literal _ _ (by rfl : SetupData.literals[0]? = some #v[0,0,0,0,0,0,0,0]),
    replay.literal _ _ lit'] at logged
  exact logged

theorem setup_zero {arena : Nat → Vector F 8} {params : Array F} {log : Log}
    (replay : SetupReplay arena params log) :
    (⟨zero, header 0, paramDigest params 320⟩ : Call) ∈ log :=
  seed_call replay (i := 20) (by rfl) (by rw [← Array.getElem?_toList, SetupData.steps, Array.toList_flatten]; rfl) (by rfl)

theorem setup_one {arena : Nat → Vector F 8} {params : Array F} {log : Log}
    (replay : SetupReplay arena params log) :
    (⟨zero, header 1, paramDigest params 336⟩ : Call) ∈ log :=
  seed_call replay (i := 21) (by rfl) (by rw [← Array.getElem?_toList, SetupData.steps, Array.toList_flatten]; rfl) (by rfl)

private theorem seed_negative {arena : Nat → Vector F 8} {params : Array F} {log : Log}
    (replay : SetupReplay arena params log) {i node : Nat}
    (root : SetupData.roots[i]? = some node) :
    ∀ j < 8, cell params (16 * i + 1 + 2 * j) = -cell params (16 * i + 2 * j) := by
  intro j hj
  obtain ⟨pos, neg⟩ := replay.root i node root ⟨j, hj⟩
  have eq : 16 * i + 1 + 2 * j = 16 * i + (2 * j + 1) := by omega
  rw [eq]
  simp [cell, pos, neg]

end Setup

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {a : Air} {r : Frame} {out : List Event} {log : Log} {p : LocalPlan}

set_option maxRecDepth 4096 in
theorem LocalPlan.opens {arena : Nat → Vector F 8} (replay : SetupReplay arena params log)
    (compress : UnitCompressLogged log events)
    (h : p.check a = true) (accepted : row a params r = some out)
    (included : ∀ e ∈ out, e ∈ events) (live : cell r.cur p.gate = 1) :
    Opens log (total params r p.count) (rowDigest r p.address) (rowDigest r p.hash)
      (rowDigest r p.digest) := by
  simp only [LocalPlan.check, Bool.and_eq_true, List.contains_iff_mem] at h
  have cfg := h.1.1.1.1.1.1.1
  have send {it : Interaction} (mem : it ∈ a.interactions) : emit params r it ∈ events :=
    included _ (L.row_emit accepted mem)
  have last := logged_compressStep compress live (send h.1.1.1.1.2)
  unfold LocalPlan.checkHeader at cfg
  cases hs : p.seed with
  | none =>
    rw [hs] at cfg
    obtain ⟨firstCall, secondCall⟩ := Bool.and_eq_true_iff.mp cfg
    have firstReq := send (List.contains_iff_mem.mp firstCall)
    have firstEvent : ((2, zero ++ header (total params r p.count) ++ rowDigest r p.first),
        (1 : F)) ∈ events := by
      simpa only [emit, LocalPlan.headerCall, List.map_append, List.map_replicate, List.map_cons,
        total, zero, header, live, Limbs.exprs, rowDigest, List.map_map, Function.comp_def] using firstReq
    have first := compress _ _ _ (by decide : zero.length = 8) (by simp [header])
      (by simp [rowDigest]) firstEvent
    have restored : List.zipWith (· + ·) (rowDigest r p.first) zero = rowDigest r p.first := by
      change List.zipWith (· + ·) (rowDigest r p.first) (List.replicate 8 0) = rowDigest r p.first
      apply List.ext_getElem (by simp [rowDigest])
      intro i _ _
      simp only [List.getElem_zipWith, List.getElem_replicate, Fin.add_zero]
    rw [restored] at first
    exact .step first (.step (logged_compressStep compress live (send (List.contains_iff_mem.mp secondCall)))
      (.step last .done))
  | some seed =>
    rw [hs] at cfg
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at cfg
    have step {start : Nat} (signed : ∀ i < 8,
        cell params (start + 1 + 2 * i) = -cell params (start + 2 * i))
        (mem : (seedRoute p.gate).seedStep start (.row p.address) p.second ∈ a.interactions) :
        (⟨paramDigest params start, rowDigest r p.address, rowDigest r p.second⟩ : Call) ∈ log := by
      simpa only [read_row] using logged_seedStep start (.row p.address) p.second signed compress
        (route := seedRoute p.gate) live (send mem)
    obtain ⟨seedCase, mem⟩ := cfg
    rcases seedCase with ⟨rfl, count⟩ | ⟨rfl, count⟩
    · rw [count]
      exact .step (setup_zero replay) (.step (step (seed_negative replay (i := 20) (node := 480)
        (by rfl)) mem) (.step last .done))
    · rw [count]
      exact .step (setup_one replay) (.step (step (seed_negative replay (i := 21) (node := 481)
        (by rfl)) mem) (.step last .done))


theorem LocalPlan.reads (batch : Batch key params pvs heights traces events)
    {d : Decoders} {refs : References} (external : OpenExpr.ExternalReads d refs log traces events)
    (slots : d.slot = refs.slot ∘ Address.read traces)
    (listed : p ∈ localPlans) (h : p.check a = true) (accepted : row a params r = some out)
    (included : ∀ e ∈ out, e ∈ events) (live : cell r.cur p.gate = 1) :
    refs.slot (rowDigest r p.address) = d.slot (cell r.cur p.ctor) ∧
    Reads log refs (rowDigest r p.hash) (readExpr d traces (cell r.cur p.rhs)) := by
  simp only [LocalPlan.check, Bool.and_eq_true, List.contains_iff_mem] at h
  have sent := sent_of_row accepted included h.1.1.1.1.1.2
    (show total params r (hashRequest p.gate p.rhs p.hash).count = 1 from live)
  refine ⟨?_, external.closed ?_⟩
  · have owner := sent_of_row accepted included h.1.1.1.1.1.1.2
    unfold LocalPlan.ctorRequest at owner
    split at owner
    · have req := owner (show total params r (c p.gate) = 1 from live)
      apply external.address
      simpa only [List.map_cons, total, rowDigest, Limbs.exprs, List.map_map,
        Function.comp_def] using req
    · have req := owner (show total params r (c p.gate) = 1 from live)
      simp only [List.map_cons, total] at req
      have addr := Address.read_slot batch req
      have words : (((List.range' (p.address - 15) 23).map c).map (total params r)).drop 15 =
          rowDigest r p.address := by
        have minCol : 15 ≤ p.address := by
          have all : localPlans.all (fun plan => decide (15 ≤ plan.address)) = true := by decide
          exact of_decide_eq_true (List.all_eq_true.mp all p listed)
        simp only [← List.map_drop, List.drop_range', rowDigest, List.map_map, List.range_eq_range',
          Function.comp_def, total]
        apply List.ext_getElem (by simp)
        intro i _ _
        simp only [List.getElem_map, List.getElem_range']
        simp only [Nat.one_mul, Nat.zero_add]
        congr 1
        omega
      rw [words] at addr
      rw [slots, Function.comp_apply, addr]
  · simpa only [hashRequest, List.map_cons, total, rowDigest, Limbs.exprs, List.map_map,
      Function.comp_def] using sent

theorem LocalPlan.recursor_slot (checked : p.check a = true)
    (accepted : row a params r = some out) (included : ∀ e ∈ out, e ∈ events)
    (live : cell r.cur p.gate = 1) :
    ∃ fields : List F, fields.length = 23 ∧
      ((7, cell r.cur p.recursor :: fields), (1 : F)) ∈ events := by
  have req := List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).1).2
  obtain sent := sent_of_row accepted included req
    (show total params r p.recRequest.count = 1 from live)
  simp only [LocalPlan.recRequest, List.map_cons, total] at sent
  exact ⟨_, by simp, sent⟩

/-- The actual chain key connects this step to the recursor's Slot index. -/
def ChainOwner (events : List Event) (air : Nat) (recursor : F) (message : List F) : Prop :=
  (air = 212 ∧ message[7]? = some recursor) ∨
  (air = 214 ∧ message[1]? = some recursor) ∨
  ∃ recEntry, ((228, recEntry), (1 : F)) ∈ events ∧
    recEntry.take 4 = message.take 3 ++ [recursor]

theorem LocalPlan.chain_owner (checked : p.check a = true)
    (accepted : row a params r = some out) (included : ∀ e ∈ out, e ∈ events)
    (live : cell r.cur p.gate = 1) :
    ChainOwner events p.air (cell r.cur p.recursor) (p.request.message.map (total params r)) := by
  have owner := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).2
  unfold LocalPlan.checkOwner at owner
  split at owner
  · rename_i family
    exact .inl ⟨beq_iff_eq.mp family, by rw [List.getElem?_map, beq_iff_eq.mp owner]; rfl⟩
  · split at owner
    · rename_i direct
      exact .inr (.inl ⟨beq_iff_eq.mp direct, by rw [List.getElem?_map, beq_iff_eq.mp owner]; rfl⟩)
    · obtain ⟨it, mem, config⟩ := List.any_eq_true.mp owner
      simp only [Bool.and_eq_true, beq_iff_eq] at config
      obtain ⟨⟨bus, gate⟩, shape⟩ := config
      have on : total params r it.count = 1 := gate.symm ▸ live
      refine .inr (.inr ⟨it.message.map (total params r), ?_, ?_⟩)
      · rw [← bus]
        exact sent_of_row accepted included mem on
      · simp only [← List.map_take, shape, List.map_append, List.map_cons, List.map_nil, total]

/-- The family and nested keys carry a numeric prefix length. The
direct key instead carries the constructor prefix array. -/
def ChainPosition (traces : List (Option Trace)) (air : Nat) (index : F)
    (message : List F) : Prop :=
  if air = 214 then
    ∃ prior, message[8]? = some prior ∧ index.val = (Arrays.Kind.expr.read traces prior).length
  else message[if air = 212 then 31 else 3]? = some index

theorem LocalPlan.chain_position (batch : Batch key params pvs heights traces events)
    (arrays : Arrays.checkInventory key = true)
    (checked : p.check a = true) (accepted : row a params r = some out)
    (included : ∀ e ∈ out, e ∈ events) (live : cell r.cur p.gate = 1) :
    ChainPosition traces p.air (total params r p.index) (p.request.message.map (total params r)) := by
  have cfg := (Bool.and_eq_true_iff.mp checked).2
  unfold LocalPlan.checkIndex at cfg
  by_cases direct : p.air = 214
  · simp only [direct, beq_self_eq_true, ite_true] at cfg
    rw [ChainPosition, ite_eq_left direct]
    cases hs : p.snoc with
    | none => simp [hs] at cfg
    | some first =>
      simp only [hs, Option.any_some, Bool.and_eq_true, beq_iff_eq] at cfg
      obtain ⟨⟨idx, priorCol⟩, snoc⟩ := cfg
      simp only [checkSnoc, Bool.and_eq_true, List.contains_iff_mem] at snoc
      obtain ⟨⟨asked, tag⟩, link⟩ := snoc
      have one := L.row_zero accepted tag
      have same := L.row_zero accepted link
      simp only [total, live, Fin.one_mul] at one same
      have req := sent_of_row accepted included asked
        (show total params r (c p.gate) = 1 from live)
      simp only [snocRequest, List.map_cons, List.map_nil, total] at req
      have view := Arrays.view (b := .expr) batch arrays req
      refine ⟨cell r.cur 9, by rw [List.getElem?_map, priorCol]; rfl, ?_⟩
      rcases view.cases with ⟨off, _⟩ | ⟨_, _, entries⟩
      · exfalso
        grind
      · have parent : cell r.cur (first + 1) = cell r.cur 9 := by grind
        have size := view.length
        rw [entries, parent, List.length_append, List.length_singleton] at size
        have positive : 0 < (cell r.cur (first + 3)).val := by omega
        have nonzero : cell r.cur (first + 3) ≠ 0 := by
          intro z
          rw [z] at positive
          exact (by decide : ¬ 0 < (0 : F).val) positive
        have test : (cell r.cur (first + 3) = 0 → (0 : F) = 1) ∧
            (cell r.cur (first + 3) ≠ 0 → (0 : F) = 0) :=
          ⟨fun z => (nonzero z).elim, fun _ => rfl⟩
        have pred := valPred view.bound test
        have samePred : (-1 : F) + cell r.cur (first + 3) =
            cell r.cur (first + 3) - (1 - 0) := by grind
        rw [idx]
        change ((-1 : F) + cell r.cur (first + 3)).val = _
        rw [samePred, pred, ← size]
        omega
  · simp only [beq_eq_false_iff_ne.mpr direct, Bool.false_eq_true, ite_false, beq_iff_eq] at cfg
    rw [ChainPosition, ite_eq_right direct, List.getElem?_map]
    rw [cfg]
    rfl

/-- A local checked provider publishes this indexed rule. Its recursor
has a Slot record and the row extends the requested chain state by
this very rule digest. The shared functional log determines the next
state from the requested state and the digest. -/
structure LocalRow (key : OracleCircuit) (params : Array F) (traces : List (Option Trace))
    (events : List Event) (log : Log) (recursor index : F) (digest : Digest)
    (p : LocalPlan) (a : Air) (r : Frame) (out : List Event) : Prop where
  plan : p ∈ localPlans
  air : a ∈ key.circuit.airs
  airId : a.id = p.air
  accepted : row a params r = some out
  included : ∀ e ∈ out, e ∈ events
  live : cell r.cur p.gate = 1
  checked : p.check a = true
  slot : cell r.cur p.recursor = recursor
  position : total params r p.index = index
  digestEq : rowDigest r p.digest = digest
  slotRecord : ∃ fields : List F, fields.length = 23 ∧
    ((7, recursor :: fields), (1 : F)) ∈ events
  prior : ((p.request.bus, p.request.message.map (total params r)), (1 : F)) ∈ events
  owner : ChainOwner events p.air recursor (p.request.message.map (total params r))
  chainIndex : ChainPosition traces p.air index (p.request.message.map (total params r))
  link : (⟨rowDigest r p.prior, digest, rowDigest r p.next⟩ : Call) ∈ log
  next_unique : ∀ next, (⟨rowDigest r p.prior, digest, next⟩ : Call) ∈ log → next = rowDigest r p.next

def LocalItem (key : OracleCircuit) (params : Array F) (traces : List (Option Trace))
    (events : List Event) (log : Log) (recursor index : F) (digest : Digest) : Prop :=
  ∃ p a r out, LocalRow key params traces events log recursor index digest p a r out

end VLean.K.RecItem
