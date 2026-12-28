import Proof.K.Slot.Interface
import Proof.K.Literals.Compression
import Proof.K.Expressions.Arithmetic

/-! A recursor interface ends with its rule digests. AIR 7 requests a
prefix one item shorter, with the same seed. The zero-length prefix is
checked directly against the seed. -/

set_option autoImplicit false
namespace VLean.K.Slot.RecChain
open Swirl J0 Expressions ExportCore

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

def more : Swirl.Expr := .add (c 0) (.mul (c 23) (k (-1)))

def provider : Interaction :=
  ⟨40, [c 1,c 2] ++ (Limbs.row 5).exprs ++ (Limbs.row 13).exprs, .neg (c 0), 1⟩

def previous : Interaction :=
  ⟨40, [c 1,.add (k (-1)) (c 2)] ++ (Limbs.row 5).exprs ++ (Limbs.row 24).exprs, more, 1⟩

def compression : Interaction :=
  ⟨2, (Limbs.row 24).exprs ++ (Limbs.row 32).exprs ++ (List.range 8).map (fun i =>
    .add (c (40+i)) (.mul (c (24+i)) (k (-1)))), more, 1⟩

def requirements : List Requirement :=
  zeroTest (c 0) (c 2) 21 22 ++
    [.zero (.sub (.mul (c 0) (c 21)) (c 23)), .split (c 0) (c 2) 3 4]

def checkAir (a : Air) : Bool :=
  a.id == 7 && Compression.countBit a.zeros (c 0) &&
  requirements.all (Requirement.matches a) &&
  Address.tied a (c 23) (Limbs.row 13).exprs (Limbs.row 5).exprs &&
  Address.tied a more (Limbs.row 13).exprs (Limbs.row 40).exprs &&
  a.interactions.contains previous && a.interactions.contains compression

def checkInventory (key : OracleCircuit) : Bool :=
  key.circuit.airs.all fun a => a.interactions.all fun it => it.bus != 40 ||
    Range.requestCountBit a.zeros it.count || (it == provider && checkAir a)

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {a : Air} {r : Frame} {out : List Event} {i n : F} {seed finish : Digest} {log : Log}

structure Answer (params : Array F) (events : List Event) (a : Air) (r : Frame)
    (out : List Event) : Prop where
  accepted : row a params r = some out
  included : ∀ e ∈ out, e ∈ events
  checked : Checked events requirements r
  start : Address.tied a (c 23) (Limbs.row 13).exprs (Limbs.row 5).exprs = true
  step : Address.tied a more (Limbs.row 13).exprs (Limbs.row 40).exprs = true
  prev : previous ∈ a.interactions
  call : compression ∈ a.interactions

theorem answer_of_request (batch : Batch key params pvs heights traces events)
    (guard : checkInventory key = true) (len : seed.length = 8)
    (sent : ((40, [i,n] ++ seed ++ finish), (1 : F)) ∈ events) :
    ∃ a r out, Answer params events a r out ∧ cell r.cur 1 = i ∧ cell r.cur 2 = n ∧
      rowDigest r 5 = seed ∧ rowDigest r 13 = finish := by
  obtain ⟨_, balanced, boundaryBus⟩ := batch.balance
  have bound := Generated.event_bound (Generated.decodeCheckedKernel_iff.mp batch.decoded).1 batch.evaluation
  obtain ⟨m, hm, nz, no⟩ := Stores.match_local balanced bound boundaryBus (by decide) sent
  obtain ⟨_, a, trace, pv, j, out, it, airAt, traceAt, pvAt, hj, accepted, reg, eq⟩ :=
    Stores.event_origin batch.evaluation hm
  obtain ⟨out', accepted', included⟩ := Range.evaluated_row batch.evaluation airAt traceAt pvAt hj
  cases Option.some.inj (accepted'.symm.trans accepted)
  have inv := List.all_eq_true.mp (List.all_eq_true.mp guard _ (List.mem_of_getElem? airAt)) it reg
  have bus : it.bus = 40 := congrArg (fun e : Event => e.1.1) eq
  have mass : total params (frameAt trace pv j) it.count = m := congrArg Prod.snd eq
  simp only [bus, bne_self_eq_false, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at inv
  rcases inv with bit | ⟨rfl, layout⟩
  · have active := Range.requestCountBit_sound bit (row_total accepted).1
    rw [mass] at active
    exact (active.elim nz no).elim
  simp only [checkAir, Bool.and_eq_true, List.contains_iff_mem] at layout
  obtain ⟨⟨⟨⟨⟨⟨_, bit⟩, checks⟩, start⟩, step⟩, prev⟩, call⟩ := layout
  let r := frameAt trace pv j
  have live : cell r.cur 0 = 1 := by
    rcases Compression.countBit_sound bit (row_total accepted).1 with zero | one
    · change -cell r.cur 0 = m at mass
      change cell r.cur 0 = 0 at zero
      rw [zero] at mass
      exact (nz mass.symm).elim
    · exact one
  have h : Answer params events a r out :=
    ⟨accepted, included, .of_row batch.bounds accepted included live (by decide) checks rfl,
      start, step, prev, call⟩
  have msg : [cell r.cur 1,cell r.cur 2] ++ rowDigest r 5 ++ rowDigest r 13 =
      [i,n] ++ seed ++ finish := by
    simpa only [emit, provider, List.map_append, List.map_cons, List.map_nil, total, rowDigest,
      Limbs.exprs, List.map_map, Function.comp_def, r] using congrArg (fun e : Event => e.1.2) eq
  obtain ⟨front, last⟩ := List.append_inj msg (by simp [rowDigest, len])
  obtain ⟨first, digest⟩ := List.append_inj front (by rfl)
  simp only [List.cons.injEq, and_true] at first
  exact ⟨a, r, out, h, first.1, first.2, digest, last⟩

private theorem next_logged (h : Answer params events a r out) (compress : UnitCompressLogged log events)
    (active : total params r more = 1) :
    (⟨rowDigest r 24, rowDigest r 32, rowDigest r 13⟩ : Call) ∈ log := by
  let raw := (List.range 8).map (fun i => cell r.cur (40+i) + cell r.cur (24+i) * (-1))
  have event : ((2, rowDigest r 24 ++ rowDigest r 32 ++ raw), (1 : F)) ∈ events := by
    simpa only [emit, compression, List.map_append, Limbs.exprs, List.map_map, Function.comp_def,
      total, rowDigest, raw, active] using h.included _ (L.row_emit h.accepted h.call)
  have call := compress _ _ _ (by simp [rowDigest]) (by simp [rowDigest]) (by simp [raw]) event
  have feed : List.zipWith (· + ·) raw (rowDigest r 24) = rowDigest r 40 := by
    apply List.ext_getElem (by simp [raw, rowDigest])
    intro j _ _
    simp only [List.getElem_zipWith, raw, rowDigest, List.getElem_map, List.getElem_range]
    grind
  have eq := Address.tied_sound (row_total h.accepted).1 active h.step
  have stop : rowDigest r 13 = rowDigest r 40 := by
    simpa only [rowDigest, Limbs.exprs, List.map_map, Function.comp_def, total] using eq
  rwa [stop, ← feed]

/-- The suffix length is exactly the index in the request, even if an
earlier item or a whole prefix is also requested elsewhere. -/
theorem suffix (batch : Batch key params pvs heights traces events)
    (guard : checkInventory key = true) (compress : UnitCompressLogged log events)
    (len : seed.length = 8)
    (sent : ((40, [i,n] ++ seed ++ finish), (1 : F)) ∈ events) :
    ∃ tail, Absorb log seed tail finish ∧ tail.length = n.val := by
  generalize he : n.val = count
  induction count using Nat.strong_induction_on generalizing n seed finish i with
  | ind count ih =>
  obtain ⟨a, r, out, h, rfl, rfl, rfl, rfl⟩ := answer_of_request batch guard len sent
  subst count
  have test := h.checked.zeroTestAt (gate := c 0) (value := c 2) (bit := 21) (inverse := 22)
    (fun _ mem => List.mem_append_left _ mem) h.checked.live
  have product := h.checked.zeroAt (poly := .sub (.mul (c 0) (c 21)) (c 23)) (by decide)
  have size := h.checked.splitAt (gate := c 0) (value := c 2) (lo := 3) (hi := 4)
    (by decide) h.checked.live
  simp only [total, h.checked.live, Fin.one_mul] at product test size
  by_cases first : cell r.cur 2 = 0
  · have start : cell r.cur 23 = 1 := by have := test.1 first; grind
    have eq := Address.tied_sound (row_total h.accepted).1
      (show total params r (c 23) = 1 from start) h.start
    have stop : rowDigest r 13 = rowDigest r 5 := by
      simpa only [rowDigest, Limbs.exprs, List.map_map, Function.comp_def, total] using eq
    rw [stop, first]
    exact ⟨[], .done, rfl⟩
  have later : cell r.cur 23 = 0 := by have := test.2 first; grind
  have on : total params r more = 1 := by
    simp only [more, total, h.checked.live, later, Fin.zero_mul, Fin.add_zero]
  have prev : ((40, [cell r.cur 1, -1 + cell r.cur 2] ++ rowDigest r 5 ++ rowDigest r 24),
      (1 : F)) ∈ events := by
    simpa only [emit, previous, List.map_append, List.map_cons, List.map_nil, total, on,
      Limbs.exprs, rowDigest, List.map_map, Function.comp_def] using
      h.included _ (L.row_emit h.accepted h.prev)
  have pos : 0 < (cell r.cur 2).val :=
    Nat.pos_of_ne_zero (fun eq => first (Fin.ext eq))
  have pred : (-1 + cell r.cur 2).val = (cell r.cur 2).val - 1 := by
    rw [← valPred size test, test.2 first]
    congr 1
  have smaller : (-1 + cell r.cur 2).val < (cell r.cur 2).val := by omega
  obtain ⟨tail, chain, count⟩ := ih _ smaller len prev rfl
  exact ⟨_, Literals.absorb_snoc chain (next_logged h compress on), by rw [List.length_append]; simp; omega⟩

theorem recChain (batch : Batch key params pvs heights traces events)
    (guard : checkInventory key = true) (compress : UnitCompressLogged log events) :
    Interface.RecChain log events := by
  intro i n seed finish len _ sent
  obtain ⟨tail, chain, _⟩ := suffix batch guard compress len sent
  exact ⟨tail, chain⟩

end VLean.K.Slot.RecChain
