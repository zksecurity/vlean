import Proof.J0.AddressHeader
import Proof.K.Family.Empty.Rows
import Proof.K.GroupedExport.Opening
import Proof.K.Point.History
import Proof.K.Privacy
import Proof.K.Judgment.Batch
import Proof.J0.Functional

/-! The hashes of an empty-family row. The row computes the block root from
the former's name, universe count and type, and binds both exported
addresses to one interface of this root. The privacy flags of both slots
are zero, since the row also requests them as public. -/

set_option autoImplicit false
namespace VLean.K.Family.Empty
open Swirl J0 Expressions ExportCore
open Core.Families (Entry)
open Judgment.Normal (Active)
open GroupedExport (logged_compressStep)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {r : Frame} {log : Log} {arena : Nat → Vector F 8}

/-- The setup's signed state at `slot` is the state after its header. -/
structure Header (params : Array F) (log : Log) (slot : Nat) (words : Digest) : Prop where
  call : (⟨zero, words, paramDigest params (16 * slot)⟩ : Call) ∈ log
  negated : ∀ i < 8, cell params (16 * slot + (2 * i + 1)) = -cell params (16 * slot + 2 * i)

private theorem header_of {slot : Nat} {words : Vector F 8} (replay : SetupReplay arena params log)
    (zeroLit : SetupData.literals[0]? = some (#v[0, 0, 0, 0, 0, 0, 0, 0] : Vector F 8))
    (size : SetupData.literals.size = 460)
    (lit : SetupData.literals[slot + 1]? = some words)
    (edge : SetupData.steps[slot]? = some (0, slot + 1))
    (root : SetupData.roots[slot]? = some (460 + slot)) : Header params log slot words.toList := by
  constructor
  · have call := replay.step _ _ _ edge
    rw [size, replay.literal _ _ zeroLit, replay.literal _ _ lit, ← root_digest replay root] at call
    exact call
  · intro i hi
    obtain ⟨pos, neg⟩ := replay.root _ _ root ⟨i, hi⟩
    simp only [cell, pos, neg, Option.getD_some]

/-- The setup headers used by the row: the string `rec`, a block
specification, the two addresses, and an interface. -/
structure Headers (params : Array F) (log : Log) : Prop where
  recName : Header params log 12 [33, 3, 114, 101, 99, 0, 0, 0]
  spec : Header params log 13 [53, 0, 0, 0, 0, 0, 0, 0]
  former : Header params log 14 address![54, 0, 0, 0]
  recursor : Header params log 15 address![54, 2, 0, 0]
  interface : Header params log 17 [58, 0, 0, 0, 0, 0, 0, 0]

set_option maxRecDepth 20000 in
theorem headers_of_replay (replay : SetupReplay arena params log) : Headers params log := by
  constructor
  · exact header_of (words := #v[33, 3, 114, 101, 99, 0, 0, 0]) replay rfl rfl rfl
      (by rw [← Array.getElem?_toList, SetupData.steps, Array.toList_flatten]; rfl) rfl
  · exact header_of (words := #v[53, 0, 0, 0, 0, 0, 0, 0]) replay rfl rfl rfl
      (by rw [← Array.getElem?_toList, SetupData.steps, Array.toList_flatten]; rfl) rfl
  · exact header_of (words := #address![54, 0, 0, 0]) replay rfl rfl rfl
      (by rw [← Array.getElem?_toList, SetupData.steps, Array.toList_flatten]; rfl) rfl
  · exact header_of (words := #address![54, 2, 0, 0]) replay rfl rfl rfl
      (by rw [← Array.getElem?_toList, SetupData.steps, Array.toList_flatten]; rfl) rfl
  · exact header_of (words := #v[58, 0, 0, 0, 0, 0, 0, 0]) replay rfl rfl rfl
      (by rw [← Array.getElem?_toList, SetupData.steps, Array.toList_flatten]; rfl) rfl

/-- A counted compression from a setup header opens its result. -/
theorem open_setup {count : Swirl.Expr} {slot out : Nat} {right : List Swirl.Expr} {words : Digest}
    (header : Header params log slot words) (compress : UnitCompressLogged log events)
    (width : right.length = 8) (counted : total params r count = 1)
    (sent : emit params r (setupStep count slot right out) ∈ events) :
    Absorb log zero [words, right.map (total params r)] (rowDigest r out) := by
  let raw := (List.range 8).map fun i =>
    cell params (16 * slot + (2 * i + 1)) + cell r.cur (out + i)
  have event : ((2, paramDigest params (16 * slot) ++ right.map (total params r) ++ raw),
      (1 : F)) ∈ events := by
    simpa only [emit, setupStep, List.map_append, List.map_map, Function.comp_def, total, counted,
      paramDigest, raw] using sent
  have call := compress _ _ _ (by simp [paramDigest]) (by simp [width]) (by simp [raw]) event
  have feed : List.zipWith (· + ·) raw (paramDigest params (16 * slot)) = rowDigest r out := by
    apply List.ext_getElem (by simp [raw, paramDigest, rowDigest])
    intro i hi _
    have bound : i < 8 := by simpa [raw, paramDigest] using hi
    simp only [List.getElem_zipWith, raw, paramDigest, rowDigest, List.getElem_map,
      List.getElem_range, header.negated i bound]
    grind
  rw [feed] at call
  exact .step header.call (.step call .done)

/-- What the hashes of the row say. The seal 288 is the one requested for the
block that ends at the admission rank. -/
structure Commitment (log : Log) (events : List Event) (r : Frame) : Prop where
  name : Absorb log zero [[33, 3, 114, 101, 99, 0, 0, 0], rowDigest r 16] (rowDigest r 43)
  type : ((29, cell r.cur 11 :: rowDigest r 167), (1 : F)) ∈ events
  spec : Absorb log zero [[53, 0, 0, 0, 0, 0, 0, 0], rowDigest r 16, rowDigest r 167] (rowDigest r 183)
  root : Absorb log zero [[52, cell r.cur 10, 0, 1, 0, 0, 0, 0], rowDigest r 183] (rowDigest r 232)
  sealed : ((139, lastRank r :: rowDigest r 288), (1 : F)) ∈ events
  interface : Absorb log zero [[58, 0, 0, 0, 0, 0, 0, 0], rowDigest r 232, rowDigest r 288]
    (rowDigest r 304)
  former : Absorb log zero [address![54, 0, 0, 0], rowDigest r 304] (rowDigest r 24)
  recursor : Absorb log zero [address![54, 2, 0, 0], rowDigest r 304] (rowDigest r 51)

private theorem absorb_append {start mid out : Digest} {xs ys : List Digest}
    (first : Absorb log start xs mid) (rest : Absorb log mid ys out) :
    Absorb log start (xs ++ ys) out := GroupedExport.absorb_append first rest

private theorem absorb_functional (functional : Functional log) {start x y : Digest} {xs : List Digest}
    (left : Absorb log start xs x) (right : Absorb log start xs y) : x = y := by
  induction left with
  | done => cases right; rfl
  | step call _ ih =>
    cases right with
    | step other rest =>
      have same := functional _ call _ other rfl rfl
      dsimp only at same
      subst same
      exact ih rest

private theorem member_interface (headers : Headers params log)
    (compress : UnitCompressLogged log events) (h : Active params events rule r)
    {flag visible state shift : Nat} (isPublic : cell r.cur flag = 0)
    (zeros : ∀ e ∈ privacyZeros flag visible state shift, e ∈ rule.zeros)
    (steps : ∀ it ∈ interfaceSteps visible (state - 8), it ∈ rule.reads) (wide : 8 ≤ state) :
    ((139, lastRank r :: rowDigest r 288), (1 : F)) ∈ events ∧
    Absorb log zero [[58, 0, 0, 0, 0, 0, 0, 0], rowDigest r 232, rowDigest r 288] (rowDigest r state) ∧
    (shifted state shift).map (total params r) = rowDigest r state := by
  have on : cell r.cur visible = 1 := by
    have z := h.poly (e := (k 1 +ₑ c flag *ₑ k (-1)) -ₑ c visible)
      (zeros _ (List.mem_cons_self ..))
    simp only [total, isPublic] at z
    grind
  have live : cell r.cur 0 = 1 := h.live
  have counted : total params r (c 0 *ₑ c visible) = 1 := by simp [total, live, on]
  have off (i : Nat) (hi : i < 8) : cell r.cur (shift + i) = 0 := by
    have z := h.poly (e := c flag *ₑ (c (232 + i) +ₑ c (state + i) *ₑ k (-1)) -ₑ c (shift + i))
      (zeros _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)))
    simp only [total, isPublic] at z
    grind
  have sealSent := h.send (steps ⟨139, c 68 :: cols 288, c 0 *ₑ c visible, 1⟩ (by simp [interfaceSteps]))
  have first := open_setup headers.interface compress (by simp [cols]) counted
    (h.send (steps _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
  have second := h.send (steps { GroupedExport.compressStep 0 (state - 8) 288 (state - 8 + 8) with
    count := c 0 *ₑ c visible } (by simp [interfaceSteps]))
  have call := logged_compressStep (gate := 0) (left := state - 8) (right := 288)
    (out := state - 8 + 8) compress live (by
      simpa only [emit, GroupedExport.compressStep, total, live, on, one_mul] using second)
  rw [Nat.sub_add_cancel wide] at call
  refine ⟨?_, absorb_append first (.step call .done), ?_⟩
  · simpa only [emit, cols, List.map_cons, List.map_map, Function.comp_def, total, live, on,
      one_mul, rowDigest, lastRank] using sealSent
  · simp only [shifted, List.map_map, Function.comp_def, total, rowDigest]
    refine List.map_congr_left fun i hi => ?_
    rw [off i (List.mem_range.mp hi), Fin.add_zero]

/-- One slot has one privacy flag. -/
theorem flag_unique (batch : Batch key params pvs heights traces events)
    (privacy : Privacy.checkInventory key = true) {id x y : F}
    (left : ((127, [id, x]), (1 : F)) ∈ events) (right : ((127, [id, y]), (1 : F)) ∈ events) :
    x = y := by
  obtain ⟨s, t, i, bus, found, rfl⟩ := Privacy.lookup batch privacy (.inl rfl) left
  obtain ⟨s', t', i', bus', found', rfl⟩ := Privacy.lookup batch privacy (.inl rfl) right
  cases s <;> cases s' <;> simp only [Privacy.Source.bus] at bus bus' <;>
    try contradiction
  obtain ⟨_, rfl, rfl, _⟩ := found.unique batch.stores batch.evaluation batch.bounds rfl found'
  rfl

theorem commitment_of_active (replay : SetupReplay arena params log)
    (functional : Functional log) (compress : UnitCompressLogged log events)
    (batch : Batch key params pvs heights traces events)
    (privacy : Privacy.checkInventory key = true)
    (h : Active params events rule r) : Commitment log events r := by
  have headers := headers_of_replay replay
  have live : cell r.cur 0 = 1 := h.live
  have counted : total params r (c 0) = 1 := live
  have slots := slots_of_active h
  have flag {id col : Nat} (mem : LevelNorm.need 0 127 [c id, c col] ∈ rule.reads)
      (isPublic : ((127, [cell r.cur id, 0]), (1 : F)) ∈ events) : cell r.cur col = 0 :=
    flag_unique batch privacy (h.request mem) isPublic
  have left := member_interface headers compress h (flag := 286) (visible := 287) (state := 304)
    (shift := 312) (flag (id := 8) (by decide) slots.formerPublic) (by decide) (by decide) (by decide)
  have right := member_interface headers compress h (flag := 362) (visible := 363) (state := 372)
    (shift := 380) (flag (id := 35) (by decide) slots.recursorPublic) (by decide) (by decide) (by decide)
  have same : rowDigest r 372 = rowDigest r 304 :=
    absorb_functional functional right.2.1 left.2.1
  have name := open_setup headers.recName compress rfl counted (h.send (by decide : nameHash ∈ rule.reads))
  have specStart := open_setup headers.spec compress rfl counted
    (h.send (by decide : setupStep (c 0) 13 (cols 16) 175 ∈ rule.reads))
  have specStep := logged_compressStep compress live
    (h.send (by decide : GroupedExport.compressStep 0 175 167 183 ∈ rule.reads))
  have former := open_setup headers.former compress rfl counted
    (h.send (by decide : setupStep (c 0) 14 (shifted 304 312) 320 ∈ rule.reads))
  have recursor := open_setup headers.recursor compress rfl counted
    (h.send (by decide : setupStep (c 0) 15 (shifted 372 380) 388 ∈ rule.reads))
  have rootSent := h.send
    (by decide : GroupedExport.headerStep 0 52 10 [k 0, k 1, k 0, k 0, k 0, k 0] 224 ∈ rule.reads)
  have rootStep := logged_compressStep compress live
    (h.send (by decide : GroupedExport.compressStep 0 224 183 232 ∈ rule.reads))
  have type := h.send (by decide : GroupedExport.hashRequest 0 11 167 ∈ rule.reads)
  have rootStart : (⟨zero, [52, cell r.cur 10, 0, 1, 0, 0, 0, 0], rowDigest r 224⟩ : Call) ∈ log := by
    have event : ((2, zero ++ [52, cell r.cur 10, 0, 1, 0, 0, 0, 0] ++ rowDigest r 224), (1 : F)) ∈
        events := by
      simpa only [emit, GroupedExport.headerStep, List.map_append, List.map_replicate, List.map_cons,
        List.map_nil, total, zero, live, Limbs.exprs, rowDigest, List.map_map, Function.comp_def] using
        rootSent
    have call := compress _ _ _ (by decide) (by simp) (by simp [rowDigest]) event
    have feed : List.zipWith (· + ·) (rowDigest r 224) zero = rowDigest r 224 := by
      apply List.ext_getElem (by simp [rowDigest, zero])
      intro i _ _
      simp only [zero, List.getElem_zipWith, List.getElem_replicate, Fin.add_zero]
    rwa [feed] at call
  have colsRead : (cols 16).map (total params r) = rowDigest r 16 := by
    simp [cols, rowDigest, total]
  rw [colsRead] at name specStart
  rw [left.2.2] at former
  rw [right.2.2, same] at recursor
  have formerSlot : rowDigest r 320 = rowDigest r 24 := former_address h
  have recursorSlot : rowDigest r 388 = rowDigest r 51 := recursor_address h
  have nameSlot : rowDigest r 43 = rowDigest r 124 := recursor_name h
  exact {
    name := nameSlot ▸ name
    type := by
      simpa only [emit, GroupedExport.hashRequest, List.map_cons, total, live, Limbs.exprs, rowDigest,
        List.map_map, Function.comp_def] using type
    spec := absorb_append specStart (.step specStep .done)
    root := .step rootStart (.step rootStep .done)
    sealed := left.1
    interface := left.2.1
    former := formerSlot ▸ former
    recursor := recursorSlot ▸ recursor }

end VLean.K.Family.Empty
