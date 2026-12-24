import Proof.K.Family.Fields.Compare
import Proof.K.Judgment.Batch
import Proof.K.Judgment.Fact
import Proof.K.LevelHash

/-! Universe comparisons that cross a batch, docs/rules.md §9.6.

A comparison leaves its batch as a fact with tag 5, whose header has the two
offsets. AIR 45 exports a local comparison and AIR 44 imports one at rank
zero. `LevelMeaning` states a fact in terms of the compression log only: at
zero offsets the two level digests compare. An import row reads it as a
comparison of its own levels, and every judgment export supplies it again.

The meaning needs no typing context, so it can sit next to `EntryMeaning` in
an induction over the batches. That induction is not part of this file. -/

set_option autoImplicit false
namespace VLean.K.Family.Fields
open Swirl J0 Core Expressions ExportCore
open LevelNorm (Member need natural)
open Judgment (Opens factHeader checkBoundary)
open Judgment.Normal (Active provider_of_request)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add

/-- The header of a comparison fact with offsets `ku` and `kv`. -/
def levelHeader (ku kv : F) : Digest := [90, 5, ku, kv, 0, 0, 0, 0]

/-- An address authenticates a comparison of two level digests. -/
def LevelFact (log : Log) (ku kv : F) (x y address : Digest) : Prop :=
  ∃ fact, Absorb log zero [levelHeader ku kv, x, y] fact ∧ Hash log 57 [fact] address

theorem LevelFact.unique {log : Log} {ku kv ku' kv' : F} {x y x' y' address : Digest}
    (good : ¬Bad log) (a : LevelFact log ku kv x y address)
    (b : LevelFact log ku' kv' x' y' address) : ku = ku' ∧ kv = kv' ∧ x = x' ∧ y = y' := by
  obtain ⟨f, fa, ha⟩ := a
  obtain ⟨g, fb, hb⟩ := b
  obtain rfl := (List.cons.inj (Hash.unique good ha hb).2).1
  have same := (blocks_of_absorb good fa).symm.trans (blocks_of_absorb good fb)
  simp only [levelHeader, List.cons.injEq, and_true, true_and] at same
  exact ⟨same.1.1, same.1.2, same.2⟩

/-- No address authenticates both a comparison and a judgment of expressions. -/
theorem LevelFact.not_judgment {log : Log} {ku kv : F} {x y x' y' address : Digest} {kind : Nat}
    (good : ¬Bad log) (a : LevelFact log ku kv x y address) : ¬Opens log kind x' y' address := by
  obtain ⟨f, fa, ha⟩ := a
  rintro ⟨listed, g, fb, hb⟩
  obtain rfl := (List.cons.inj (Hash.unique good ha hb).2).1
  have same := (List.cons.inj ((blocks_of_absorb good fa).symm.trans (blocks_of_absorb good fb))).1
  have tag : (5 : F) = ofNat kind := (List.cons.inj (List.cons.inj same).2).1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl <;> exact absurd tag (by decide)

/-- What a comparison fact in an earlier entry says. Facts have the empty
information digest, which no declaration has. -/
def LevelMeaning (log : Log) (e : Entry) : Prop :=
  Hash log 73 [] e.info → ∀ {x y : Digest}, LevelFact log 0 0 x y e.address →
    Leq (LevelHash.readLevel log x) (LevelHash.readLevel log y)

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {r : Frame} {log : Log} {arena : Nat → Vector F 8}

/-- The four compressions of a comparison fact and its address. -/
private theorem levelFact_of_row {route : Route} {ku kv : F} (left right state : Nat)
    (setup : Judgment.Setup params log) (compress : UnitCompressLogged log events)
    (live : cell r.cur route.gateCol = 1)
    (first : ((2, zero ++ levelHeader ku kv ++ rowDigest r state), (1 : F)) ∈ events)
    (second : emit params r (route.rowStep state (.row left)) ∈ events)
    (third : emit params r (route.rowStep (state + 8) (.row right)) ∈ events)
    (last : emit params r (route.seedStep 256 (.row (state + 16)) (state + 24)) ∈ events) :
    LevelFact log ku kv (rowDigest r left) (rowDigest r right) (rowDigest r (state + 24)) := by
  have c0 := compress _ _ _ (by decide) (by rfl) (by simp [rowDigest]) first
  have eq : List.zipWith (· + ·) (rowDigest r state) zero = rowDigest r state := by
    apply List.ext_getElem (by simp [rowDigest, zero])
    intro i _ _
    simp only [zero, List.getElem_zipWith, List.getElem_replicate, Fin.add_zero]
  rw [eq] at c0
  have c1 := logged_rowStep state (.row left) compress live second
  have c2 := logged_rowStep (state + 8) (.row right) compress live third
  have c3 := logged_seedStep 256 (.row (state + 16)) (state + 24) setup.address.negative compress
    live last
  simp only [read_row] at c1 c2 c3
  exact ⟨_, .step c0 (.step c1 (.step c2 .done)), .step setup.address.start (.step c3 .done)⟩

/-- A level digest that this batch opens reads as the level at its identifier. -/
private theorem read_digest (batch : Batch key params pvs heights traces events)
    (hashes : LevelHash.checkInventory key = true) (levels : Levels.checkAir key = true)
    (arrays : Arrays.checkInventory key = true)
    (replay : SetupReplay arena params log) (compress : UnitCompressLogged log events)
    (good : ¬Bad log) {id : F} {digest : Digest}
    (sent : ((30, id :: digest), (1 : F)) ∈ events) :
    LevelHash.readLevel log digest = Levels.read traces id :=
  (LevelHash.level_fields_agree_of_evaluate
    (decoders := Judgment.decoder key params events (fun _ => 0) traces) batch hashes levels rfl
    (LevelHash.arrayStore_of_batch batch levels arrays) replay good compress).1 sent

/-- An import row at zero offsets compares the levels that this batch reads
at its two identifiers. -/
theorem importedLeq {valid : Entry → Prop}
    (batch : Batch key params pvs heights traces events)
    (hashes : LevelHash.checkInventory key = true) (levels : Levels.checkAir key = true)
    (arrays : Arrays.checkInventory key = true)
    (replay : SetupReplay arena params log) (compress : UnitCompressLogged log events)
    (good : ¬Bad log) (prior : ImportsBacked log valid events)
    (sound : ∀ e, valid e → LevelMeaning log e) : ImportedLeq params traces events := by
  rintro u v ⟨r, h, rfl, left, rfl, right⟩
  have setup := Judgment.Setup.of_replay replay
  have gate : cell r.cur importRoute.gateCol = 1 := h.live
  have header := h.request (bus := 2)
    (message := List.replicate 8 (k 0) ++ [k 90, k 5, c 4, c 5, k 0, k 0, k 0, k 0] ++
      (List.range' 26 8).map c) (by decide)
  have fact := levelFact_of_row (route := importRoute) (ku := cell r.cur 4) (kv := cell r.cur 5)
    10 18 26 setup compress gate header
    (h.send (by decide)) (h.send (by decide)) (h.send (by decide))
  rw [left, right] at fact
  have c0 := logged_seedStep (route := importRoute) 384 (.row 50) 58 setup.core.negative compress
    gate (h.send (by decide))
  have c1 := logged_rowStep (route := importRoute) 58 (.params 304) compress gate
    (h.send (by decide))
  have c2 := logged_rowStep (route := importRoute) 66 (.params 352) compress gate
    (h.send (by decide))
  simp only [read_row, read_params] at c0 c1 c2
  have core : Entry.Opens log (rowDigest r 74)
      ⟨rowDigest r 50, paramDigest params 304, paramDigest params 352⟩ :=
    .step setup.core.header (.step c0 (.step c1 (.step c2 .done)))
  have occurrence : ((119, cell r.cur 1 :: rowDigest r 74), (-1 : F)) ∈ events := by
    have sent := h.send (it := ⟨119, c 1 :: (List.range' 74 8).map c, .neg (c 0), 1⟩) (by decide)
    simp only [emit, total, show cell r.cur 0 = 1 from h.live] at sent
    exact sent
  have meaning := sound _ ((prior.2 _ occurrence).read good core) setup.info fact
  have read {id : F} {digest : Digest} := read_digest (id := id) (digest := digest) batch hashes
    levels arrays replay compress good
  have x := read (h.request (bus := 30) (message := c 2 :: (List.range' 10 8).map c) (by decide))
  have y := read (h.request (bus := 30) (message := c 3 :: (List.range' 18 8).map c) (by decide))
  exact (congrArg₂ Leq x y).mp meaning

/-- The hash chain of an exported comparison. -/
def exportRoute : Route :=
  ⟨45, 19, 120, 1, 87, 0, .chain 14 (.row 55) (.params 304) (.params 352) 63⟩

/-- The export of a comparison whose rank is at least one. Fields rank 2,
left 7, right 8, kl 9 and kr 10, then the digests of the two levels at 15
and 23. -/
def exported : Member where
  air := 45
  selector := 0
  mult := 87
  grouped := false
  bus := 120
  message := c 1 :: (List.range' 79 8).map c
  zeros := []
  reads := [need 0 30 (c 7 :: (List.range' 15 8).map c),
    need 0 30 (c 8 :: (List.range' 23 8).map c),
    need 0 2 (List.replicate 8 (k 0) ++ [k 90, k 5, c 9, c 10, k 0, k 0, k 0, k 0] ++
      (List.range' 31 8).map c),
    exportRoute.rowStep 31 (.row 15), exportRoute.rowStep 39 (.row 23),
    exportRoute.seedStep 256 (.row 47) 55, need 0 22 [c 7, c 9, c 8, c 10, c 2]]
  splits := [natural 0 2, ⟨c 0, k (-1) +ₑ c 2, 5, 6⟩]

/-- AIR 45 is the export of a comparison. -/
def checkExport (key : OracleCircuit) : Bool :=
  (key.circuit.airs[45]?).any exported.matches

private theorem exported_active {a : Air} {out : List Event} {bus : Nat} {index : F}
    {core : Digest} (batch : Batch key params pvs heights traces events)
    (checked : checkExport key = true) (member : a ∈ key.circuit.airs)
    (provider : ProviderRow exportRoute a params r out events bus index core) :
    Active params events exported r := by
  have cover := (Generated.decodeCircuitChecked_iff.mp
    (Generated.decodeCheckedKernel_iff.mp batch.decoded).1).2
  obtain ⟨j, pos⟩ := List.getElem?_of_mem member
  have id := (HeightLimit.covers_at cover pos).1.symm.trans provider.airId
  rw [id] at pos
  have layout : exported.matches a = true := by
    have found := checked
    unfold checkExport at found
    rw [show key.circuit.airs[45]? = some a from pos] at found
    exact found
  exact ⟨provider.live, fun mem => (row_total provider.accepted).1 _ (exported.zero_mem layout mem),
    fun mem => provider.included _ (L.row_emit provider.accepted (exported.read_mem layout mem)),
    fun mem gate => (Range.split_of_row batch.bounds provider.accepted provider.included
      (exported.split_mem layout mem) gate).2⟩

/-- The checks for the export of comparisons. -/
structure ExportChecks (key : OracleCircuit) : Prop where
  layout : checkExport key = true
  comparisons : checkComparisons key = true
  hashes : LevelHash.checkInventory key = true
  levels : Levels.checkAir key = true
  arrays : Arrays.checkInventory key = true
  boundary : checkBoundary key = true
  cores : ExportCore.checkInventory key = true

/-- An exported comparison holds between the levels of its two digests. Its
rank is at least one, so a local rule proves it and both offsets are zero. -/
private theorem level_export {a : Air} {out : List Event} {bus : Nat} {index : F} {core : Digest}
    (batch : Batch key params pvs heights traces events) (checks : ExportChecks key)
    (reads : LevelReads traces events) (imports : ImportedLeq params traces events)
    (replay : SetupReplay arena params log) (compress : UnitCompressLogged log events)
    (good : ¬Bad log) (member : a ∈ key.circuit.airs)
    (provider : ProviderRow exportRoute a params r out events bus index core) :
    LevelMeaning log (exportRoute.entry params r) := by
  have h := exported_active batch checks.layout member provider
  have setup := Judgment.Setup.of_replay replay
  have gate : cell r.cur exportRoute.gateCol = 1 := h.live
  have request := h.request (bus := 22) (message := [c 7, c 9, c 8, c 10, c 2]) (by decide)
  have positive : cell r.cur 2 ≠ 0 := by
    intro z
    have small := h.bound (s := ⟨c 0, k (-1) +ₑ c 2, 5, 6⟩) (by decide) h.live
    simp only [total, z] at small
    exact absurd small (by decide)
  obtain ⟨left, right⟩ := comparison_offsets batch checks.comparisons positive request
  simp only [total] at left right
  simp only [List.map_cons, List.map_nil, total, left, right] at request
  have holds := leq_of_request batch checks.comparisons reads imports request
  have header := h.request (bus := 2)
    (message := List.replicate 8 (k 0) ++ [k 90, k 5, c 9, c 10, k 0, k 0, k 0, k 0] ++
      (List.range' 31 8).map c) (by decide)
  have fact := levelFact_of_row (route := exportRoute) (ku := cell r.cur 9) (kv := cell r.cur 10)
    15 23 31 setup compress gate header
    (h.send (by decide)) (h.send (by decide)) (h.send (by decide))
  rw [left, right] at fact
  intro _ x y opened
  change LevelFact log 0 0 x y ((Limbs.row 55).read params r) at opened
  rw [read_row] at opened
  obtain ⟨_, _, rfl, rfl⟩ := opened.unique good fact
  have read {id : F} {digest : Digest} := read_digest (id := id) (digest := digest) batch
    checks.hashes checks.levels checks.arrays replay compress good
  have x := read (h.request (bus := 30) (message := c 7 :: (List.range' 15 8).map c) (by decide))
  have y := read (h.request (bus := 30) (message := c 8 :: (List.range' 23 8).map c) (by decide))
  change Leq (LevelHash.readLevel log (rowDigest r 15)) (LevelHash.readLevel log (rowDigest r 23))
  exact (congrArg₂ Leq x y).mpr holds

/-- Every JudgmentExport request authenticates an entry whose comparison
facts hold. This is the statement that `importedLeq` needs of a later batch. -/
theorem levelMeaning_of_export {index : F} {core : Digest}
    (batch : Batch key params pvs heights traces events) (keys : KeyChecks key)
    (checks : ExportChecks key) (reads : LevelReads traces events)
    (imports : ImportedLeq params traces events)
    (replay : SetupReplay arena params log) (compress : UnitCompressLogged log events)
    (good : ¬Bad log) (sent : ((120, index :: core), (1 : F)) ∈ events) :
    Backed log (LevelMeaning log) core := by
  obtain ⟨_, balance, boundary⟩ := batch.balance
  obtain ⟨route, a, r, out, member, provider⟩ := ExportCore.provider_of_request batch.decoded
    checks.cores batch.evaluation balance boundary (.inr rfl) sent
  have setup := Judgment.Setup.of_replay replay
  refine ⟨_, provider.core_hash setup.core compress, ?_⟩
  obtain ⟨_, _, _, same⟩ := provider.received
  have bus : route.bus = 120 := congrArg (fun e : Event => e.1.1) same
  have among : route ∈ routes.filter (fun t => t.bus == 120) :=
    List.mem_filter.mpr ⟨provider.listed, by simpa using bus⟩
  have split : route = exportRoute ∨ route.air ∈ [37, 39, 41, 43] := by
    change route ∈ [_, _, _, _, _] at among
    simp only [List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl | rfl | rfl | rfl <;>
      first | exact .inl rfl | exact .inr (by decide)
  rcases split with rfl | judgment
  · exact level_export batch checks reads imports replay compress good member provider
  · obtain ⟨_, _, _, _, _, _, _, _, opened, _⟩ := Judgment.export_of_provider keys checks.boundary
      member provider judgment setup compress
    exact fun _ _ _ fact => (fact.not_judgment good opened).elim

end VLean.K.Family.Fields

#print axioms VLean.K.Family.Fields.importedLeq
#print axioms VLean.K.Family.Fields.levelMeaning_of_export
