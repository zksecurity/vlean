import Proof.K.Family.RecData.Request

/-! What an imported row says about its entry. The row computes the CORE of
the entry, which it requests from the imports, and the INFO_REC digest from
the columns of its RecData and RecK messages. So at rank zero the counts of a
request are the header fields of a recursor interface at the address of the
identifier, and an entry that the imports supply has this interface. The
header of an interface is unique in a log without collisions. -/

set_option autoImplicit false
namespace VLean.K.Family.RecData
open Swirl J0 Expressions ExportCore
open private initial_logged from Proof.K.Slot.Interface
open private row_logged from Proof.K.Point.Opening

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

/-- The interface digest of a recursor: the tag 70, the universe count, the
numbers of parameters, indices, motives and minor premises, the K flag and
the number of rules, followed by the name, the type and the rules. -/
def RecInfo (log : Log) (info : Digest) (arity np ni motives minors isK : F) (name type : Digest)
    (rules : List Digest) : Prop :=
  Absorb log zero ([70, arity, np, ni, motives, minors, isK, Swirl.ofNat rules.length] ::
    name :: type :: rules) info

theorem RecInfo.unique {log : Log} {info name type name' type' : Digest} {rules rules' : List Digest}
    {arity np ni motives minors isK arity' np' ni' motives' minors' isK' : F} (good : ¬Bad log)
    (left : RecInfo log info arity np ni motives minors isK name type rules)
    (right : RecInfo log info arity' np' ni' motives' minors' isK' name' type' rules') :
    arity = arity' ∧ np = np' ∧ ni = ni' ∧ motives = motives' ∧ minors = minors' ∧ isK = isK' ∧
      name = name' ∧ type = type' ∧ rules = rules' := by
  have eq := (blocks_of_absorb good left).symm.trans (blocks_of_absorb good right)
  simp only [List.cons.injEq, true_and, and_true] at eq
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, _⟩, h7, h8, h9⟩ := eq
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

/-- An imported row computes its interface and its CORE, hashes the universe
count of the slot and a K flag that is a bit, and bounds its counts. -/
def importMatches (a : Air) : Bool :=
  RecItem.checkImport a && a.zeros.contains (c 0 *ₑ (c 3 -ₑ c 25)) &&
    a.zeros.contains (c 0 *ₑ (c 80 *ₑ (k (-1) +ₑ c 80))) &&
    [68, 71, 74, 77, 81].all fun n => Range.splitMatches a (c 0) (c n) (c (n + 1)) (c (n + 2))

def checkImports (key : OracleCircuit) : Bool :=
  Slot.RecChain.checkInventory key && key.circuit.airs.all fun a => a.id != 56 || importMatches a

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events out : List Event}
  {a : Air} {r : Frame} {id pre np ni : F} {log : Log} {arena : Nat → Vector F 8}
  {valid : Entry → Prop}

/-- The entry of an imported row. -/
structure ImportedRow (params : Array F) (traces : List (Option Trace)) (events : List Event)
    (log : Log) (r : Frame) : Prop where
  request : ((41, cell r.cur 1 :: RecItem.importRoute.output.read params r), (1 : F)) ∈ events
  opens : Entry.Opens log (RecItem.importRoute.output.read params r) (RecItem.importRoute.entry params r)
  address : Address.read traces (cell r.cur 1) = (RecItem.importRoute.entry params r).address
  info : ∃ rules, RecInfo log (RecItem.importRoute.entry params r).info (cell r.cur 3) (cell r.cur 68)
    (cell r.cur 71) (cell r.cur 74) (cell r.cur 77) (cell r.cur 80) (rowDigest r 9) (rowDigest r 26) rules ∧
      rules.length = (cell r.cur 81).val
  bit : cell r.cur 80 = 0 ∨ cell r.cur 80 = 1
  bounds : (cell r.cur 68).val < 2 ^ 28 ∧ (cell r.cur 71).val < 2 ^ 28 ∧ (cell r.cur 74).val < 2 ^ 28 ∧
    (cell r.cur 77).val < 2 ^ 28 ∧ (cell r.cur 81).val < 2 ^ 28

theorem importedRow_of_source (batch : Batch key params pvs heights traces events)
    (checked : checkImports key = true) (replay : SetupReplay arena params log)
    (compress : UnitCompressLogged log events)
    (source : Source key params pvs traces events .imported a r out) :
    ImportedRow params traces events log r := by
  simp only [checkImports, Bool.and_eq_true] at checked
  obtain ⟨chains, rows⟩ := checked
  have airId : a.id = 56 := source.airId
  have layout := List.all_eq_true.mp rows a source.member
  simp only [airId, bne_self_eq_false, Bool.false_or, importMatches, Bool.and_eq_true,
    List.contains_iff_mem, RecItem.checkImport] at layout
  obtain ⟨⟨⟨⟨⟨⟨⟨_, plan⟩, pull⟩, core⟩, tied⟩, arity⟩, flag⟩, splits⟩ := layout
  have on : cell r.cur 0 = 1 := source.columns.live
  have accepted := source.accepted
  have included := source.included
  have satisfied := (row_total accepted).1
  have request : ((41, cell r.cur 1 :: RecItem.importRoute.output.read params r), (1 : F)) ∈ events := by
    simpa only [Slot.importRequest, List.map_cons, total, RecItem.importRoute, on, Limbs.read] using
      RecItem.sent_of_row accepted included pull
        (show total params r (Slot.importRequest RecItem.importRoute).count = 1 from on)
  have opens : Entry.Opens log (RecItem.importRoute.output.read params r)
      (RecItem.importRoute.entry params r) :=
    Route.opens_of_row accepted included (route := RecItem.importRoute) on rfl
      (fun reg mem => of_decide_eq_true (List.all_eq_true.mp core reg mem))
      (by intro s h; contradiction) (.of_replay layout_checked replay) compress
  have listed : RecItem.importRoute ∈ Slot.sources 27 := by
    simp [Slot.sources, Slot.importRoutes, RecItem.importRoute]
  have address := Slot.address_of_slot batch replay listed accepted included on
    (id := cell r.cur 1) rfl (List.any_eq_true.mp tied)
  have checks : RecItem.importPlan.initial ∈ a.interactions ∧ Point.rowStep 95 9 ∈ a.interactions ∧
      Point.rowStep 103 26 ∈ a.interactions ∧ Slot.Interface.recRequest ∈ a.interactions ∧
      Address.tied a (.cur 0) (Limbs.row 84).exprs (Limbs.row 50).exprs = true := by
    unfold Slot.Interface.Plan.check at plan
    simp only [Bool.and_eq_true, List.contains_iff_mem] at plan
    refine ⟨plan.1.1.1.1.1.2, by simpa [RecItem.importPlan, Slot.typeIndex] using plan.1.1.1.1.2,
      plan.1.1.1.2, ?_, plan.2⟩
    have rules := (Bool.or_eq_true_iff.mp plan.1.2).resolve_left (by decide)
    exact List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp rules).2
  have first := initial_logged (p := RecItem.importPlan) (by decide) compress on
    (included _ (L.row_emit accepted checks.1))
  have name := row_logged 95 9 compress on (included _ (L.row_emit accepted checks.2.1))
  have type := row_logged 103 26 compress on (included _ (L.row_emit accepted checks.2.2.1))
  have finish : rowDigest r 84 = (RecItem.importRoute.entry params r).info := by
    have eq := Address.tied_sound satisfied (show total params r (.cur 0) = 1 from on) checks.2.2.2.2
    simpa only [RecItem.importRoute, Route.entry, read_row, Limbs.exprs, rowDigest,
      List.map_map, Function.comp_def, total] using eq
  have suffix : ((40, [cell r.cur 1, cell r.cur 81] ++ rowDigest r 111 ++ rowDigest r 84), (1 : F)) ∈
      events := by
    simpa only [Slot.Interface.recRequest, List.map_append, List.map_cons, List.map_nil, total,
      rowDigest, Limbs.exprs, List.map_map, Function.comp_def] using
      RecItem.sent_of_row accepted included checks.2.2.2.1 on
  obtain ⟨rules, rest, count⟩ := Slot.RecChain.suffix batch chains compress (by simp [rowDigest]) suffix
  have universes : cell r.cur 3 = cell r.cur 25 := by
    have := satisfied _ arity
    simp only [total, on, Fin.one_mul] at this
    grind
  have bit := satisfied _ flag
  simp only [total, on, Fin.one_mul] at bit
  have bound (n : Nat) (mem : n ∈ [68, 71, 74, 77, 81]) : (cell r.cur n).val < 2 ^ 28 :=
    (Range.split_of_row batch.bounds accepted included (List.all_eq_true.mp splits n mem) on).2
  refine ⟨request, opens, address, ⟨rules, ?_, count⟩, ?_, bound _ (by decide), bound _ (by decide),
    bound _ (by decide), bound _ (by decide), bound _ (by decide)⟩
  · have total : Swirl.ofNat rules.length = cell r.cur 81 := by
      apply Fin.ext
      rw [count]
      exact Nat.mod_eq_of_lt (cell r.cur 81).isLt
    rw [RecInfo, total, universes, ← finish]
    exact .step first (.step name (.step type rest))
  · rcases (babyBear_mul_eq_zero _ _).mp bit with off | on
    · exact .inl off
    · exact .inr (by grind)

/-- An entry that the imports supply, with the interface of a recursor at the
address of the identifier `id`. -/
def SuppliedRecursor (log : Log) (valid : Entry → Prop) (traces : List (Option Trace)) (id : F)
    (header : (arity np ni motives minors isK : F) → Prop) : Prop :=
  ∃ e, valid e ∧ Address.read traces id = e.address ∧ ∃ arity np ni motives minors isK name type rules,
    RecInfo log e.info arity np ni motives minors isK name type rules ∧ rules.length < 2 ^ 28 ∧
      (isK = 0 ∨ isK = 1) ∧ header arity np ni motives minors isK

private theorem supplied {header : F → F → F → F → F → F → Prop} (good : ¬Bad log)
    (prior : ImportsBacked log valid events) (row : ImportedRow params traces events log r)
    (holds : header (cell r.cur 3) (cell r.cur 68) (cell r.cur 71) (cell r.cur 74) (cell r.cur 77)
      (cell r.cur 80)) : SuppliedRecursor log valid traces (cell r.cur 1) header := by
  obtain ⟨rules, info, count⟩ := row.info
  exact ⟨_, (prior.1 _ row.request).read good row.opens, row.address, _, _, _, _, _, _, _, _, _, info,
    count ▸ row.bounds.2.2.2.2, row.bit, holds⟩

/-- **RecData at rank zero.** An imported row gives the index count of the
interface, and a prefix that counts its parameters, motives and minor
premises. -/
theorem supplied_of_recData (batch : Batch key params pvs heights traces events)
    (checked : checkImports key = true) (replay : SetupReplay arena params log)
    (compress : UnitCompressLogged log events) (good : ¬Bad log)
    (prior : ImportsBacked log valid events)
    (row : ∃ a r out, Source key params pvs traces events .imported a r out ∧ cell r.cur 1 = id ∧
      pre = cell r.cur 68 + cell r.cur 74 + cell r.cur 77 ∧ ni = cell r.cur 71) :
    SuppliedRecursor log valid traces id fun _ np' ni' motives minors _ =>
      ni' = ni ∧ pre.val = np'.val + motives.val + minors.val := by
  obtain ⟨a, r, out, source, rfl, rfl, rfl⟩ := row
  have row := importedRow_of_source batch checked replay compress source
  refine supplied good prior row ⟨rfl, ?_⟩
  have := row.bounds
  rw [Fin.val_add, Fin.val_add]
  omega

/-- **RecK at rank zero.** The interface has the parameter count of the
request and the K flag 1. -/
theorem supplied_of_recK (batch : Batch key params pvs heights traces events)
    (checked : checkImports key = true) (replay : SetupReplay arena params log)
    (compress : UnitCompressLogged log events) (good : ¬Bad log)
    (prior : ImportsBacked log valid events)
    (row : ∃ a r out, Source key params pvs traces events .imported a r out ∧ cell r.cur 1 = id ∧
      np = cell r.cur 68 ∧ cell r.cur 80 = 1) :
    SuppliedRecursor log valid traces id fun _ np' _ _ _ isK => np' = np ∧ isK = 1 := by
  obtain ⟨a, r, out, source, rfl, rfl, flag⟩ := row
  exact supplied good prior (importedRow_of_source batch checked replay compress source) ⟨rfl, flag⟩

end VLean.K.Family.RecData
