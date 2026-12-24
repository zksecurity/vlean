import Proof.K.Nested.Formation.Names

/-! Checks of the name and flag registers on a concrete key, with mutation
controls, and an example in which the premises of the name theorem hold. -/

set_option autoImplicit false
namespace VLean.K.Nested.Formation.Names
open Swirl J0 Expressions ExportCore GroupedExport
open EndToEnd.Encoder (ReadsName nameAt)
open Header (Tables)
open private nameDepth from Proof.EndToEnd.Readback.Name

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

/-! ## The registers of AIR 242 -/

private def edit (key : OracleCircuit) (f : Air → Air) : OracleCircuit :=
  { key with circuit := { key.circuit with airs := key.circuit.airs.map fun a => if a.id = 242 then f a else a } }

private def reject (check : OracleCircuit → Bool) (key : OracleCircuit) (label : String) (f : Air → Air) :
    IO Unit := do
  let some original := key.circuit.airs[242]? | throw (IO.userError "Missing AIR 242")
  let altered := f original
  if altered.zeros == original.zeros && altered.interactions == original.interactions then
    throw (IO.userError s!"Mutation left AIR 242 unchanged ({label})")
  if check (edit key f) then throw (IO.userError s!"Recursor name inventory accepted mutation ({label})")

private def swap (old new : Interaction) (a : Air) : Air :=
  { a with interactions := a.interactions.map fun it => if it == old then new else it }

private def message (it : Interaction) (ms : List Swirl.Expr) : Interaction := { it with message := ms }

private def drop (z : Swirl.Expr) (a : Air) : Air := { a with zeros := a.zeros.filter (· != z) }

/-- The limb equalities of a name in the slot record with the computed name. -/
private def tie (gate left right : Nat) : List Swirl.Expr :=
  (List.range 8).flatMap fun i =>
    [.mul (c gate) (.sub (c (left + i)) (c (right + i))), .mul (c gate) (.sub (c (right + i)) (c (left + i)))]

/-- The head of a recursor's interface with K flag `flag`. -/
private def flagged (s : Nested.Start) (flag : F) : Interaction :=
  headerStep s.gate 70 s.head.arity (s.head.fields.set 4 (k flag)) s.head.state

/-- The inventories hold on the key and reject a key without one of the name
registers, or with another prefix, another suffix or another K flag. -/
def checkConcrete (key : OracleCircuit) : IO Unit := do
  unless Nested.checkInventory key && Heads.checkInventory key do
    throw (IO.userError "The rows that name the nested recursors differ from the inventory")
  let some a := key.circuit.airs[242]? | throw (IO.userError "Missing AIR 242")
  let mut count := 0
  let names := Heads.checkInventory
  let empty : Interaction := ⟨0, [], k 0, 0⟩
  reject names key "original name without its hash" (swap Heads.originalName empty)
  reject names key "original name under the recursor's own name"
    (swap Heads.originalName (message Heads.originalName
      (Heads.originalName.message.take 8 ++ (Limbs.row 192).exprs ++ Heads.originalName.message.drop 16)))
  reject names key "auxiliary name without its header" (swap Heads.auxiliaryHeader empty)
  reject names key "auxiliary name with the length of rec"
    (swap Heads.auxiliaryHeader (message Heads.auxiliaryHeader (Heads.auxiliaryHeader.message.set 9 (k 3))))
  reject names key "auxiliary name under the recursor's own name"
    (swap (compressStep 53 316 82 324) (compressStep 53 316 184 324))
  reject names key "auxiliary name of another member"
    (swap ⟨8, [c 67, k 0, c 98], c 53, 1⟩ ⟨8, [c 67, k 1, c 98], c 53, 1⟩)
  count := count + 6
  for (z, n) in Heads.digitZeros.zipIdx do
    reject names key s!"digit constraint {n}" (drop z)
    count := count + 1
  for (it, n) in Heads.digitLookups.zipIdx do
    reject names key s!"digit range {n}" (swap it empty)
    count := count + 1
  for z in tie 52 192 331 ++ tie 53 184 324 do
    if a.zeros.contains z then
      reject names key "limb of the recursor name" (drop z)
      count := count + 1
  for s in Nested.starts do
    reject Nested.checkInventory key s!"K flag at selector {s.gate}" (swap (flagged s 0) (flagged s 1))
    count := count + 1
  unless count == 6 + Heads.digitZeros.length + Heads.digitLookups.length + 16 + 2 do
    throw (IO.userError s!"Unexpected number of recursor name controls: {count}")
  IO.println s!"Matched the names and K flags of the nested recursors in AIR 242 and rejected {count} changed keys"

/-! ## The premises of the name theorem hold together

The type `N` has the recursor `N.rec` and one auxiliary recursor `N.rec_1`. -/

private def d (x : F) : Digest := [x, 0, 0, 0, 0, 0, 0, 0]

private def exampleLog : Log :=
  [⟨zero, [32, 0, 0, 0, 0, 0, 0, 0], d 20⟩,
    ⟨zero, stringHeader "N", d 101⟩, ⟨d 101, d 20, d 21⟩,
    ⟨zero, stringHeader "rec", d 102⟩, ⟨d 102, d 21, d 22⟩,
    ⟨zero, stringHeader "rec_1", d 103⟩, ⟨d 103, d 21, d 23⟩]

private def slot (id kind name : F) : Event :=
  ((7, [id, kind, 0, 9, 0, 0, 0, 1] ++ (d name ++ d (name + 50))), 1)

private def exampleEvents : List Event := [slot 1 4 21, slot 2 6 22, slot 3 6 23]

private def exampleTables : Tables :=
  ⟨[{ slot := 1, numIndices := 0, type := 9, typeR := 9, ctors := [] }],
    [{ slot := 2, numIndices := 0, target := 0, type := 9, cls := 0, gty := 9, rules := [] },
      { slot := 3, numIndices := 0, target := 1, type := 9, cls := 1, gty := 9, rules := [] }]⟩

private theorem example_good : ¬Bad exampleLog := by
  unfold Bad
  decide

private theorem example_name : ReadsName exampleLog (d 21) (.str .anonymous "N") := by
  have root : ReadsName exampleLog (d 20) .anonymous := by
    refine ⟨1, ?_⟩
    rintro (_|n) hn
    · omega
    rw [nameDepth, blocks_of_absorb (bs := [[32, 0, 0, 0, 0, 0, 0, 0]]) example_good (.step (by decide) .done)]
    rfl
  exact reads_suffixed example_good (by decide) root
    (.step (next := d 101) (by decide) (.step (by decide) .done))

private theorem example_slot {id : F} {g : Digest} (h : SlotName exampleEvents id g) :
    (id = 1 → g = d 21) ∧ (id = 2 → g = d 22) ∧ (id = 3 → g = d 23) := by
  obtain ⟨kind, fields, sent, rfl⟩ := h
  simp only [exampleEvents, slot, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, List.cons_append,
    List.cons.injEq, true_and, and_true] at sent
  rcases sent with ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ <;>
    exact ⟨by decide, by decide, by decide⟩

private theorem example_digests : RecursorNames exampleLog exampleEvents exampleTables where
  original := by
    intro i m x memAt at_
    match i with
    | 0 =>
      cases memAt
      cases at_
      exact ⟨d 21, d 22, ⟨4, _, .head _, rfl⟩, ⟨6, _, .tail _ (.head _), rfl⟩,
        .step (next := d 102) (by decide) (.step (by decide) .done)⟩
    | n + 1 => exact absurd memAt (by simp [exampleTables])
  auxiliary := by
    intro n first x firstAt at_
    cases firstAt
    match n with
    | 0 =>
      cases at_
      exact ⟨by decide, d 21, d 23, ⟨4, _, .head _, rfl⟩, ⟨6, _, .tail _ (.tail _ (.head _)), rfl⟩,
        .step (next := d 103) (by decide) (.step (by decide) .done)⟩
    | n + 1 => exact absurd at_ (by simp [exampleTables, Nat.add_left_comm])

/-- The labels of the three indices of the example. -/
private noncomputable def exampleLabels (n : Nat) : ConLeche.Name := nameAt exampleLog (d (ofNat (n + 20)))

/-- The premises hold for a block with an original and an auxiliary recursor,
and the theorem gives the names that Lean generates. -/
example (dec : Decoders) (slots : dec.slot = Fin.val) (traces : List (Option Trace)) (r : Frame) :
    let p := exampleTables.publicBlock dec traces r exampleLabels fun _ => false
    RecursorFields p ∧
      p.original.members.map (·.recursor.name) = [.str (.str .anonymous "N") "rec"] ∧
      p.auxiliary.map (·.constant.name) = [.str (.str .anonymous "N") "rec_1"] := by
  intro p
  have fields : RecursorFields p := by
    refine fields_of_names (name := nameAt exampleLog) example_digests ?_ ⟨?_, ?_⟩ fun _ _ => rfl
    · intro m mem g at_
      simp only [exampleTables, List.mem_singleton] at mem
      subst mem
      rw [(example_slot at_).1 rfl]
      exact nameAt_extends example_good ⟨_, example_name⟩
    · intro m mem g at_
      simp only [exampleTables, List.mem_singleton] at mem
      subst mem
      rw [(example_slot at_).1 rfl, slots]
      rfl
    · intro x mem g at_
      simp only [exampleTables, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl
      · rw [(example_slot at_).2.1 rfl, slots]
        rfl
      · rw [(example_slot at_).2.2 rfl, slots]
        rfl
  have former : exampleLabels (dec.slot 1) = .str .anonymous "N" := by
    rw [slots]
    exact example_name.eq
  refine ⟨fields, ?_, ?_⟩
  · have at_ := (fields.originalNames _ (List.mem_singleton.mpr rfl)).1
    exact congrArg (fun n => [n]) (at_.trans (congrArg (fun n => ConLeche.Name.str n "rec") former))
  · have at_ := fields.auxNames 0 _ _ rfl rfl
    exact congrArg (fun n => [n]) (at_.trans (congrArg (fun n => ConLeche.Name.str n "rec_1") former))

end VLean.K.Nested.Formation.Names
