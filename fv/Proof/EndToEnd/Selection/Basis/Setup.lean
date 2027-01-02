import Proof.EndToEnd.Selection.Basis.Block
import Proof.EndToEnd.Selection.Basis.Pins
import Proof.EndToEnd.Readback.Pins.Trace

/-! The encoded `Nat` and `Eq` blocks of a claim are blocks of the setup.

The kernel checks the pinned records against the generated setup, with the
level parameters of the pins. `block_node` then gives the setup nodes of the
public addresses for any level parameters. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Selection.Basis
open Swirl Encoder
open ConLeche (eqName eqReflName natName natZeroName natSuccName ConstantInfo ConstantVal)
open ReservedNames.Catalog.Read (Next generated)
open private encodeDeclaration from Proof.EndToEnd.Encoder
open private BlockShape.members from Proof.EndToEnd.Encoder.Declaration
open private build_bind_iff from Proof.EndToEnd.EncodingSchedule
open private flat from Proof.EndToEnd.Readback.Pins.Trace

/-- Each entry has a tag, the fields of a header, a node and its arguments. -/
def entriesOk (next : Next) (entries : List (Nat × List Nat × Nat × List Nat)) : Bool :=
  entries.all fun e => decide (args next e.1 e.2.1 e.2.2.1 = some e.2.2.2)

def natEntries : List (Nat × List Nat × Nat × List Nat) := [
  (54, addressFields ++ [0, 0, 0], 614, [613]), (54, addressFields ++ [1, 0, 0], 616, [613]),
  (54, addressFields ++ [1, 0, 1], 618, [613]),
  (58, [], 613, [514, 612]), (52, [0, 0, 1], 514, [513]),
  (61, [4], 612, [521, 530, 538, 611]),
  (59, [0, 0, 0], 521, [520]), (59, [1, 0, 0], 530, [529]),
  (59, [1, 0, 1], 538, [537]), (59, [2, 0, 0], 611, [610]),
  (60, [0, 0, 0], 526, []), (60, [1, 0, 0], 550, []),
  (60, [1, 0, 1], 561, []), (60, [2, 0, 0], 591, [])]

/-- The coordinates of the members, as nodes of the setup. -/
def natTable : List (ConLeche.Name × Nat) :=
  [(natName, 526), (natZeroName, 550), (natSuccName, 561), (natName.str "rec", 591)]

def rulesOf : ConstantInfo → List ConLeche.RecRule
  | .recInfo _ _ _ _ rules => rules
  | _ => []

def natOk (next : Next) : Bool :=
  entriesOk next natEntries &&
  specOk next [(natName, 0, 0)] ConLeche.natA.toConstantVal
    [ConLeche.natZeroA.toConstantVal, ConLeche.natSuccA.toConstantVal] 513 &&
  plainOk next natTable 68 [0, 0, 0, 2, 1] ConLeche.natA.toConstantVal 520 &&
  plainOk next natTable 69 [0, 0, 0] ConLeche.natZeroA.toConstantVal 529 &&
  plainOk next natTable 69 [0, 0, 1] ConLeche.natSuccA.toConstantVal 537 &&
  recursorOk next natTable [1, 0, 0, 1, 2, 0, 2] ConLeche.natRecA.toConstantVal
    (rulesOf ConLeche.natRecA) 610

def eqEntries : List (Nat × List Nat × Nat × List Nat) := [
  (54, addressFields ++ [0, 0, 0], 3072, [3071]),
  (58, [], 3071, [3016, 3070]), (52, [1, 2, 1], 3016, [3015]),
  (61, [3], 3070, [3021, 3032, 3069]),
  (59, [0, 0, 0], 3021, [3020]), (59, [1, 0, 0], 3032, [3031]), (59, [2, 0, 0], 3069, [3068]),
  (60, [0, 0, 0], 526, []), (60, [1, 0, 0], 550, []), (60, [2, 0, 0], 591, [])]

def eqTable : List (ConLeche.Name × Nat) :=
  [(eqName, 526), (eqReflName, 550), (eqName.str "rec", 591)]

def eqOk (next : Next) : Bool :=
  entriesOk next eqEntries &&
  specOk next [(eqName, 0, 1)] ConLeche.eqA.toConstantVal [ConLeche.eqReflA.toConstantVal] 3015 &&
  plainOk next eqTable 68 [1, 2, 1, 1, 0] ConLeche.eqA.toConstantVal 3020 &&
  plainOk next eqTable 69 [1, 2, 0] ConLeche.eqReflA.toConstantVal 3031 &&
  recursorOk next eqTable [2, 2, 1, 1, 1, 1, 1] ConLeche.eqRecA.toConstantVal
    (rulesOf ConLeche.eqRecA) 3068

set_option maxRecDepth 10000 in
theorem nat_checked : natOk generated = true := by
  unfold generated
  rw [K.SetupData.steps, Array.toList_flatten, flat]
  decide +kernel

set_option maxRecDepth 10000 in
theorem eq_checked : eqOk generated = true := by
  unfold generated
  rw [K.SetupData.steps, Array.toList_flatten, flat]
  decide +kernel

theorem entry {entries : List (Nat × List Nat × Nat × List Nat)}
    (ok : entriesOk generated entries = true) {tag n : Nat} {fields nodes : List Nat}
    (mem : (tag, fields, n, nodes) ∈ entries) : args generated tag fields n = some nodes :=
  of_decide_eq_true (List.all_eq_true.mp ok _ mem)

variable {arena : Nat → Vector F 8} {params : Array F} {log : J0.Log} {ds : Array Digest}
  {table prior next : Addresses} {s f : Schedule} {np : Nat} {caps : ConLeche.IndCaps}

/-- The addresses of `Nat` and its constructors in a claim are setup nodes. -/
theorem nat_nodes (shared : Shared arena params log) {u : ConLeche.Name}
    (at_ : EncodedAt log ds table (.indDecl (withCaps caps (natCopy u)) np) prior next s f) :
    ∀ e ∈ [(natName, 614), (natZeroName, 616), (natSuccName, 618)],
      ∃ a, table.lookup e.1 = some a ∧ At arena ds a.digest e.2 := by
  have built := at_.built
  rw [encodeDeclaration] at built
  obtain ⟨b, _, inspect, tail⟩ := build_bind_iff.mp built
  obtain ⟨inspected, rfl⟩ := built_option inspect
  obtain ⟨rfl, rfl, rfl⟩ := nat_shape inspected
  obtain ⟨new, last, step, done⟩ := build_bind_iff.mp tail
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj done)
  have ok := nat_checked
  simp only [natOk, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨entries, spec⟩, former⟩, zero⟩, succ⟩, recursor⟩ := ok
  have none (pin : ConstantVal) (empty : pin.levelParams = []) : Renames [] pin :=
    ⟨.nil, by rw [empty]⟩
  have one : Renames [u] ConLeche.natRecA.toConstantVal := ⟨List.nodup_singleton u, rfl⟩
  have specified (addresses : Addresses) : List.Forall₂ (fun p n => Yields log ds (specHash
      ⟨addresses, [(natName, 0, 0)]⟩ p) fun i => At arena ds i n)
      [((⟨0, 0, 0, ConLeche.natA⟩ : Member),
        [(⟨1, 0, 0, ConLeche.natZeroA⟩ : Member), ⟨1, 0, 1, ConLeche.natSuccA⟩])] [513] :=
    .cons (spec_node (qs := []) (pin := ConLeche.natA.toConstantVal)
      (pins := [ConLeche.natZeroA.toConstantVal, ConLeche.natSuccA.toConstantVal])
      shared rfl (none _ rfl)
      (.cons ⟨rfl, none _ rfl⟩ (.cons ⟨rfl, none _ rfl⟩ .nil)) spec) .nil
  have located : List.Forall₂ (fun (m : Member) n => args generated 60 m.fields n = some [])
      (BlockShape.members (natShape u)) [526, 550, 561, 591] :=
    .cons (entry entries (by decide)) (.cons (entry entries (by decide))
      (.cons (entry entries (by decide))
        (.cons (entry entries (fields := [2, 0, 0]) (by decide)) .nil)))
  have atNat (scope : Addresses) :
      Yields log ds (memberInfo (natShape u) scope ⟨0, 0, 0, ConLeche.natA⟩)
        fun i => Knows arena ds scope natTable → At arena ds i 520 := by
    have made := Yields.late (ds := ds) (addresses := scope) (table := natTable) fun knows =>
      former_node (b := natShape u) (i := 0) (caps := {}) (indices := 0) (qs := []) shared knows
      (none ConLeche.natA.toConstantVal rfl) rfl rfl
    exact made.mono fun _ h knows => h knows former
  have atZero (scope : Addresses) :
      Yields log ds (memberInfo (natShape u) scope ⟨1, 0, 0, ConLeche.natZeroA⟩)
        fun i => Knows arena ds scope natTable → At arena ds i 529 := by
    have made := Yields.late (ds := ds) (addresses := scope) (table := natTable) fun knows =>
      constructor_node (b := natShape u) (i := 0) (j := 0) (np := 0) (nf := 0)
      (parent := natName) (qs := []) shared knows (none ConLeche.natZeroA.toConstantVal rfl)
    exact made.mono fun _ h knows => h knows zero
  have atSucc (scope : Addresses) :
      Yields log ds (memberInfo (natShape u) scope ⟨1, 0, 1, ConLeche.natSuccA⟩)
        fun i => Knows arena ds scope natTable → At arena ds i 537 := by
    have made := Yields.late (ds := ds) (addresses := scope) (table := natTable) fun knows =>
      constructor_node (b := natShape u) (i := 0) (j := 1) (np := 0) (nf := 1)
      (parent := natName) (qs := []) shared knows (none ConLeche.natSuccA.toConstantVal rfl)
    exact made.mono fun _ h knows => h knows succ
  have atRec (scope : Addresses) :
      Yields log ds (memberInfo (natShape u) scope ⟨2, 0, 0, ConLeche.natRecA.atLps [u]⟩)
        fun i => Knows arena ds scope natTable → At arena ds i 610 := by
    have made := Yields.late (ds := ds) (addresses := scope) (table := natTable) fun knows =>
      recursor_node (b := natShape u) (i := 0) (major := 3) (pre := 3) (k := false)
      shared knows one (rulesOf ConLeche.natRecA)
    exact made.mono fun _ h knows => h knows recursor
  have exposed : List.Forall₂ (fun (m : Member) n => ∃ info,
      args generated 59 m.fields n = some [info] ∧ ∀ scope : Addresses,
        Yields log ds (memberInfo (natShape u) scope m) fun i =>
          Knows arena ds scope natTable → At arena ds i info)
      (BlockShape.members (natShape u)) [521, 530, 538, 611] :=
    .cons ⟨520, entry entries (by decide), atNat⟩
      (.cons ⟨529, entry entries (by decide), atZero⟩
      (.cons ⟨537, entry entries (by decide), atSucc⟩
      (.cons ⟨610, entry entries (fields := [2, 0, 0]) (by decide), atRec⟩ .nil)))
  have nodes := ((block_node shared (b := natShape u) (first := ⟨0, 0, 0, ConLeche.natA⟩) rfl
    (specified _) located exposed (structureRoot := 514) (interfaceRoot := 612) (block := 613)
    (entry entries (fields := [0, 0, 1]) (by decide)) (entry entries (fields := [4]) (by decide))
    (entry entries (by decide))).holds step at_.logged).2
  obtain ⟨⟨na, a⟩, _, ⟨rfl, ha⟩, more, rfl⟩ := List.forall₂_cons_left_iff.mp nodes
  obtain ⟨⟨nb, b⟩, _, ⟨rfl, hb⟩, last, rfl⟩ := List.forall₂_cons_left_iff.mp more
  obtain ⟨⟨nc, c⟩, _, ⟨rfl, hc⟩, _, rfl⟩ := List.forall₂_cons_left_iff.mp last
  intro e mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact ⟨a, at_.lookup (List.mem_cons_self), ha (entry entries (by decide))⟩
  · exact ⟨b, at_.lookup (List.mem_cons_of_mem _ List.mem_cons_self),
      hb (entry entries (by decide))⟩
  · exact ⟨c, at_.lookup (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)),
      hc (entry entries (by decide))⟩

/-- The address of `Eq` in a claim is a setup node. -/
theorem eq_node (shared : Shared arena params log) {v u : ConLeche.Name} (nodup : [v, u].Nodup)
    (at_ : EncodedAt log ds table (.indDecl (withCaps caps (eqCopy v u)) np) prior next s f) :
    ∃ a, table.lookup eqName = some a ∧ At arena ds a.digest 3072 := by
  have built := at_.built
  rw [encodeDeclaration] at built
  obtain ⟨b, _, inspect, tail⟩ := build_bind_iff.mp built
  obtain ⟨inspected, rfl⟩ := built_option inspect
  obtain ⟨rfl, rfl, rfl⟩ := eq_shape inspected
  obtain ⟨new, last, step, done⟩ := build_bind_iff.mp tail
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj done)
  have ok := eq_checked
  simp only [eqOk, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨entries, spec⟩, former⟩, intro_⟩, recursor⟩ := ok
  have one (pin : ConstantVal) (size : pin.levelParams.length = 1) : Renames [u] pin :=
    ⟨List.nodup_singleton u, size.symm⟩
  have two : Renames [v, u] ConLeche.eqRecA.toConstantVal := ⟨nodup, rfl⟩
  have specified (addresses : Addresses) : List.Forall₂ (fun p n => Yields log ds (specHash
      ⟨addresses, [(eqName, 0, 1)]⟩ p) fun i => At arena ds i n)
      [((⟨0, 0, 0, ConLeche.eqA.atLps [u]⟩ : Member),
        [(⟨1, 0, 0, ConLeche.eqReflA.atLps [u]⟩ : Member)])] [3015] :=
    .cons (spec_node (qs := [u]) (pin := ConLeche.eqA.toConstantVal)
      (pins := [ConLeche.eqReflA.toConstantVal]) shared rfl (one _ rfl)
      (.cons ⟨rfl, one _ rfl⟩ .nil) spec) .nil
  have located : List.Forall₂ (fun (m : Member) n => args generated 60 m.fields n = some [])
      (BlockShape.members (eqShape v u)) [526, 550, 591] :=
    .cons (entry entries (fields := [0, 0, 0]) (by decide))
      (.cons (entry entries (fields := [1, 0, 0]) (by decide))
        (.cons (entry entries (fields := [2, 0, 0]) (by decide)) .nil))
  have atEq (scope : Addresses) :
      Yields log ds (memberInfo (eqShape v u) scope ⟨0, 0, 0, ConLeche.eqA.atLps [u]⟩)
        fun i => Knows arena ds scope eqTable → At arena ds i 3020 := by
    have made := Yields.late (ds := ds) (addresses := scope) (table := eqTable) fun knows =>
      former_node (b := eqShape v u) (i := 0) (caps := {}) (indices := 1) (qs := [u]) shared knows
      (one ConLeche.eqA.toConstantVal rfl) rfl rfl
    exact made.mono fun _ h knows => h knows former
  have atRefl (scope : Addresses) :
      Yields log ds (memberInfo (eqShape v u) scope ⟨1, 0, 0, ConLeche.eqReflA.atLps [u]⟩)
        fun i => Knows arena ds scope eqTable → At arena ds i 3031 := by
    have made := Yields.late (ds := ds) (addresses := scope) (table := eqTable) fun knows =>
      constructor_node (b := eqShape v u) (i := 0) (j := 0) (np := 2) (nf := 0)
      (parent := eqName) (qs := [u]) shared knows (one ConLeche.eqReflA.toConstantVal rfl)
    exact made.mono fun _ h knows => h knows intro_
  have atRec (scope : Addresses) :
      Yields log ds (memberInfo (eqShape v u) scope ⟨2, 0, 0, ConLeche.eqRecA.atLps [v, u]⟩)
        fun i => Knows arena ds scope eqTable → At arena ds i 3068 := by
    have made := Yields.late (ds := ds) (addresses := scope) (table := eqTable) fun knows =>
      recursor_node (b := eqShape v u) (i := 0) (major := 5) (pre := 4) (k := true)
      shared knows two (rulesOf ConLeche.eqRecA)
    exact made.mono fun _ h knows => h knows recursor
  have exposed : List.Forall₂ (fun (m : Member) n => ∃ info,
      args generated 59 m.fields n = some [info] ∧ ∀ scope : Addresses,
        Yields log ds (memberInfo (eqShape v u) scope m) fun i =>
          Knows arena ds scope eqTable → At arena ds i info)
      (BlockShape.members (eqShape v u)) [3021, 3032, 3069] :=
    .cons ⟨3020, entry entries (fields := [0, 0, 0]) (by decide), atEq⟩
      (.cons ⟨3031, entry entries (fields := [1, 0, 0]) (by decide), atRefl⟩
      (.cons ⟨3068, entry entries (fields := [2, 0, 0]) (by decide), atRec⟩ .nil))
  have nodes := ((block_node shared (b := eqShape v u)
    (first := ⟨0, 0, 0, ConLeche.eqA.atLps [u]⟩) rfl
    (specified _) located exposed (structureRoot := 3016) (interfaceRoot := 3070) (block := 3071)
    (entry entries (fields := [1, 2, 1]) (by decide)) (entry entries (fields := [3]) (by decide))
    (entry entries (by decide))).holds step at_.logged).2
  obtain ⟨⟨na, a⟩, _, ⟨rfl, ha⟩, _, rfl⟩ := List.forall₂_cons_left_iff.mp nodes
  exact ⟨a, at_.lookup List.mem_cons_self,
    ha (entry entries (fields := addressFields ++ [0, 0, 0]) (by decide))⟩

end VLean.EndToEnd.Selection.Basis
