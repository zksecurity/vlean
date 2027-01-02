import Proof.EndToEnd.Readback.Permissions.Names.Families
import Proof.EndToEnd.Readback.Reserved.Catalog.Read.Check
import Proof.EndToEnd.Readback.Pins

/-! The equality and quotient addresses of the permission schedules are the
reserved setup pins. The generated setup hashes the same preimages, and a
functional log gives equal preimages the same digest. -/
set_option autoImplicit false
namespace VLean.EndToEnd.Permissions
open Swirl Encoder
open J0.Encoding (unpack)
open ConLeche (Name)
open K.Slot.CtorPositions (absorb_functional)
open K.Slot.Reserved (addressPin addressNode pinDigests_of_replay)
open ReservedNames.Catalog.Read (Next inputs word generated)
open private permissionProgram from Proof.EndToEnd.Encoder.Permissions
open private flat from Proof.EndToEnd.Readback.Pins.Trace

/-- Compare a schedule entry with a setup node, following both hash trees. -/
private def agree (next : Next) (entries : List Preimage) : Nat → Preimage → Nat → Bool
  | 0, _, _ => false
  | fuel + 1, e, n =>
    match inputs next n with
    | some (header :: nodes) =>
      decide (word header = some (unpack e.header)) && decide (e.payload.length = nodes.length) &&
      (e.payload.zip nodes).all fun x => match x.1 with
        | .immediate b => decide (word x.2 = some (unpack b))
        | .ref j => (entries[j]?).any fun e' => agree next entries fuel e' x.2
    | _ => false

variable {arena : Nat → Vector F 8} {params : Array F} {log : J0.Log} {p : Permission}
  {d : Digest} {ds : Array Digest} {a : J0.Digest}

private theorem agree_eq (replay : K.ExportCore.SetupReplay arena params log)
    (functional : J0.Functional log) (run : Run log p d ds) {fuel n : Nat} {e : Preimage}
    {bs : List Digest} {out : Digest} (ok : agree generated (steps p) fuel e n = true)
    (payload : e.payload.mapM (Payload.resolve ds) = some bs)
    (opened : J0.Absorb log J0.zero (unpack e.header :: bs.map unpack) (unpack out)) :
    unpack out = (arena n).toList := by
  induction fuel generalizing e n bs out with
  | zero => cases ok
  | succ fuel ih =>
    rw [agree] at ok
    split at ok
    · rename_i header nodes found
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
      obtain ⟨⟨head, size⟩, children⟩ := ok
      have node := ReservedNames.Catalog.Read.inputs_absorbed replay found
      rw [List.map_cons, ReservedNames.Catalog.Read.word_eq replay head] at node
      suffices same : bs.map unpack = nodes.map fun i => (arena i).toList by
        rw [same] at opened
        exact absorb_functional functional opened node
      clear found node opened head
      generalize e.payload = xs at payload size children
      induction xs generalizing nodes bs with
      | nil =>
        cases nodes with
        | nil => cases Option.some.inj payload; rfl
        | cons => cases size
      | cons x xs tail =>
        cases nodes with
        | nil => cases size
        | cons m nodes =>
          rw [List.mapM_cons] at payload
          obtain ⟨b, one, rest⟩ := Option.bind_eq_some_iff.mp payload
          obtain ⟨more, others, last⟩ := Option.bind_eq_some_iff.mp rest
          cases Option.some.inj last
          rw [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at children
          rw [List.map_cons, List.map_cons,
            tail _ others (Nat.succ.inj size) children.2]
          congr 1
          have first := children.1
          cases x with
          | immediate =>
            cases Option.some.inj one
            exact (ReservedNames.Catalog.Read.word_eq replay (of_decide_eq_true first)).symm
          | ref j =>
            obtain ⟨e', hit, same⟩ := Option.any_eq_true _ _ |>.mp first
            obtain ⟨_, _, resolved, output, absorb⟩ := run.step hit
            cases Option.some.inj (one.symm.trans output)
            exact ih same resolved absorb
    · cases ok

/-- Setup nodes of the prerequisites which have a reserved address. -/
def nodes : List (Name × Nat) := [
  (ConLeche.eqName, 3072), (ConLeche.eqReflName, 5253),
  (ConLeche.quotName, 8722), (ConLeche.quotMkName, 8725)]

private def nodesOk (next : Next) (p : Permission) : Bool :=
  nodes.all fun e => ((table p).lookup e.1).all fun x =>
    ((steps p)[x.digest]?).any fun step => agree next (steps p) 64 step e.2

set_option maxRecDepth 10000 in
private theorem nodes_checked (p : Permission) : nodesOk generated p = true := by
  unfold generated
  rw [K.SetupData.steps, Array.toList_flatten, flat]
  cases p <;> decide +kernel

/-- A scheduled equality or quotient address is its setup node. -/
theorem Dependency.node (replay : K.ExportCore.SetupReplay arena params log)
    (functional : J0.Functional log) {n : Name} {i : Nat} (mem : (n, i) ∈ nodes)
    (dep : Dependency log p n a) : a = (arena i).toList := by
  obtain ⟨_, _, x, run, found, rfl⟩ := dep
  have ok := List.all_eq_true.mp (nodes_checked p) _ mem
  dsimp only at ok
  rw [found, Option.all_some] at ok
  obtain ⟨_, hit, same⟩ := Option.any_eq_true _ _ |>.mp ok
  obtain ⟨_, _, payload, output, opened⟩ := run.step hit
  rw [digestAt, output, Option.getD_some]
  exact agree_eq replay functional run same payload opened

private def soundOk (next : Next) : Bool :=
  ((permissionProgram .quotSound).run {}).any fun r => agree next (steps .quotSound) 64 r.1 8764

set_option maxRecDepth 10000 in
private theorem sound_checked : soundOk generated = true := by
  unfold generated
  rw [K.SetupData.steps, Array.toList_flatten, flat]
  decide +kernel

theorem sound_node (replay : K.ExportCore.SetupReplay arena params log)
    (functional : J0.Functional log) (opened : PermissionOpening log .quotSound d) :
    unpack d = (arena 8764).toList := by
  obtain ⟨ds, run⟩ := opening_iff.mp opened
  obtain ⟨_, _, _, built, _, _, _, payload, absorb⟩ := id run
  have ok := sound_checked
  rw [soundOk, built, Option.any_some] at ok
  exact agree_eq replay functional run ok payload absorb

/-- The reserved pin index of each prerequisite which has one. -/
def pins : List (Name × Nat) := [
  (ConLeche.eqName, 11), (ConLeche.quotName, 27), (ConLeche.quotMkName, 28)]

private theorem pins_nodes : ∀ e ∈ pins, e.2 < K.Slot.Reserved.pinCount ∧
    (e.1, addressNode e.2) ∈ nodes ∧ Pins.labels[e.2]? = some e.1 := by decide +kernel

/-- Eq, Quot and Quot.mk have their reserved address in every schedule. -/
theorem Dependency.pinned (replay : K.ExportCore.SetupReplay arena params log)
    (functional : J0.Functional log) {n : Name} {i : Nat} (mem : (n, i) ∈ pins)
    (dep : Dependency log p n a) : a = addressPin params i := by
  obtain ⟨lt, listed, _⟩ := pins_nodes _ mem
  exact (dep.node replay functional listed).trans (pinDigests_of_replay replay lt).2.symm

/-- The permission for Quot.sound is its reserved address. -/
theorem sound_pinned (replay : K.ExportCore.SetupReplay arena params log)
    (functional : J0.Functional log) (opened : PermissionOpening log .quotSound d) :
    unpack d = addressPin params 31 := by
  have at_ : addressNode 31 = 8764 := by decide +kernel
  rw [(pinDigests_of_replay replay (by decide)).2, at_]
  exact sound_node replay functional opened

/-- The table of an opened permission supplies each listed prerequisite. -/
theorem dependency_of_opening {n : Name} (opened : PermissionOpening log p d)
    (listed : ((table p).lookup n).isSome = true) : ∃ a, Dependency log p n a := by
  obtain ⟨ds, run⟩ := opening_iff.mp opened
  obtain ⟨x, found⟩ := Option.isSome_iff_exists.mp listed
  exact ⟨_, d, ds, x, run, found, rfl⟩

/-- The equality family used by propositional extensionality and by
Quot.sound consists of the reserved equality addresses. -/
theorem equality_family (replay : K.ExportCore.SetupReplay arena params log)
    (functional : J0.Functional log) (opened : PermissionOpening log p d)
    (uses : p = .propext ∨ p = .quotSound) :
    ∃ recursor, Dependency log p ConLeche.eqName (addressPin params 11) ∧
      Dependency log p ConLeche.eqReflName (arena 5253).toList ∧
      Dependency log p (ConLeche.eqName.str "rec") recursor ∧
      Family log (addressPin params 11) (arena 5253).toList recursor := by
  have mem : (p, ConLeche.eqName, ConLeche.eqReflName) ∈ families := by
    rcases uses with rfl | rfl <;> simp [families]
  obtain ⟨_, _, r, type, ctor, recursor, family⟩ := family_of_opening opened mem
  obtain rfl := type.pinned replay functional (i := 11) (by simp [pins])
  obtain rfl := ctor.node replay functional (i := 5253) (by simp [nodes])
  exact ⟨r, type, ctor, recursor, family⟩

/-- Quot.sound also schedules the reserved quotient type and constructor. -/
theorem quotient_dependencies (replay : K.ExportCore.SetupReplay arena params log)
    (functional : J0.Functional log) (opened : PermissionOpening log .quotSound d) :
    Dependency log .quotSound ConLeche.quotName (addressPin params 27) ∧
    Dependency log .quotSound ConLeche.quotMkName (addressPin params 28) := by
  obtain ⟨_, former⟩ := dependency_of_opening (n := ConLeche.quotName) opened (by decide +kernel)
  obtain ⟨_, ctor⟩ := dependency_of_opening (n := ConLeche.quotMkName) opened (by decide +kernel)
  obtain rfl := former.pinned replay functional (i := 27) (by simp [pins])
  obtain rfl := ctor.pinned replay functional (i := 28) (by simp [pins])
  exact ⟨former, ctor⟩

end VLean.EndToEnd.Permissions
