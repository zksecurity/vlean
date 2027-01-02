import Proof.J0.AddressHeader
import Proof.EndToEnd.PermissionsLogged
import Proof.EndToEnd.Readback.Table
import Proof.K.Slot.CtorPositions

/-! The logged schedule of a fixed permission, with its table of
prerequisite addresses. The table and the schedule are those of the actual
permission program. The log determines every digest of the schedule. -/
set_option autoImplicit false
namespace VLean.EndToEnd.Permissions
open Swirl Encoder
open J0.Encoding (unpack)
open ConLeche (Name)
open K.Slot.CtorPositions (absorb_functional)
open private permissionProgram from Proof.EndToEnd.Encoder.Permissions
open private encodeDeclaration from Proof.EndToEnd.Encoder
open private build_bind_iff preimage_run preserves_foldlM preserves_encodeDeclaration
  preserves_nameHash preserves_termHash empty_wellFormed from Proof.EndToEnd.EncodingSchedule
open private resolves from Proof.EndToEnd.Readback.Levels
open private table_fold from Proof.EndToEnd.Readback.Table
open private named_address from Proof.EndToEnd.Readback.Address
open private unpack_inj from Proof.J0.Game

/-- The addresses assigned to the prerequisite declarations, in the order
of the permission program. References are positions in its schedule. -/
def table (p : Permission) : Addresses :=
  ((((permissionDeps p).foldlM encodeDeclaration []).run {}).map Prod.fst).getD []

/-- The body of `PermissionOpening`, with the digest array exposed. -/
def Run (log : J0.Log) (p : Permission) (d : Digest) (digests : Array Digest) : Prop :=
  ∃ (address : Preimage) (schedule : Schedule) (blocks : List Digest),
    (permissionProgram p).run {} = some (address, schedule) ∧
    schedule.WellFormed ∧ digests.size = schedule.size ∧
    (∀ i step, schedule.reversed.reverse[i]? = some step → EntryLogged log digests i step) ∧
    address.payload.mapM (Payload.resolve digests) = some blocks ∧
    J0.Absorb log J0.zero (unpack address.header :: blocks.map unpack) (unpack d)

theorem opening_iff {log : J0.Log} {p : Permission} {d : Digest} :
    PermissionOpening log p d ↔ ∃ digests, Run log p d digests := by
  constructor
  · rintro ⟨a, s, ds, bs, h⟩
    exact ⟨ds, a, s, bs, h⟩
  · rintro ⟨ds, a, s, bs, h⟩
    exact ⟨a, s, ds, bs, h⟩

/-- The address `a` of the prerequisite `n` in an opened permission. -/
def Dependency (log : J0.Log) (p : Permission) (n : Name) (a : J0.Digest) : Prop :=
  ∃ d digests x, Run log p d digests ∧ (table p).lookup n = some x ∧
    a = digestAt digests x.digest

variable {log : J0.Log} {p : Permission} {d d' : Digest} {ds ds' : Array Digest}
  {a a' : J0.Digest} {n : Name}

private theorem payload_eq {parts : List Payload}
    (eq : ∀ j, Payload.ref j ∈ parts → ds[j]? = ds'[j]?) :
    parts.mapM (Payload.resolve ds) = parts.mapM (Payload.resolve ds') := by
  induction parts with
  | nil => rfl
  | cons item rest ih =>
    have one : item.resolve ds = item.resolve ds' := by
      cases item with
      | immediate => rfl
      | ref j => exact eq j List.mem_cons_self
    rw [List.mapM_cons, List.mapM_cons, one, ih fun j h => eq j (List.mem_cons_of_mem _ h)]

private theorem Run.bounded {address : Preimage} {schedule : Schedule}
    (built : (permissionProgram p).run {} = some (address, schedule)) :
    address.Backward schedule.size := by
  unfold permissionProgram at built
  obtain ⟨_, _, _, rest⟩ := build_bind_iff.mp built
  obtain ⟨result, after, step, returned⟩ := build_bind_iff.mp rest
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj returned)
  obtain ⟨_, _, _, step⟩ := build_bind_iff.mp step
  obtain ⟨_, _, _, step⟩ := build_bind_iff.mp step
  obtain ⟨_, _, image, last⟩ := build_bind_iff.mp step
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj last)
  obtain ⟨_, rfl, bounds⟩ := preimage_run image
  exact bounds

/-- A functional log has one digest array and one address for a permission. -/
theorem Run.unique (functional : J0.Functional log) (left : Run log p d ds)
    (right : Run log p d' ds') : d = d' ∧ ds = ds' := by
  obtain ⟨_, s, _, first, wf, size, entries, payload, last⟩ := left
  obtain ⟨_, _, _, second, _, size', entries', payload', last'⟩ := right
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (first.symm.trans second))
  have same (j : Nat) (hj : j < s.size) : ds[j]? = ds'[j]? := by
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      have lt : j < s.reversed.reverse.length := by rwa [List.length_reverse, ← wf.1]
      have hit := List.getElem?_eq_getElem lt
      obtain ⟨_, _, read, one, opened⟩ := entries j _ hit
      obtain ⟨_, _, read', two, opened'⟩ := entries' j _ hit
      have agree := payload_eq (ds := ds) (ds' := ds') fun k h =>
        have before := wf.2 j _ hit k h
        ih k before (before.trans hj)
      obtain rfl := Option.some.inj (read.symm.trans (agree.trans read'))
      rw [one, two, (unpack_inj _ _).mp (absorb_functional functional opened opened')]
  have agree := payload_eq (ds := ds) (ds' := ds') fun k h => same k (Run.bounded first k h)
  obtain rfl := Option.some.inj (payload.symm.trans (agree.trans payload'))
  refine ⟨(unpack_inj _ _).mp (absorb_functional functional last last'),
    Array.ext (size.trans size'.symm) fun j hx hy => ?_⟩
  have eq := same j (size ▸ hx)
  rw [Array.getElem?_eq_getElem hx, Array.getElem?_eq_getElem hy] at eq
  exact Option.some.inj eq

theorem opening_unique (functional : J0.Functional log) (left : PermissionOpening log p d)
    (right : PermissionOpening log p d') : d = d' := by
  obtain ⟨_, left⟩ := opening_iff.mp left
  obtain ⟨_, right⟩ := opening_iff.mp right
  exact (left.unique functional right).1

theorem Dependency.unique (functional : J0.Functional log) (left : Dependency log p n a)
    (right : Dependency log p n a') : a = a' := by
  obtain ⟨_, _, _, run, found, rfl⟩ := left
  obtain ⟨_, _, _, run', found', rfl⟩ := right
  obtain rfl := Option.some.inj (found.symm.trans found')
  rw [(run.unique functional run').2]

/-- The permission program encodes its prerequisites as a claim does. -/
private theorem program_eq (p : Permission) : permissionProgram p =
    (permissionDeps p).foldlM encodeDeclaration [] >>= fun t =>
      axiomPreimage t (permissionRecord p) >>= fun r => pure r.2 := by
  cases p <;> rfl

/-- Invert the program. The type hash starts right after the name, and the
two results are the payload of the axiom address. -/
theorem Run.parts (run : Run log p d ds) :
    ∃ (before named typed : Schedule) (name type : Ref),
      ((permissionDeps p).foldlM encodeDeclaration []).run {} = some (table p, before) ∧
      (nameHash (permissionRecord p).name).run before = some (name, named) ∧
      (termHash ⟨table p, []⟩ (permissionRecord p)).run named = some (type, typed) ∧
      Logged log ds before ∧ Logged log ds named ∧ Logged log ds typed ∧
      J0.Absorb log J0.zero
        [address![48, ofNat (permissionRecord p).levelParams.length, 0, 0],
          digestAt ds name, digestAt ds type] (unpack d) := by
  obtain ⟨_, _, _, built, wf, _, entries, payload, opened⟩ := run
  rw [program_eq] at built
  obtain ⟨tab, before, deps, rest⟩ := build_bind_iff.mp built
  obtain ⟨result, after, step, returned⟩ := build_bind_iff.mp rest
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj returned)
  obtain ⟨name, named, nameRun, step⟩ := build_bind_iff.mp step
  obtain ⟨type, typed, typeRun, step⟩ := build_bind_iff.mp step
  obtain ⟨_, _, image, last⟩ := build_bind_iff.mp step
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj last)
  obtain ⟨rfl, same, _⟩ := preimage_run image
  have tableEq : table p = tab := by rw [table, deps]; rfl
  have all : Logged log ds typed := same ▸ ⟨wf.1, entries⟩
  have w0 := (preserves_foldlM _ preserves_encodeDeclaration [] empty_wellFormed deps).1
  have w1 := preserves_nameHash _ w0 nameRun
  have w2 := preserves_termHash _ _ w1.1 typeRun
  have atName := all.restrict w1.1 w2.2
  rw [resolves (refs := [name, type]) payload] at opened
  rw [tableEq]
  exact ⟨before, named, typed, name, type, deps, nameRun, typeRun,
    atName.restrict w0 w1.2, atName, all, opened⟩

/-- The opened address has the canonical name of its axiom. -/
theorem opening_name (good : ¬J0.Bad log) (opened : PermissionOpening log p d) :
    addressName log (unpack d) = (permissionRecord p).name := by
  obtain ⟨ds, run⟩ := opening_iff.mp opened
  obtain ⟨_, _, _, name, type, _, nameRun, _, _, logged, _, absorb⟩ := run.parts
  obtain ⟨_, read⟩ := read_name good nameRun logged
  rw [addressName, K.Expressions.blocks_of_absorb good absorb]
  exact read.eq

/-- Every prerequisite address has the name under which it was scheduled. -/
theorem Dependency.named (good : ¬J0.Bad log) (dep : Dependency log p n a) :
    addressName log a = n := by
  obtain ⟨_, _, _, run, found, rfl⟩ := dep
  obtain ⟨_, _, _, _, _, deps, _, _, logged, _⟩ := run.parts
  exact (table_fold good empty_wellFormed (by intro _ h; contradiction) deps logged).lookup found

end VLean.EndToEnd.Permissions
