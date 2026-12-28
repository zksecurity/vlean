import Proof.EndToEnd.Readback.Permissions.Names.Schedule
import Proof.EndToEnd.Readback.Term
import Proof.K.Point.Binding

/-! The opened address of a permission binds an axiom point with the type
of the canonical record. Only the declarations occurring in this type need
their names. Its recursors do not. -/
set_option autoImplicit false
namespace VLean.EndToEnd.Permissions
open Swirl Encoder CoreSoundness
open J0.Encoding (unpack)
open ConLeche (Name)
open K.Judgment (references)
open private encodeDeclaration from Proof.EndToEnd.Encoder
open private build_bind_iff from Proof.EndToEnd.EncodingSchedule

/-- The prerequisites occurring in the type of the axiom. -/
def typeNames : Permission → List Name
  | .propext => [ConLeche.eqName, ConLeche.iffName]
  | .choice => [ConLeche.nonemptyName]
  | .quotSound => [ConLeche.eqName, ConLeche.quotName, ConLeche.quotMkName]

private def typeTable (p : Permission) : Addresses :=
  (table p).filter fun e => (typeNames p).contains e.1

private instance : DecidableEq Payload
  | .immediate a, .immediate b => decidable_of_iff (a = b) (by simp)
  | .ref i, .ref j => decidable_of_iff (i = j) (by simp)
  | .immediate _, .ref _ => .isFalse nofun
  | .ref _, .immediate _ => .isFalse nofun

private instance : DecidableEq Preimage := fun a b =>
  decidable_of_iff (a.header = b.header ∧ a.payload = b.payload)
    (by cases a; cases b; simp)

private instance : DecidableEq Schedule := fun a b =>
  decidable_of_iff (a.size = b.size ∧ a.reversed = b.reversed)
    (by cases a; cases b; simp)

private def sameType (p : Permission) : Bool :=
  (((permissionDeps p).foldlM encodeDeclaration []).run {}).all fun r =>
    ((nameHash (permissionRecord p).name).run r.2).all fun m =>
      decide ((termHash ⟨table p, []⟩ (permissionRecord p)).run m.2 =
        (termHash ⟨typeTable p, []⟩ (permissionRecord p)).run m.2)

private theorem type_checked (p : Permission) : sameType p = true := by
  cases p <;> decide +kernel

private theorem lookup_filter {α : Type} {keep : Name → Bool} {n : Name} {x : α} :
    ∀ {xs : List (Name × α)}, (xs.filter fun e => keep e.1).lookup n = some x →
      keep n = true ∧ xs.lookup n = some x
  | [], h => by cases h
  | (m, y) :: xs, h => by
    rw [List.filter_cons] at h
    by_cases eq : n = m
    · subst eq
      by_cases yes : keep n = true
      · simp only [yes, ite_true, List.lookup_cons_self] at h ⊢
        exact ⟨trivial, h⟩
      · simp only [yes] at h
        exact (yes (lookup_filter h).1).elim
    · have ne : (n == m) = false := beq_eq_false_iff_ne.mpr eq
      rw [List.lookup_cons, ne]
      split at h
      · rw [List.lookup_cons, ne] at h
        exact lookup_filter h
      · exact lookup_filter h

private theorem arity_val (p : Permission) : (permissionRecord p).levelParams.length =
    (ofNat (permissionRecord p).levelParams.length).val := by
  cases p <;> decide +kernel

variable {log : J0.Log} {p : Permission} {d : Digest}

/-- The address of a permission binds the axiom point whose decoded type,
under names that agree with the schedule, is the type of the pinned record.
The slot function is arbitrary. -/
theorem axiom_point (good : ¬J0.Bad log) (opened : PermissionOpening log p d)
    (slot : J0.Digest → Nat) (names : Names)
    (named : ∀ n ∈ typeNames p, ∀ a, Dependency log p n a → names.constant (slot a) = n) :
    ∃ type, K.Point.Binding log (references log slot) (unpack d)
        ⟨slot (unpack d), (permissionRecord p).name, (permissionRecord p).levelParams.length,
          type, .axiomDecl⟩ ∧
      term (declarationNames names (permissionRecord p).levelParams) id type =
        (permissionRecord p).type := by
  obtain ⟨ds, run⟩ := opening_iff.mp opened
  obtain ⟨_, _, _, n, t, deps, nameRun, typeRun, _, _, logged, absorb⟩ := run.parts
  have same := type_checked p
  rw [sameType, deps, Option.all_some, nameRun, Option.all_some] at same
  rw [of_decide_eq_true same] at typeRun
  obtain ⟨_, _, req, body⟩ := build_bind_iff.mp typeRun
  obtain ⟨_, rfl⟩ := built_require req
  have agrees : AddressNames ds (typeTable p) slot names := by
    intro m x found
    obtain ⟨used, found⟩ := lookup_filter found
    exact named m (List.contains_iff_mem.mp used) _ ⟨d, ds, x, run, found, rfl⟩
  obtain ⟨_, x, read, eq⟩ := read_expr good agrees body logged
  refine ⟨x, ⟨rfl, _, _, _, [], absorb, arity_val p, read.eq.symm, rfl⟩, eq⟩

/-- A point bound to a permission's address is an axiom with the arity of
the pinned record, and its type decodes to that record's type. -/
theorem axiom_record (good : ¬J0.Bad log) (opened : PermissionOpening log p d)
    {slot : J0.Digest → Nat} {names : Names} {q : Core.Admission.Point}
    (named : ∀ n ∈ typeNames p, ∀ a, Dependency log p n a → names.constant (slot a) = n)
    (binding : K.Point.Binding log (references log slot) (unpack d) q) :
    q.index = slot (unpack d) ∧ q.value = .axiomDecl ∧
      q.universes = (permissionRecord p).levelParams.length ∧
      term (declarationNames names (permissionRecord p).levelParams) id q.type =
        (permissionRecord p).type := by
  obtain ⟨type, own, eq⟩ := axiom_point good opened slot names named
  obtain ⟨_, arity, same, kind, _⟩ := binding.agree good own
  refine ⟨binding.index, ?_, arity, same ▸ eq⟩
  cases h : q.value <;> rw [h] at kind <;> cases kind

end VLean.EndToEnd.Permissions
