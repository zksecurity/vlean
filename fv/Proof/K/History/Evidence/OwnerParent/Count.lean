import Proof.K.History.Evidence.Owner

/-! A constructor below the constructor count of its inductive type.

`Counted ids log c` says that some address of an inductive type forms a pair
with the address at `c`, at an ordinal below the constructor count in the
interface of this type. The statement is about the oracle log and names no
batch and no history. A block whose rows are in a batch gives it for each of
its constructors, before the block is admitted.

A constructor has one parent address, one ordinal and one count. So when an
owner request names the pair of a counted constructor and the parent is typed in
the history, the ordinal is inside the constructor list of the admitted
parent. The admitted constructor at this position has the same address. -/
set_option autoImplicit false
namespace VLean.K.History
open Swirl J0 Expressions Core Core.Admission TermAdmission
open Core.Families (Context Block)
open Family.Parent (PairAt)
open FamilySoundness.NestedSourceEnv (entry_cases former_entry ctor_entry)
open Nested.Formation.Sources (ctor_published)

variable {key : OracleCircuit} {params : Array F} {log : Log} {ids : Assignment}
  {ds : List Declaration} {Γ : Context}

def Counted (ids : Assignment) (log : Log) (c : Nat) : Prop :=
  ∃ f j np ni nc flag, PairAt log (ids.address f) (ids.address c) j ∧
    IndAt ids log f np ni nc flag ∧ j < nc

/-- An address of an inductive type has one constructor count. -/
theorem IndAt.count_unique (good : ¬Bad log) {f f' p n c flag p' n' c' flag' : Nat}
    (left : IndAt ids log f p n c flag) (right : IndAt ids log f' p' n' c' flag')
    (same : ids.address f = ids.address f') : c = c' := by
  obtain ⟨_, _, nc, _, own, _, _, rfl, _⟩ := left
  obtain ⟨_, _, nc', _, own', _, _, rfl, _⟩ := right
  rw [same] at own
  obtain ⟨_, eq⟩ := own.eq good own'
  change [_, _, _, _, nc, _, _, _] = [_, _, _, _, nc', _, _, _] at eq
  simp only [List.cons.injEq] at eq
  exact congrArg Fin.val eq.2.2.2.2.1

theorem IndAt.count_lt {f p n c flag : Nat} (h : IndAt ids log f p n c flag) : c < 2013265921 := by
  obtain ⟨_, _, nc, _, _, _, _, rfl, _⟩ := h
  exact nc.isLt

/-- The parent address, the ordinal and the member index fix the address of a constructor. -/
theorem ctor_of_pairs (good : ¬Bad log) (functional : Functional log) {former kid kid' : Digest} {j : Nat}
    (left : PairAt log former kid j) (right : PairAt log former kid' j) : kid = kid' := by
  obtain ⟨_, _, type, own⟩ := left
  obtain ⟨_, _, type', own'⟩ := right
  have eq := (blocks_of_absorb good type).symm.trans (blocks_of_absorb good type')
  simp only [List.cons.injEq, and_true, true_and] at eq
  obtain ⟨rfl, rfl⟩ := eq
  exact Slot.CtorPositions.absorb_functional functional own own'

/-- An address with the role of a constructor has no other role. -/
theorem role_of_pair (good : ¬Bad log) {c j : Nat} {former : Digest} {role : F}
    (pair : PairAt log former (ids.address c) j)
    (bound : Point.PackageMember log (Judgment.references log ids.slot) c 54 role) : role = 1 := by
  obtain ⟨a, index, _, _, opened⟩ := bound
  obtain ⟨_, _, _, own⟩ := pair
  change c = ids.slot a at index
  rw [index, ids.address_slot] at own
  have eq := (blocks_of_absorb good opened).symm.trans (blocks_of_absorb good own)
  simp only [List.cons.injEq] at eq
  exact eq.1.2.2.2.2.2.1

/-- An entry of a block at a constructor address is a counted constructor. -/
theorem counted_of_entry (good : ¬Bad log) {B : Block} (evidence : BlockEvidence ids log B)
    (fields : MemberFields ids log B)
    (bound : Point.BoundFamily log (Judgment.references log ids.slot) B)
    {e : Core.Families.Entry} (mem : e ∈ B.entries) {former : Digest} {j : Nat}
    (pair : PairAt log former (ids.address e.constant.index) j) : Counted ids log e.constant.index := by
  have role := role_of_pair good pair (bound e mem)
  rcases entry_cases mem with ⟨_, _, _, rfl⟩ | ⟨_, n, m, k, at_, pos, rfl⟩ | ⟨_, _, _, rfl⟩
  · exact absurd (show (0 : F) = 1 from role) (by decide)
  · have inside := List.mem_of_getElem? at_
    exact ⟨_, n, _, _, _, _, evidence.pairs m inside pos, fields.former m inside,
      (List.getElem?_eq_some_iff.mp pos).1⟩
  · exact absurd (show (2 : F) = 1 from role) (by decide)

/-- The owner of a counted constructor in a history that has the parent. -/
theorem ctorOf_of_counted (good : ¬Bad log) (functional : Functional log)
    (ok : Admitted ids log ds Γ) (ev : Evidence ids log ds) (fields : Fields ids log ds)
    {c p j : Nat} (counted : Counted ids log c) (pair : PairAt log (ids.address p) (ids.address c) j)
    (small : j < 2013265921) (child : ∃ a, c = ids.slot a) (parent : FormerAt ds p) :
    Γ.2.ctorOf c p j := by
  obtain ⟨B, orig, m, hit, rfl⟩ := parent
  obtain ⟨f, n, _, _, nc, _, own, count, below⟩ := counted
  have same := own.former_unique good functional pair
  have size := count.count_unique good ((fields.memberFields orig).former m hit) same
  obtain rfl : n = j := by
    have wide := below.trans count.count_lt
    have eq := ordinal_of_pair (index := ofNat j) good own
      (by rwa [show (ofNat j).val = j from Nat.mod_eq_of_lt small]) wide
    rwa [show (ofNat j).val = j from Nat.mod_eq_of_lt small] at eq
  obtain ⟨k, pos⟩ : ∃ k, m.ctors[n]? = some k := ⟨_, List.getElem?_eq_getElem (size ▸ below)⟩
  have known := ctor_of_pairs good functional ((ev.origin orig).pairs m hit pos) pair
  obtain ⟨l, loc⟩ := List.getElem?_of_mem hit
  obtain ⟨a, address, _⟩ := ok.bound_origin orig _ (ctor_entry loc pos)
  obtain ⟨a', rfl⟩ := child
  change k.index = ids.slot a at address
  have eq : k.index = ids.slot a' := by
    rw [address, ids.address_slot, ids.address_slot] at known
    rw [address, known]
  rw [← eq]
  exact (ctor_published ok.reaches orig hit pos).1

end VLean.K.History
