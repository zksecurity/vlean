import Proof.Families.NestedRoseBase
import Proof.Families.NestedRoseData
import Spec.Rules.Families.NestedPublicRelaxedCertificate
import Proof.Families.NestedInertBridge

/-!
# The finite source table of the `UserList` / `Rose` witness

The preceding history of the public `Rose` witness is the admitted family `UserList`
(`UserListElimination.before`). Its source group is the public one (`NestedRose.source`, the family's own
`SourceGroup.ofBlock`), and its source table the three public records: the former at slot `0`, and the
constructors `nil` at slot `1` (no fields) and `cons` at slot `2` (two fields), each carrying the facts the
table's validity reads from the preceding context (its published type, its syntax bounds, the family and
constructor data). The table is real data; no entry is a literal.
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedRose
open VLean.Core VLean.Core.Families VLean.Core.Families.Nested VLean.Core.Admission
open VLean.Core.Families.Nested.PublicCheck

def uNil : Constant :=
  ⟨1,listName.str "nil",.pi (.sort (.succ familyUniverse)) (.app (.const 0 [familyUniverse]) (.bvar 0))⟩
def uCons : Constant :=
  ⟨2,listName.str "cons",.pi (.sort (.succ familyUniverse)) (.pi (.bvar 0)
    (.pi (.app (.const 0 [familyUniverse]) (.bvar 1)) (.app (.const 0 [familyUniverse]) (.bvar 2))))⟩
def uMember : SourceMember :=
  ⟨⟨0,listName,.pi (.sort (.succ familyUniverse)) (.sort (.succ familyUniverse))⟩,0,[uNil,uCons]⟩

theorem source_eq : source = ⟨1,1,[uMember],true⟩ := rfl

abbrev userBefore : Context := VLean.TermAdmission.UserListElimination.before

/-- The `UserList` context has no axiom or opaque slot. -/
theorem userBefore_no_axiom {i : Nat}
    (h : userBefore.1.kind i = .axiomSlot ∨ userBefore.1.kind i = .opaqueSlot) : False := by
  rcases VLean.FamilySoundness.NestedInertBridge.kind_published h with h | h
  · exact absurd h (by intro e; cases e)
  · exact absurd h (by intro e; cases e)

def roseGroups : List SourceGroup := [source]

def roseEntries : List SourceEntry :=
  [.former source uMember, .ctor source uMember uNil 0 0, .ctor source uMember uCons 1 2]

theorem listBlock_group : SourceGroup.ofBlock listBlock = source := rfl


open VLean.TermAdmission.UserListElimination (typedFormer typedNil typedCons)

theorem roseValid : ∀ e ∈ roseEntries, e.valid userBefore roseGroups := by
  intro e he
  simp only [roseEntries, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl
  · refine ⟨⟨0, typedFormer⟩, ⟨by decide, by decide, by decide⟩, ?_, ?_, ?_⟩
    · simp [roseGroups]
    · simp [source_eq]
    · exact Or.inr ⟨_, .head _, rfl, rfl, rfl, rfl, rfl⟩
  · refine ⟨⟨0, typedNil⟩, ⟨by decide, by decide, by decide⟩, ?_, ?_, ?_, ?_, ?_⟩
    · simp [roseGroups]
    · simp [source_eq]
    · rfl
    · exact Or.inr ⟨_, .head _, _, rfl, rfl, rfl⟩
    · exact ⟨0, Or.inr ⟨_, .head _, _, .head _, rfl, rfl, rfl⟩⟩
  · refine ⟨⟨0, typedCons⟩, ⟨by decide, by decide, by decide⟩, ?_, ?_, ?_, ?_, ?_⟩
    · simp [roseGroups]
    · simp [source_eq]
    · rfl
    · exact Or.inr ⟨_, .head _, _, rfl, rfl, rfl⟩
    · exact ⟨0, Or.inr ⟨_, .head _, _, .tail _ (.head _), rfl, rfl, rfl⟩⟩

theorem roseComplete : ∀ e ∈ roseEntries, ∀ g m, e = .former g m → ∀ (j : Nat) c,
    m.ctors[j]? = some c → ∃ nf, SourceEntry.ctor g m c j nf ∈ roseEntries := by
  intro e he g m eq j c hc
  simp only [roseEntries, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl
  · simp only [SourceEntry.former.injEq] at eq
    obtain ⟨rfl, rfl⟩ := eq
    rcases j with _ | _ | j
    · simp [uMember] at hc; subst hc; exact ⟨0, by simp [roseEntries]⟩
    · simp [uMember] at hc; subst hc; exact ⟨2, by simp [roseEntries]⟩
    · simp [uMember] at hc
  · cases eq
  · cases eq

/-- **The source table of the preceding `UserList`.** -/
def roseSources : Sources userBefore roseGroups where
  entries := roseEntries
  distinct := by decide
  valid := roseValid
  complete := roseComplete

end VLean.FamilySoundness.NestedRose
