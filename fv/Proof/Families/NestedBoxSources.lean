import Proof.Families.NestedBoxBlock
import Proof.Families.NestedRoseRawSources

/-!
# The source table after the nested `Box` declaration

The preceding history of a block nested through `Box` is `[nested Box, family UserList]`. Its source groups are the
public groups of `Box` and `UserList`, and the table holds their formers and constructors, each carrying the facts
the table's validity reads from the context `Box` publishes at the `UserList` prefix. The `UserList` entries
of `NestedRoseRawSources` stay valid: the new context only adds facts.
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedBox
open VLean.Core VLean.Core.Families VLean.Core.Families.Nested VLean.Core.Admission
open VLean.Core.Families.Nested.PublicCheck
open VLean.FamilySoundness.NestedRose (roseGroups roseEntries roseValid userBefore actualRoles source)

/-- The context `Box` publishes after the `UserList` family. -/
def before2 : Context := block.published userBefore actualRoles

def hist2 : List Declaration := [Declaration.nested block, Declaration.family NestedRose.listBlock]

def boxG : SourceGroup := SourceGroup.ofBlock block.original
def cV : Constant := ⟨5, boxName.str "value", valueType⟩
def cN : Constant := ⟨6, boxName.str "node", nodeType⟩
def boxM : SourceMember := ⟨⟨4, boxName, formerType⟩, 0, [cV, cN]⟩

theorem boxG_eq : boxG = ⟨1, 0, [boxM], true⟩ := rfl
theorem groups2_eq : sourceGroups hist2 = [boxG, source] := rfl

def entries2 : List SourceEntry :=
  [.former boxG boxM, .ctor boxG boxM cV 0 1, .ctor boxG boxM cN 1 1] ++ roseEntries

/-! ## The old facts survive, the new ones are published -/

theorem mono_type {i n : Nat} {t : Expr} {q : Nat} (h : userBefore.1.constType i n t q) :
    before2.1.constType i n t q := Or.inl (Or.inl h)
theorem mono_ind {c p i nc r : Nat} (h : userBefore.2.indData c p i nc r) : before2.2.indData c p i nc r :=
  Or.inl h
theorem mono_ctorOf {k c j : Nat} (h : userBefore.2.ctorOf k c j) : before2.2.ctorOf k c j := Or.inl h
theorem mono_ctorData {k p nf q : Nat} (h : userBefore.2.ctorData k p nf q) : before2.2.ctorData k p nf q :=
  Or.inl h

theorem listValid : ∀ e ∈ roseEntries, e.valid before2 (sourceGroups hist2) := by
  intro e he
  have h := roseValid e he
  simp only [roseEntries, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl
  · obtain ⟨⟨q, hq⟩, hs, hg, hm, hd⟩ := h
    exact ⟨⟨q, mono_type hq⟩, hs, by rw [groups2_eq]; exact List.mem_cons_of_mem _ (by simpa [roseGroups] using hg), hm,
      mono_ind hd⟩
  · obtain ⟨⟨q, hq⟩, hs, hg, hm, hc, ho, ⟨q', hd⟩⟩ := h
    exact ⟨⟨q, mono_type hq⟩, hs, by rw [groups2_eq]; exact List.mem_cons_of_mem _ (by simpa [roseGroups] using hg), hm, hc,
      mono_ctorOf ho, ⟨q', mono_ctorData hd⟩⟩
  · obtain ⟨⟨q, hq⟩, hs, hg, hm, hc, ho, ⟨q', hd⟩⟩ := h
    exact ⟨⟨q, mono_type hq⟩, hs, by rw [groups2_eq]; exact List.mem_cons_of_mem _ (by simpa [roseGroups] using hg), hm, hc,
      mono_ctorOf ho, ⟨q', mono_ctorData hd⟩⟩

theorem boxFormer_entry :
    (⟨⟨4, boxName, formerType⟩, .former 0, 0⟩ : Entry) ∈ block.original.entries := by
  simp [Block.entries, Block.formers, Block.constructors, Block.recursors, block, formerType]

theorem boxValid : ∀ e ∈ [SourceEntry.former boxG boxM, .ctor boxG boxM cV 0 1, .ctor boxG boxM cN 1 1],
    e.valid before2 (sourceGroups hist2) := by
  intro e he
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl
  · refine ⟨⟨0, Or.inl (Or.inr ⟨_, boxFormer_entry, rfl, rfl, rfl⟩)⟩, ⟨by decide, by decide, by decide⟩, ?_, ?_, ?_⟩
    · rw [groups2_eq]; exact List.mem_cons_self
    · exact List.mem_cons_self
    · exact Or.inr ⟨_, .head _, rfl, rfl, rfl, rfl, rfl⟩
  · refine ⟨⟨0, Or.inl (Or.inr ⟨⟨cV, .ctor 0 0, 0⟩, ?_, rfl, rfl, rfl⟩)⟩, ⟨by decide, by decide, by decide⟩, ?_, ?_, ?_, ?_, ?_⟩
    · simp [Block.entries, Block.formers, Block.constructors, Block.recursors, block, cV, valueType, nodeType]
    · rw [groups2_eq]; exact List.mem_cons_self
    · exact List.mem_cons_self
    · rfl
    · exact Or.inr ⟨_, .head _, _, rfl, rfl, rfl⟩
    · exact ⟨0, Or.inr ⟨_, .head _, _, .head _, rfl, rfl, rfl⟩⟩
  · refine ⟨⟨0, Or.inl (Or.inr ⟨⟨cN, .ctor 0 1, 0⟩, ?_, rfl, rfl, rfl⟩)⟩, ⟨by decide, by decide, by decide⟩, ?_, ?_, ?_, ?_, ?_⟩
    · simp [Block.entries, Block.formers, Block.constructors, Block.recursors, block, cN, valueType, nodeType]
    · rw [groups2_eq]; exact List.mem_cons_self
    · exact List.mem_cons_self
    · rfl
    · exact Or.inr ⟨_, .head _, _, rfl, rfl, rfl⟩
    · exact ⟨0, Or.inr ⟨_, .head _, _, .tail _ (.head _), rfl, rfl, rfl⟩⟩

theorem complete2 : ∀ e ∈ entries2, ∀ g m, e = .former g m → ∀ (j : Nat) c,
    m.ctors[j]? = some c → ∃ nf, SourceEntry.ctor g m c j nf ∈ entries2 := by
  intro e he g m eq j c hc
  rcases List.mem_append.mp he with h | h
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
    rcases h with rfl | rfl | rfl
    · simp only [SourceEntry.former.injEq] at eq
      obtain ⟨rfl, rfl⟩ := eq
      rcases j with _ | _ | j
      · simp [boxM] at hc; subst hc; exact ⟨1, by simp [entries2]⟩
      · simp [boxM] at hc; subst hc; exact ⟨1, by simp [entries2]⟩
      · simp [boxM] at hc
    · cases eq
    · cases eq
  · obtain ⟨nf, hn⟩ := NestedRose.roseComplete e h g m eq j c hc
    exact ⟨nf, List.mem_append_right _ hn⟩

/-- **The source table of the history `[nested Box, family UserList]`.** -/
def sources2 : Sources before2 (sourceGroups hist2) where
  entries := entries2
  distinct := by decide
  valid := fun e he => by
    rcases List.mem_append.mp he with h | h
    · exact boxValid e h
    · exact listValid e h
  complete := complete2

end VLean.FamilySoundness.NestedBox
