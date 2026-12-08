import Spec.TermAdmission.ReservedAutoParam
import Proof.Families.NestedSourceEnv
import Proof.TermAdmission.HistoryNames

/-!
# The `autoParam` helper's witness, and its target names

`autoParamMatches prior d = true` unpacks to the declared identity of the wrapper and a witnessing
member of a prior nested block (`autoParamMatches_extract`). At a history that contains that nested
block, the two actual slots, the former and its `missing` constructor, get their complete source
names below the same fresh root (`historyNamesNested`), so the target name of the constructor is the
target name of the former followed by `missing` (`witness_scoped`). The whole history need not be
extended; only the nested block's own constants are read.
-/

set_option autoImplicit false
namespace VLean.TermAdmission
open VLean.Core VLean.Core.Admission VLean.Core.Admission.Reserved VLean.Core.Families
  VLean.Core.Families.Nested

theorem syntaxWitness_extract {s : Nat} {p : PublicBlock} (h : syntaxWitness s p = true) :
    p.original.numUniverses = 0 ∧ p.original.numParams = 0 ∧ ∃ m ∈ p.original.members,
      m.former.index = s ∧ m.former.name = leanSyntaxName ∧ ∃ c ∈ m.ctors,
        c.name = m.former.name.str "missing" ∧ c.numFields = 0 ∧ c.type = .const s [] := by
  unfold syntaxWitness at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at h
  obtain ⟨⟨hu, hp⟩, m, hm, ⟨hi, hn⟩, c, hc, ⟨hcn, hf⟩, hty⟩ := h
  refine ⟨hu, hp, m, hm, hi, hn, c, hc, hcn, hf, ?_⟩
  revert hty
  cases hT : c.type with
  | const t us =>
    cases us with
    | nil => intro hty; simp only [beq_iff_eq] at hty; subst hty; rfl
    | cons _ _ => intro hty; simp at hty
  | _ => intro hty; simp at hty

/-- **The identity, extracted**: the declared name, universe count, type and value of the wrapper and
a witnessing member of a prior nested block. -/
theorem autoParamMatches_extract {prior : List PublicBlock} {d : Point}
    (h : autoParamMatches prior d = true) :
    d.name = autoParamName ∧ d.universes = 1 ∧ ∃ s : Nat,
      d.type = .pi (.sort (.param 0)) (.pi (.const s []) (.sort (.param 0))) ∧
      d.value = .definition (.lam (.sort (.param 0)) (.lam (.const s []) (.bvar 1))) ∧
      ∃ p ∈ prior, p.original.numUniverses = 0 ∧ p.original.numParams = 0 ∧
        ∃ m ∈ p.original.members, m.former.index = s ∧ m.former.name = leanSyntaxName ∧
          ∃ c ∈ m.ctors, c.name = m.former.name.str "missing" ∧ c.numFields = 0 ∧
            c.type = .const s [] := by
  unfold autoParamMatches at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hname, huni⟩, hrest⟩ := h
  refine ⟨hname, huni, ?_⟩
  revert hrest
  rcases d with ⟨i, nm, u, ty, val⟩
  simp only at *
  rcases ty with _ | _ | _ | _ | _ | _ | ⟨dom, body⟩ | _ <;> try (intro h; simp at h; done)
  rcases dom with _ | _ | ⟨lv⟩ | _ | _ | _ | _ | _ <;> try (intro h; simp at h; done)
  rcases lv with _ | ⟨k⟩ | _ <;> try (intro h; simp at h; done)
  cases k <;> try (intro h; simp at h; done)
  rcases body with _ | _ | _ | _ | _ | _ | ⟨dom2, res⟩ | _ <;> try (intro h; simp at h; done)
  rcases dom2 with _ | _ | _ | ⟨s, us⟩ | _ | _ | _ | _ <;> try (intro h; simp at h; done)
  cases us <;> try (intro h; simp at h; done)
  rcases res with _ | _ | ⟨lv2⟩ | _ | _ | _ | _ | _ <;> try (intro h; simp at h; done)
  rcases lv2 with _ | ⟨k2⟩ | _ <;> try (intro h; simp at h; done)
  cases k2 <;> try (intro h; simp at h; done)
  rcases val with _ | ⟨b⟩ | _ | _ <;> try (intro h; simp at h; done)
  rcases b with _ | _ | _ | _ | _ | ⟨ld, lb⟩ | _ | _ <;> try (intro h; simp at h; done)
  rcases ld with _ | _ | ⟨lv3⟩ | _ | _ | _ | _ | _ <;> try (intro h; simp at h; done)
  rcases lv3 with _ | ⟨k3⟩ | _ <;> try (intro h; simp at h; done)
  cases k3 <;> try (intro h; simp at h; done)
  rcases lb with _ | _ | _ | _ | _ | ⟨ld2, lb2⟩ | _ | _ <;> try (intro h; simp at h; done)
  rcases ld2 with _ | _ | _ | ⟨t, us2⟩ | _ | _ | _ | _ <;> try (intro h; simp at h; done)
  cases us2 <;> try (intro h; simp at h; done)
  rcases lb2 with ⟨j⟩ | _ <;> try (intro h; simp at h; done)
  rcases j with _ | ⟨j1⟩ <;> try (intro h; simp at h; done)
  rcases j1 with _ | _ <;> try (intro h; simp at h; done)
  intro h
  simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at h
  obtain ⟨hst, p, hp, hw⟩ := h
  subst hst
  exact ⟨s, rfl, rfl, p, hp, syntaxWitness_extract hw⟩

open VLean.FamilySoundness.NestedSourceEnv in
/-- **The two actual slots of a nested block's member** (its former and one constructor) have their
complete source names below the one fresh root of the history allocation. -/
theorem scoped_slots {xs : List Declaration} {Γ : Context} {p : PublicBlock} (h : Admits xs Γ)
    (seen : Declaration.nested p ∈ xs) {m : Member} (hm : m ∈ p.original.members) {c : Constructor}
    (hc : c ∈ m.ctors) (aux : List ConLeche.Name) :
    (historyNames xs aux).constant m.former.index =
        scopeNestedName (nestedNameRoot xs aux) m.former.name ∧
      (historyNames xs aux).constant c.index = scopeNestedName (nestedNameRoot xs aux) c.name := by
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hm
  obtain ⟨j, hj⟩ := List.getElem?_of_mem hc
  have fe := former_entry hi
  have ce := ctor_entry hi hj
  constructor
  · exact historyNamesNested h seen (List.mem_map.mpr ⟨m.former,
      List.mem_append_left _ (List.mem_map_of_mem fe), rfl⟩) aux
  · exact historyNamesNested h seen (List.mem_map.mpr ⟨c.toConstant,
      List.mem_append_left _ (List.mem_map_of_mem ce), rfl⟩) aux

/-- **The witnessed `Lean.Syntax` and its `missing` constructor at the history naming.** From a
matching `autoParam` point whose prior blocks are nested declarations of the history, the slot `s`
of the wrapper's second binder has the scoped name of `Lean.Syntax`, and some slot `k` is named by
that name followed by `missing`; the point's type and value mention exactly `s`. -/
theorem witness_scoped {xs : List Declaration} {Γ : Context} {prior : List PublicBlock} {d : Point}
    (h : Admits xs Γ) (hprior : ∀ p ∈ prior, Declaration.nested p ∈ xs)
    (matched : autoParamMatches prior d = true) (aux : List ConLeche.Name) :
    ∃ s k : Nat,
      d.type = .pi (.sort (.param 0)) (.pi (.const s []) (.sort (.param 0))) ∧
      d.value = .definition (.lam (.sort (.param 0)) (.lam (.const s []) (.bvar 1))) ∧
      (historyNames xs aux).constant s = scopeNestedName (nestedNameRoot xs aux) leanSyntaxName ∧
      (historyNames xs aux).constant k = ((historyNames xs aux).constant s).str "missing" := by
  obtain ⟨-, -, s, hty, hval, p, hp, -, -, m, hm, hi, hn, c, hc, hcn, -, -⟩ :=
    autoParamMatches_extract matched
  obtain ⟨hf, hk⟩ := scoped_slots h (hprior p hp) hm hc aux
  refine ⟨s, c.index, hty, hval, ?_, ?_⟩
  · rw [← hi, hf, hn]
  · rw [hk, ← hi, hf, hcn]; rfl

end VLean.TermAdmission
