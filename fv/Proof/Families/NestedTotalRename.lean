import Proof.TermAdmission.HistoryNames
import Spec.Rules.Families.NestedSources

/-!
# A total injective renaming from the positional names to the history names

The positional view names constant `i` by `.num .anonymous i`. The history assigns constant `i` the
name `n i`. `totalRename n B` sends the positional name of `i` to `n i`, the anonymous name to itself,
and every other name `k` to the fresh `.str (scopeNestedName (B+1) k) "certificate"`, a name whose root
number is `B+1`. If `n` is injective, never anonymous, and each `n i` is a top-level numeral or has
root number at most `B`, the renaming is globally injective: a numeric image `n i` cannot equal a fresh
image (the latter is a `.str` of root `B+1`, the former a numeral or of root at most `B`), the fresh
images are injective by `scopeNestedName_injective`, and the anonymous name is apart from both.

The history instance is `n = (historyNames xs aux).constant`, `B = nestedNameRoot xs aux`, with the
existing public facts `historyNames_rootBound`, `historyNames_ne_anonymous` and
`historyNamesInjective`. No name is fixed by the renaming except the anonymous one.
-/

set_option autoImplicit false
namespace VLean.TermAdmission.TotalRename
open VLean.TermAdmission Core Core.Admission

/-- The total renaming: numeral positional names to the history's, anonymous to itself, every other
name to a fresh scoped `certificate` name. -/
def totalRename (n : Nat → ConLeche.Name) (B : Nat) : ConLeche.Name → ConLeche.Name
  | .anonymous => .anonymous
  | .num .anonymous i => n i
  | k => .str (scopeNestedName (B + 1) k) "certificate"

theorem totalRename_anonymous (n : Nat → ConLeche.Name) (B : Nat) :
    totalRename n B .anonymous = .anonymous := rfl

theorem totalRename_num (n : Nat → ConLeche.Name) (B : Nat) (i : Nat) :
    totalRename n B (.num .anonymous i) = n i := rfl

/-- A name that is neither anonymous nor a positional numeral is sent to a scoped fresh name. -/
theorem totalRename_other (n : Nat → ConLeche.Name) (B : Nat) {k : ConLeche.Name}
    (anon : k ≠ .anonymous) (num : ∀ i, k ≠ .num .anonymous i) :
    totalRename n B k = .str (scopeNestedName (B + 1) k) "certificate" := by
  cases k with
  | anonymous => exact absurd rfl anon
  | str p s => rfl
  | num p i =>
    cases p with
    | anonymous => exact absurd rfl (num i)
    | str q s => rfl
    | num q j => rfl

theorem rootNumber_certificate (B : Nat) (k : ConLeche.Name) :
    rootNumber (.str (scopeNestedName (B + 1) k) "certificate") = B + 1 := by
  simp only [rootNumber, rootNumber_scoped]

/-- **The renaming is globally injective.** -/
theorem totalRename_injective (n : Nat → ConLeche.Name) (B : Nat)
    (ninj : ∀ i j, n i = n j → i = j) (nanon : ∀ i, n i ≠ .anonymous)
    (nbound : ∀ i, (∃ j, n i = .num .anonymous j) ∨ rootNumber (n i) ≤ B)
    {a b : ConLeche.Name} (same : totalRename n B a = totalRename n B b) : a = b := by
  -- classify each name
  have class_a : a = .anonymous ∨ (∃ i, a = .num .anonymous i) ∨
      (a ≠ .anonymous ∧ ∀ i, a ≠ .num .anonymous i) := by
    by_cases h1 : a = .anonymous
    · exact .inl h1
    · by_cases h2 : ∃ i, a = .num .anonymous i
      · exact .inr (.inl h2)
      · exact .inr (.inr ⟨h1, fun i h => h2 ⟨i, h⟩⟩)
  have class_b : b = .anonymous ∨ (∃ i, b = .num .anonymous i) ∨
      (b ≠ .anonymous ∧ ∀ i, b ≠ .num .anonymous i) := by
    by_cases h1 : b = .anonymous
    · exact .inl h1
    · by_cases h2 : ∃ i, b = .num .anonymous i
      · exact .inr (.inl h2)
      · exact .inr (.inr ⟨h1, fun i h => h2 ⟨i, h⟩⟩)
  rcases class_a with rfl | ⟨i, rfl⟩ | ⟨ha, hna⟩ <;> rcases class_b with rfl | ⟨j, rfl⟩ | ⟨hb, hnb⟩
  · rfl
  · exact absurd same.symm (by simpa [totalRename_anonymous, totalRename_num] using nanon j)
  · rw [totalRename_anonymous, totalRename_other n B hb hnb] at same; cases same
  · exact absurd same (by simpa [totalRename_anonymous, totalRename_num] using nanon i)
  · rw [totalRename_num, totalRename_num] at same
    rw [ninj i j same]
  · rw [totalRename_num, totalRename_other n B hb hnb] at same
    have root := congrArg rootNumber same
    rw [rootNumber_certificate] at root
    rcases nbound i with ⟨k, hk⟩ | hle
    · rw [hk] at same; cases same
    · omega
  · rw [totalRename_other n B ha hna, totalRename_anonymous] at same; cases same
  · rw [totalRename_other n B ha hna, totalRename_num] at same
    have root := congrArg rootNumber same
    rw [rootNumber_certificate] at root
    rcases nbound j with ⟨k, hk⟩ | hle
    · rw [hk] at same; cases same
    · omega
  · rw [totalRename_other n B ha hna, totalRename_other n B hb hnb] at same
    exact scopeNestedName_injective (B + 1) (ConLeche.Name.str.inj same).1

/-- **The generic result**: for such an `n` and `B`, `totalRename n B` is injective, fixes the anonymous
name, and sends each positional name to the history's. -/
theorem totalRename_exists (n : Nat → ConLeche.Name) (B : Nat)
    (ninj : ∀ i j, n i = n j → i = j) (nanon : ∀ i, n i ≠ .anonymous)
    (nbound : ∀ i, (∃ j, n i = .num .anonymous j) ∨ rootNumber (n i) ≤ B) :
    ∃ r : ConLeche.Name → ConLeche.Name, Function.Injective r ∧ r .anonymous = .anonymous ∧
      ∀ i, r (.num .anonymous i) = n i :=
  ⟨totalRename n B, fun _ _ h => totalRename_injective n B ninj nanon nbound h, rfl, fun _ => rfl⟩


/-- **The global renaming of a history**: for every admitted history `xs` and auxiliary names that are
not anonymous, a renaming that is injective, fixes the anonymous name, and sends the positional name
of every constant index `i` to the history's name for it. -/
theorem historyTotalRename {xs : List Declaration} {Γ} (hist : Admits xs Γ)
    (aux : List ConLeche.Name) (base : ∀ name ∈ aux, name ≠ .anonymous) :
    ∃ r : ConLeche.Name → ConLeche.Name, Function.Injective r ∧ r .anonymous = .anonymous ∧
      ∀ i, r (VLean.Core.Families.Nested.PublicCheck.indexNames.constant i) =
        (historyNames xs aux).constant i :=
  totalRename_exists (historyNames xs aux).constant (nestedNameRoot xs aux)
    (fun _ _ same => historyNamesInjective hist aux same)
    (fun i => historyNames_ne_anonymous xs aux base i)
    (historyNames_rootBound xs aux)

end VLean.TermAdmission.TotalRename
