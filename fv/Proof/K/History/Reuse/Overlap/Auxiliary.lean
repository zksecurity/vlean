import Proof.K.History.Reuse.Overlap.Members

/-! The prefix of a shared recursor bounds the auxiliaries of both blocks.
Auxiliaries at a common position have one address and one number of rules.
A longer list would then give a larger prefix. -/
set_option autoImplicit false
namespace VLean.K.History.Reuse
open Swirl J0 Expressions Core.Families
open Core.Families.Nested (PublicBlock RecursorRecord)

variable {ids : Assignment} {log : Log} {p p' : PublicBlock}

theorem ruleCount_unique {d : Digest} {n n' : Nat} (good : ¬Bad log) (h : RuleCount log d n)
    (h' : RuleCount log d n') : n = n' := by
  obtain ⟨_, exposed, _, _, _, _, opened, rfl⟩ := h
  obtain ⟨_, exposed', _, _, _, _, opened', rfl⟩ := h'
  cases exposed.eq good exposed'
  have eq := (blocks_of_absorb good opened).symm.trans (blocks_of_absorb good opened')
  simp only [List.cons.injEq] at eq
  rw [eq.2.2.2]

theorem prefix_unique {i i' a b n a' b' n' : Nat} {k k' : Bool} (good : ¬Bad log)
    (same : ids.address i = ids.address i') (h : RecAt ids log i a b n k)
    (h' : RecAt ids log i' a' b' n' k') : a = a' ∧ b = b' := by
  obtain ⟨_, exposed, _, _, _, _, _, header, rfl, rfl, _⟩ := h
  obtain ⟨_, exposed', _, _, _, _, _, header', rfl, rfl, _⟩ := h'
  rw [← same] at exposed'
  cases exposed.eq good exposed'
  obtain ⟨rfl, _, rfl, rfl, _⟩ := header.unique good header'
  exact ⟨rfl, rfl⟩

/-- Lists that agree at common positions have one length when their lengths
and sums have one total. -/
theorem length_eq_of_total : ∀ {xs ys : List Nat},
    (∀ {i x y : Nat}, xs[i]? = some x → ys[i]? = some y → x = y) →
    xs.length + xs.sum = ys.length + ys.sum → xs.length = ys.length
  | [], [], _, _ => rfl
  | [], _ :: _, _, total => by simp at total; omega
  | _ :: _, [], _, total => by simp at total
  | x :: xs, y :: ys, agree, total => by
    obtain rfl : x = y := agree (i := 0) rfl rfl
    have tail := length_eq_of_total (xs := xs) (ys := ys)
      (fun {i} _ _ a b => agree (i := i + 1) a b) (by simp at total; omega)
    simp [tail]

private theorem recPrefix_eq (p : PublicBlock) : p.recPrefix =
    p.original.numParams + p.original.members.length +
      (p.original.members.map (·.ctors.length)).sum +
      (p.auxiliary.length + (p.auxiliary.map (·.rules.length)).sum) := by
  simp only [PublicBlock.recPrefix, PublicBlock.recursors, List.length_append, List.length_map,
    List.map_append, List.map_map, List.sum_append, Function.comp_def]
  omega

theorem original_mem {m : Member} (mem : m ∈ p.original.members) :
    ∃ r ∈ p.recursors, r.constant = m.recursor :=
  ⟨_, List.mem_append_left _ (List.mem_map_of_mem mem), rfl⟩

/-- Auxiliaries at one position have one address. -/
theorem Shape.auxiliary_address (good : ¬Bad log) (functional : Functional log)
    (left : Shape ids log p) (right : Shape ids log p') (same : SameMembers p p') {i : Nat}
    {a a' : RecursorRecord} (at_ : p.auxiliary[i]? = some a) (at' : p'.auxiliary[i]? = some a') :
    ids.address a.constant.index = ids.address a'.constant.index := by
  obtain ⟨m, first, n, num, link⟩ := left.links.auxiliary at_
  obtain ⟨m', first', n', num', link'⟩ := right.links.auxiliary at'
  obtain ⟨o, found, eq⟩ := same.get first
  cases first'.symm.trans found
  rw [← eq.former] at link'
  cases Fin.ext (num.trans num'.symm)
  exact link.child_unique good functional link'

theorem Shape.recursor_address (good : ¬Bad log) (functional : Functional log)
    (left : Shape ids log p) (right : Shape ids log p') {m m' : Member}
    (mem : m ∈ p.original.members) (mem' : m' ∈ p'.original.members) (same : SameMember m m') :
    ids.address m.recursor.index = ids.address m'.recursor.index := by
  have link := right.links.original m' mem'
  rw [← same.former] at link
  exact (left.links.original m mem).child_unique good functional link

/-- Blocks with the same members have the same number of auxiliaries. -/
theorem Shape.auxiliary_length (good : ¬Bad log) (functional : Functional log)
    (left : Shape ids log p) (right : Shape ids log p') (same : SameMembers p p') {m : Member}
    (mem : m ∈ p.original.members) : p.auxiliary.length = p'.auxiliary.length := by
  obtain ⟨j, at_⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨m', at', eq⟩ := same.get at_
  have mem' := List.mem_of_getElem? at'
  obtain ⟨r, hr, req⟩ := original_mem mem
  obtain ⟨r', hr', req'⟩ := original_mem mem'
  obtain ⟨_, pre⟩ := left.prefix_ r hr
  obtain ⟨_, pre'⟩ := right.prefix_ r' hr'
  obtain ⟨params, total⟩ := prefix_unique good (by
    rw [req, req']
    exact left.recursor_address good functional right mem mem' eq) pre pre'
  have sizes : p.original.members.map (·.ctors.length) =
      p'.original.members.map (·.ctors.length) :=
    List.forall₂_eq_eq_eq ▸ List.forall₂_map_left_iff.mpr
      (List.forall₂_map_right_iff.mpr (same.imp fun _ _ h => h.size))
  rw [recPrefix_eq, recPrefix_eq, sizes, params, same.length_eq] at total
  have lengths := length_eq_of_total (xs := p.auxiliary.map (·.rules.length))
    (ys := p'.auxiliary.map (·.rules.length)) (by
      intro i x y hx hy
      simp only [List.getElem?_map, Option.map_eq_some_iff] at hx hy
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨a', ha', rfl⟩ := hy
      have count := right.counts a' (List.mem_append_right _ (List.mem_of_getElem? ha'))
      rw [← left.auxiliary_address good functional right same ha ha'] at count
      exact ruleCount_unique good
        (left.counts a (List.mem_append_right _ (List.mem_of_getElem? ha))) count)
    (by simp only [List.length_map]; omega)
  simpa only [List.length_map] using lengths

end VLean.K.History.Reuse
