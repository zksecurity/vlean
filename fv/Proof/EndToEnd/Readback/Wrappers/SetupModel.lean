import Proof.K.History.Batch

/-! The premise `K.History.Setup` of the history theorems is satisfiable.

The arena keeps the literal values. Every other node gets a digest that no
literal and no other node has. The log of the generated steps over this arena
has no collision and is functional because the steps are pairwise distinct.
The log is an abstract one, not the transcript of a permutation. -/

set_option autoImplicit false
set_option maxRecDepth 3000
namespace VLean.EndToEnd.Pins
open Swirl K
open K.Slot.Reserved (pinCount nameNode)

/-! ### Checks of the generated data -/

/-- Split a list by one bit and pass both parts on. The accumulators keep the
kernel from evaluating a part more than once. -/
private def splitBit (bit : Nat) (next : List Nat → List Nat → Bool) :
    List Nat → List Nat → List Nat → Bool
  | [], off, on => next off on
  | x :: xs, off, on =>
    bif x.testBit bit then splitBit bit next xs off (x :: on) else splitBit bit next xs (x :: off) on

/-- Split the numbers by their bits until each part has at most one element. -/
private def distinctBits : Nat → List Nat → Bool
  | _, [] => true
  | _, [_] => true
  | 0, _ :: _ :: _ => false
  | k + 1, x :: y :: l =>
    splitBit k (fun off on => distinctBits k off && distinctBits k on) (x :: y :: l) [] []

private theorem splitBit_eq (bit : Nat) (next : List Nat → List Nat → Bool) (l off on : List Nat) :
    splitBit bit next l off on = next ((l.filter fun x => !x.testBit bit).reverse ++ off)
      ((l.filter fun x => x.testBit bit).reverse ++ on) := by
  induction l generalizing off on with
  | nil => rfl
  | cons x xs ih => cases h : x.testBit bit <;> simp [splitBit, h, ih]

private theorem nodup_of_distinctBits {k : Nat} {l : List Nat} (h : distinctBits k l = true) :
    l.Nodup := by
  induction k generalizing l with
  | zero =>
    match l with
    | [] | [_] => simp
    | _ :: _ :: _ => cases h
  | succ k ih =>
    match l with
    | [] | [_] => simp
    | x :: y :: l =>
      rw [distinctBits, splitBit_eq, Bool.and_eq_true, List.append_nil, List.append_nil] at h
      generalize x :: y :: l = l at h ⊢
      refine List.nodup_iff_count_le_one.mpr fun a => ?_
      cases bit : a.testBit k with
      | false =>
        rw [← List.count_filter (p := fun x => !x.testBit k) (by simp [bit])]
        exact List.nodup_iff_count_le_one.mp (List.nodup_reverse.mp (ih h.1)) a
      | true =>
        rw [← List.count_filter (p := fun x => x.testBit k) bit]
        exact List.nodup_iff_count_le_one.mp (List.nodup_reverse.mp (ih h.2)) a

/-! ### The arena and its log -/

/-- A digest that differs from every literal in its second limb. -/
private def fresh (n : Nat) : Vector F 8 := #v[ofNat n, 2013265920, 0, 0, 0, 0, 0, 0]

private def model (n : Nat) : Vector F 8 := (SetupData.literals[n]?).getD (fresh n)

/-- Only the distinctness of the keys of the literals matters. -/
private def digestKey (v : Vector F 8) : Nat := v.toList.foldl (fun a x => a * 64 + x.val) 0

private def stepKey (e : Nat × Nat) : Nat := e.1 * 9727 + e.2

private theorem literalCount : SetupData.literals.size = 460 := by rfl

set_option maxRecDepth 20000 in
private theorem stepCount : SetupData.steps.size = 9267 := by
  rw [SetupData.steps, ← Array.length_toList, Array.toList_flatten]
  rfl

private theorem literalKeys : (SetupData.literals.toList.map digestKey).Nodup :=
  nodup_of_distinctBits (k := 51) (by decide +kernel)

private theorem literalLimbs :
    SetupData.literals.toList.all (fun v => v[1] != 2013265920) = true := by decide +kernel

/-- The steps whose key has a fixed remainder. Four separate checks keep the
memory of the kernel low. -/
private def stepPart (r : Nat) : List Nat := (SetupData.steps.toList.map stepKey).filter (· % 4 == r)

private theorem part0 : distinctBits 27 (stepPart 0) = true := by
  rw [stepPart, SetupData.steps, Array.toList_flatten]
  decide +kernel

private theorem part1 : distinctBits 27 (stepPart 1) = true := by
  rw [stepPart, SetupData.steps, Array.toList_flatten]
  decide +kernel

private theorem part2 : distinctBits 27 (stepPart 2) = true := by
  rw [stepPart, SetupData.steps, Array.toList_flatten]
  decide +kernel

private theorem part3 : distinctBits 27 (stepPart 3) = true := by
  rw [stepPart, SetupData.steps, Array.toList_flatten]
  decide +kernel

private theorem stepKeys : (SetupData.steps.toList.map stepKey).Nodup := by
  refine List.nodup_iff_count_le_one.mpr fun a => ?_
  have part {r : Nat} (at_ : a % 4 = r) (h : distinctBits 27 (stepPart r) = true) :
      (SetupData.steps.toList.map stepKey).count a ≤ 1 := by
    rw [← List.count_filter (p := (· % 4 == r)) (by simpa using at_)]
    exact List.nodup_iff_count_le_one.mp (nodup_of_distinctBits h) a
  have : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
  rcases this with h | h | h | h
  · exact part h part0
  · exact part h part1
  · exact part h part2
  · exact part h part3

private theorem stepBounds :
    SetupData.steps.toList.all (fun e => decide (e.1 < 9727 ∧ e.2 < 9727)) = true := by
  rw [SetupData.steps, Array.toList_flatten]
  decide +kernel

attribute [local irreducible] SetupData.literals SetupData.steps SetupData.roots

private theorem model_fresh {n : Nat} (le : 460 ≤ n) : model n = fresh n := by
  rw [model, Array.getElem?_eq_none (by rw [literalCount]; exact le), Option.getD_none]

private theorem ofNat_injective {m n : Nat} (hm : m < 9727) (hn : n < 9727)
    (h : ofNat m = ofNat n) : m = n := by
  have eq : m % 2013265921 = n % 2013265921 := congrArg Fin.val h
  rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at eq

private theorem literal_apart {m n : Nat} (hm : m < 460) (hn : 460 ≤ n) : model m ≠ model n := by
  have bound : m < SetupData.literals.size := by rw [literalCount]; exact hm
  rw [model_fresh hn, model, Array.getElem?_eq_getElem bound, Option.getD_some]
  intro eq
  have limb := List.all_eq_true.mp literalLimbs _ (Array.getElem_mem_toList bound)
  rw [eq] at limb
  exact absurd limb (by simp [fresh])

private theorem model_injective {m n : Nat} (hm : m < 9727) (hn : n < 9727)
    (h : model m = model n) : m = n := by
  rcases Nat.lt_or_ge m 460 with lm | lm <;> rcases Nat.lt_or_ge n 460 with ln | ln
  · have bm : m < SetupData.literals.size := by rw [literalCount]; exact lm
    have bn : n < SetupData.literals.size := by rw [literalCount]; exact ln
    rw [model, model, Array.getElem?_eq_getElem bm, Array.getElem?_eq_getElem bn] at h
    refine (List.Nodup.getElem_inj_iff literalKeys (hi := by simpa using bm)
      (hj := by simpa using bn)).mp ?_
    simpa using congrArg digestKey h
  · exact absurd h (literal_apart lm ln)
  · exact absurd h.symm (literal_apart ln lm)
  · rw [model_fresh lm, model_fresh ln] at h
    exact ofNat_injective hm hn (congrArg (fun v : Vector F 8 => v[0]) h)

private def modelLog : J0.Log := SetupData.steps.toList.mapIdx fun i e =>
  ⟨(model e.1).toList, (model e.2).toList, (model (460 + i)).toList⟩

private theorem mem_modelLog {c : J0.Call} (h : c ∈ modelLog) :
    ∃ i e, SetupData.steps.toList[i]? = some e ∧ i < 9267 ∧ e.1 < 9727 ∧ e.2 < 9727 ∧
      c = ⟨(model e.1).toList, (model e.2).toList, (model (460 + i)).toList⟩ := by
  obtain ⟨i, lt, eq⟩ := List.mem_mapIdx.mp h
  have bounds := of_decide_eq_true (List.all_eq_true.mp stepBounds _ (List.getElem_mem lt))
  refine ⟨i, _, List.getElem?_eq_getElem lt, ?_, bounds.1, bounds.2, eq.symm⟩
  rwa [Array.length_toList, stepCount] at lt

private theorem step_unique {i j : Nat} {e : Nat × Nat} (hi : SetupData.steps.toList[i]? = some e)
    (hj : SetupData.steps.toList[j]? = some e) : i = j := by
  have li := (List.getElem?_eq_some_iff.mp hi).1
  refine (List.Nodup.getElem?_inj (by rw [List.length_map]; exact li) stepKeys).mp ?_
  rw [List.getElem?_map, List.getElem?_map, hi, hj]

private theorem modelLog_good : ¬J0.Bad modelLog := by
  rintro (⟨c, mem, out⟩ | ⟨c, mem, d, mem', out, apart⟩)
  · obtain ⟨i, e, _, _, _, _, rfl⟩ := mem_modelLog mem
    change (model (460 + i)).toList = J0.zero at out
    rw [model_fresh (Nat.le_add_right _ _)] at out
    exact absurd (congrArg (fun l => l[1]?) out) (by simp [fresh, J0.zero])
  · obtain ⟨i, e, hi, li, _, _, rfl⟩ := mem_modelLog mem
    obtain ⟨j, f, hj, lj, _, _, rfl⟩ := mem_modelLog mem'
    have same := model_injective (by omega) (by omega) (Vector.toList_inj.mp out)
    obtain rfl : i = j := by omega
    obtain rfl := Option.some.inj (hi.symm.trans hj)
    simp at apart

private theorem modelLog_functional : J0.Functional modelLog := by
  intro c mem d mem' left right
  obtain ⟨i, e, hi, _, l, r, rfl⟩ := mem_modelLog mem
  obtain ⟨j, f, hj, _, l', r', rfl⟩ := mem_modelLog mem'
  have eq : e = f := Prod.ext (model_injective l l' (Vector.toList_inj.mp left))
    (model_injective r r' (Vector.toList_inj.mp right))
  subst eq
  rw [step_unique hi hj]

private def modelParams : Array F := Generated.signedParams (SetupData.roots.map model)

private theorem model_replay : ExportCore.SetupReplay model modelParams modelLog where
  literal i value h := by rw [model, h, Option.getD_some]
  step i left right h := by
    rw [literalCount]
    refine List.mem_mapIdx.mpr ?_
    rw [← Array.getElem?_toList] at h
    obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp h
    exact ⟨i, lt, by rw [eq]⟩
  root i node h limb := by
    have at_ : (SetupData.roots.map model)[i]? = some (model node) := by
      rw [Array.getElem?_map, h, Option.map_some]
    exact signedParams_slots_of_lookup at_ limb

private theorem first_limb {m n : Nat} (hm : 460 ≤ m ∧ m < 9727) (hn : 460 ≤ n ∧ n < 9727)
    (h : (model m)[0] = (model n)[0]) : m = n := by
  rw [model_fresh hm.1, model_fresh hn.1] at h
  exact ofNat_injective hm.2 hn.2 h

private theorem natNodes : ∀ i < 15, (460 ≤ NatOp.node i ∧ NatOp.node i < 9727) ∧
    ∀ j < 15, NatOp.node i = NatOp.node j → i = j := by decide

private theorem nameNodes : ∀ i < pinCount, (460 ≤ nameNode i ∧ nameNode i < 9727) ∧
    ∀ j < pinCount, nameNode i = nameNode j → i = j := by decide +kernel

private theorem model_reserved : K.Slot.Reserved.Pins modelParams := by
  have slots {root node : Nat} (atRoot : SetupData.roots[root]? = some node) {l : Nat} (lt : l < 8) :
      cell modelParams (16 * root + 2 * l) = (model node)[l] ∧
      cell modelParams (16 * root + 1 + 2 * l) = -(model node)[l] := by
    obtain ⟨pos, neg⟩ := model_replay.root root node atRoot ⟨l, lt⟩
    rw [show 16 * root + 1 + 2 * l = 16 * root + (2 * l + 1) by omega]
    exact ⟨congrArg (fun x : Option F => x.getD 0) pos, congrArg (fun x : Option F => x.getD 0) neg⟩
  constructor
  · intro i hi l hl
    obtain ⟨pos, neg⟩ := slots (K.Slot.Reserved.name_root i hi) hl
    exact neg.trans (congrArg Neg.neg pos).symm
  · intro i hi l hl
    obtain ⟨pos, neg⟩ := slots (K.Slot.Reserved.address_root i hi) hl
    exact neg.trans (congrArg Neg.neg pos).symm
  · intro i hi j hj same
    refine (nameNodes i hi).2 j hj (first_limb (nameNodes i hi).1 (nameNodes j hj).1 ?_)
    exact (slots (K.Slot.Reserved.name_root i hi) (by decide : 0 < 8)).1.symm.trans
      (same.trans (slots (K.Slot.Reserved.name_root j hj) (by decide : 0 < 8)).1)

theorem setup_exists : ∃ params log, K.History.Setup params log :=
  ⟨modelParams, modelLog, ⟨model, model_replay⟩,
    NatOp.Pins.of_replay model_replay fun i hi j hj same =>
      (natNodes i hi).2 j hj (first_limb (natNodes i hi).1 (natNodes j hj).1 same),
    modelLog_good, modelLog_functional, model_reserved⟩

end VLean.EndToEnd.Pins
