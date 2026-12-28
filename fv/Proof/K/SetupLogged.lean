import Proof.K.Setup
import Proof.EndToEnd.Opening.Setup

set_option autoImplicit false
namespace VLean.K

open EndToEnd (Block Digest compress forward forwardSpec
  mem_support_forward_bind_iff mem_support_forward_pure_iff)
open J0.Encoding (call logOf mem_logOf unpack)

private theorem replaySetup_nil (arena : Array Digest) :
    replaySetup [] arena = pure (some arena) := by
  simp [replaySetup]

private theorem replaySetup_cons (rest : List (Nat × Nat)) (arena : Array Digest)
    (l r : Nat) :
    replaySetup ((l, r) :: rest) arena =
      match arena[l]?, arena[r]? with
      | some a, some b => compress a b >>= fun out => replaySetup rest (arena.push out)
      | _, _ => pure none := by
  unfold replaySetup
  simp only [List.forIn_cons]
  cases ha : arena[l]? <;> cases hb : arena[r]? <;>
    simp_all [bind_assoc]

/-- At one replay row, both operands come from the arena prefix available at that row.
The result is the feed-forward value of the permutation at the logged input pair. -/
structure ReplayStepLogged (p : Equiv.Perm Block) (seen : Finset Block)
    (arena : Array Digest) (next l r : Nat) : Prop where
  leftBefore : l < next
  rightBefore : r < next
  inputs : ∃ a b : Digest, arena[l]? = some a ∧ arena[r]? = some b ∧
    (a, b) ∈ seen ∧ arena[next]? = some (Vector.zipWith (· + ·) (p (a, b)).1 a)

private theorem some_lookup_before_size {arena : Array Digest} {i : Nat} {d : Digest}
    (h : arena[i]? = some d) : i < arena.size := by
  by_contra hn
  simp [getElem?_neg arena i hn] at h

private theorem push_preserves_lookup {arena : Array Digest} {i : Nat} {d : Digest}
    (h : arena[i]? = some d) (out : Digest) : (arena.push out)[i]? = some d := by
  rw [Array.getElem?_push, ite_eq_right (Nat.ne_of_lt (some_lookup_before_size h))]
  exact h

/-- A successful replay preserves its initial entries and accounts for every step at
the index where it appended its output. The initial log is arbitrary. -/
theorem replaySetup_logged_of_mem_support {p : Equiv.Perm Block}
    {steps : List (Nat × Nat)} {initial arena : Array Digest} {start finish seen : Finset Block}
    (h : (some arena, finish) ∈ support ((simulateQ (forward p)
      (replaySetup steps initial)).run start))
    (le : finish ⊆ seen) :
    (∀ (i : Nat) (d : Digest), initial[i]? = some d → arena[i]? = some d) ∧
    (∀ (i l r : Nat), steps[i]? = some (l, r) →
      ReplayStepLogged p seen arena (initial.size + i) l r) := by
  induction steps generalizing initial start with
  | nil =>
    rw [replaySetup_nil] at h
    obtain ⟨eq, _⟩ := mem_support_forward_pure_iff.mp h
    cases eq
    exact ⟨fun _ _ h => h, by simp⟩
  | cons step rest ih =>
    obtain ⟨left, right⟩ := step
    rw [replaySetup_cons] at h
    cases ha : initial[left]? with
    | none =>
      rw [ha] at h
      cases (mem_support_forward_pure_iff.mp h).1
    | some a =>
      cases hb : initial[right]? with
      | none =>
        rw [ha, hb] at h
        cases (mem_support_forward_pure_iff.mp h).1
      | some b =>
        rw [ha, hb] at h
        obtain ⟨out, mid, stepRun, restRun⟩ := mem_support_forward_bind_iff.mp h
        have midToSeen := (EndToEnd.simulateQ_forward_subset restRun).trans le
        rw [EndToEnd.compress_run, mem_support_pure_iff, Prod.mk.injEq] at stepRun
        obtain ⟨rfl, rfl⟩ := stepRun
        obtain ⟨preserve, rows⟩ := ih restRun
        refine ⟨fun i d hi => preserve i d (push_preserves_lookup hi _), ?_⟩
        intro i l r row
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at row
          obtain ⟨rfl, rfl⟩ := row
          exact ⟨some_lookup_before_size ha, some_lookup_before_size hb, a, b,
            preserve _ _ (push_preserves_lookup ha _), preserve _ _ (push_preserves_lookup hb _),
            midToSeen (Finset.mem_insert_self _ _), preserve _ _ Array.getElem?_push_size⟩
        | succ i =>
          have tail := rows i l r row
          simpa only [Array.size_push, Nat.add_right_comm, Nat.add_assoc] using tail

-- Keep generated data folded in the symbolic replay proofs.
attribute [local irreducible] SetupData.steps SetupData.literals SetupData.roots replaySetup setupParams

/-- A successful setup has one append-only replay arena and one ordered root inventory.
Every row in that arena is accounted for by the very permutation used by setup. -/
theorem setupParams_logged_of_mem_support {p : Equiv.Perm Block}
    {params : Array Swirl.F} {start finish seen : Finset Block}
    (h : (some params, finish) ∈ support ((simulateQ (forward p) setupParams).run start))
    (le : finish ⊆ seen) :
    ∃ arena digests : Array Digest,
      (∀ (i : Nat) (d : Digest), SetupData.literals[i]? = some d → arena[i]? = some d) ∧
      (∀ (i l r : Nat), SetupData.steps[i]? = some (l, r) →
        ReplayStepLogged p seen arena (SetupData.literals.size + i) l r) ∧
      (SetupData.roots.mapM fun index => arena[index]?) = some digests ∧
      params = Generated.signedParams digests := by
  let next : Option (Array Digest) → OracleComp forwardSpec (Option (Array Swirl.F)) :=
    fun
    | none => pure none
    | some arena => pure (setupResult arena)
  have setupEq : setupParams = replaySetup SetupData.steps.toList SetupData.literals >>= next := by
    unfold setupParams
    congr 1
    funext result
    cases result <;> rfl
  rw [setupEq] at h
  obtain ⟨result, mid, replayRun, doneRun⟩ := (mem_support_forward_bind_iff
    (program := replaySetup SetupData.steps.toList SetupData.literals) (next := next)).mp h
  cases result with
  | none =>
    change (some params, finish) ∈ support ((simulateQ (forward p)
      (pure none : OracleComp forwardSpec (Option (Array Swirl.F)))).run mid) at doneRun
    cases (mem_support_forward_pure_iff.mp doneRun).1
  | some arena =>
    change (some params, finish) ∈ support ((simulateQ (forward p)
      (pure (setupResult arena) : OracleComp forwardSpec (Option (Array Swirl.F)))).run mid) at doneRun
    obtain ⟨done, rfl⟩ := mem_support_forward_pure_iff.mp doneRun
    obtain ⟨preserve, rows⟩ := replaySetup_logged_of_mem_support replayRun le
    unfold setupResult at done
    split at done
    · generalize rootsEq : (SetupData.roots.mapM fun index => arena[index]?) = roots at done
      cases roots with
      | none => cases done
      | some digests =>
        exact ⟨arena, digests, preserve, fun i l r row => rows i l r (by simpa only [Array.getElem?_toList] using row),
          rootsEq, Option.some.inj done⟩
    · cases done

private theorem list_forall₂_lookup {α β : Type} {rel : α → β → Prop}
    {xs : List α} {ys : List β} (h : List.Forall₂ rel xs ys)
    {i : Nat} {x : α} (atX : xs[i]? = some x) :
    ∃ y, ys[i]? = some y ∧ rel x y := by
  induction h generalizing i with
  | nil => simp at atX
  | cons hxy _ ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at atX
      cases atX
      exact ⟨_, rfl, hxy⟩
    | succ i => exact ih atX

theorem setup_mapM_lookup {α β : Type} {f : α → Option β} {xs : Array α} {ys : Array β}
    (h : xs.mapM f = some ys) {i : Nat} {x : α} (atX : xs[i]? = some x) :
    ∃ y, ys[i]? = some y ∧ f x = some y := by
  have listMap : xs.toList.mapM f = some ys.toList := by
    rw [← Array.toList_mapM, h]
    rfl
  have pairs := List.mapM_eq_some_iff_forall₂.mp listMap
  simpa using list_forall₂_lookup pairs (by simpa using atX)

/-- The two parameter slots occupied by each limb of a candidate digest. -/
def SignedSlots (params : Array Swirl.F) (i : Nat) (d : Digest) : Prop :=
  ∀ j : Fin 8, params[16 * i + 2 * j.val]? = some d[j.val] ∧
    params[16 * i + 2 * j.val + 1]? = some (-d[j.val])

private def signPair (x : Swirl.F) : Vector Swirl.F 2 := #v[x, -x]

theorem signedParams_slots_of_lookup {digests : Array Digest} {i : Nat} {d : Digest}
    (atD : digests[i]? = some d) :
    SignedSlots (Generated.signedParams digests) i d := by
  have inDigests := some_lookup_before_size atD
  have atD' : digests[i] = d := by
    rw [getElem?_pos digests i inDigests, Option.some.injEq] at atD
    exact atD
  let src : Vector Digest digests.size := ⟨digests, rfl⟩
  let signed := src.flatMap (fun digest => digest.flatMap signPair)
  have getSign (j : Fin 8) (s : Nat) (hs : s < 2) :
      signed[16 * i + 2 * j.val + s]? = some (signPair d[j.val])[s] := by
    have outerDiv : (16 * i + 2 * j.val + s) / 16 = i := by omega
    have outerMod : (16 * i + 2 * j.val + s) % 16 = 2 * j.val + s := by omega
    have outerBound : 16 * i + 2 * j.val + s < digests.size * 16 := by omega
    have innerDiv : (2 * j.val + s) / 2 = j.val := by omega
    have innerMod : (2 * j.val + s) % 2 = s := by omega
    have innerBound : 2 * j.val + s < 8 * 2 := by omega
    simp only [signed, Vector.getElem?_flatMap, show 8 * 2 = 16 by rfl, outerBound,
      dite_true, outerDiv, outerMod]
    simp only [Vector.getElem_flatMap innerBound, innerDiv, innerMod]
    change some (signPair digests[i][j.val])[s] = _
    rw [atD']
  intro j
  change signed.toArray[16 * i + 2 * j.val]? = _ ∧ signed.toArray[16 * i + 2 * j.val + 1]? = _
  rw [Vector.getElem?_toArray, Vector.getElem?_toArray]
  exact ⟨getSign j 0 (by decide), getSign j 1 (by decide)⟩

/-- If a candidate root is a replay step on two literals, its signed slots contain
the result of that very call in the shared log. -/
theorem setupParams_literalStepSlots_of_mem_support {p : Equiv.Perm Block}
    {params : Array Swirl.F} {start finish seen : Finset Block}
    (h : (some params, finish) ∈ support ((simulateQ (forward p) setupParams).run start))
    (le : finish ⊆ seen) {i row l r : Nat} {left right : Digest}
    (root : SetupData.roots[i]? = some (SetupData.literals.size + row))
    (step : SetupData.steps[row]? = some (l, r))
    (litLeft : SetupData.literals[l]? = some left)
    (litRight : SetupData.literals[r]? = some right) :
    ∃ out : Digest, SignedSlots params i out ∧
      (left, right) ∈ seen ∧
      J0.Call.mk (unpack left) (unpack right) (unpack out) ∈ logOf p seen := by
  obtain ⟨arena, digests, preserve, rows, roots, rfl⟩ := setupParams_logged_of_mem_support h le
  obtain ⟨a, b, ha, hb, inSeen, outAt⟩ := (rows row l r step).inputs
  have eqLeft := Option.some.inj (ha.symm.trans (preserve l left litLeft))
  have eqRight := Option.some.inj (hb.symm.trans (preserve r right litRight))
  subst a b
  obtain ⟨out, inDigests, inArena⟩ := setup_mapM_lookup roots root
  have outEq := Option.some.inj (inArena.symm.trans outAt)
  subst out
  refine ⟨_, signedParams_slots_of_lookup inDigests, inSeen, (mem_logOf _ _ _).mpr ⟨_, inSeen, ?_⟩⟩
  simp [call, unpack, Vector.toList_zipWith]

section
attribute [local semireducible] SetupData.literals
set_option maxRecDepth 4096
private theorem zero_literal : SetupData.literals[0]? = some EndToEnd.zero := by rfl
end

/-- Recover any candidate header given its generated root, row and literal indices. -/
theorem setupParams_header_of_mem_support {p : Equiv.Perm Block}
    {params : Array Swirl.F} {start finish seen : Finset Block}
    (h : (some params, finish) ∈ support ((simulateQ (forward p) setupParams).run start))
    (le : finish ⊆ seen) {i row r : Nat} {tag size : Swirl.F}
    (root : SetupData.roots[i]? = some (SetupData.literals.size + row))
    (step : SetupData.steps[row]? = some (0, r))
    (litRight : SetupData.literals[r]? = some #v[tag, size, 0, 0, 0, 0, 0, 0]) :
    ∃ out : Digest, SignedSlots params i out ∧
      J0.Call.mk J0.zero (tag :: size :: List.replicate 6 0) (unpack out) ∈ logOf p seen := by
  obtain ⟨out, slots, _, logged⟩ := setupParams_literalStepSlots_of_mem_support h le root step
    zero_literal litRight
  exact ⟨out, slots, logged⟩

section
attribute [local semireducible] SetupData.steps SetupData.literals SetupData.roots
set_option maxRecDepth 4096

theorem setupParams_header80_zero_of_mem_support {p : Equiv.Perm Block}
    {params : Array Swirl.F} {start finish seen : Finset Block}
    (h : (some params, finish) ∈ support ((simulateQ (forward p) setupParams).run start))
    (le : finish ⊆ seen) :
    ∃ out : Digest, SignedSlots params 22 out ∧
      J0.Call.mk J0.zero (J0.header 80) (unpack out) ∈ logOf p seen :=
  setupParams_header_of_mem_support h le (i := 22) (row := 22) (r := 23) (tag := 80) (size := 0)
    (by rfl) (by rw [← Array.getElem?_toList, SetupData.steps, Array.toList_flatten]; rfl) (by rfl)

theorem setupParams_header80_one_of_mem_support {p : Equiv.Perm Block}
    {params : Array Swirl.F} {start finish seen : Finset Block}
    (h : (some params, finish) ∈ support ((simulateQ (forward p) setupParams).run start))
    (le : finish ⊆ seen) :
    ∃ out : Digest, SignedSlots params 23 out ∧
      J0.Call.mk J0.zero (80 :: 1 :: List.replicate 6 0) (unpack out) ∈ logOf p seen :=
  setupParams_header_of_mem_support h le (i := 23) (row := 23) (r := 24) (tag := 80) (size := 1)
    (by rfl) (by rw [← Array.getElem?_toList, SetupData.steps, Array.toList_flatten]; rfl) (by rfl)

theorem setupParams_header81_of_mem_support {p : Equiv.Perm Block}
    {params : Array Swirl.F} {start finish seen : Finset Block}
    (h : (some params, finish) ∈ support ((simulateQ (forward p) setupParams).run start))
    (le : finish ⊆ seen) :
    ∃ out : Digest, SignedSlots params 24 out ∧
      J0.Call.mk J0.zero (J0.header 81) (unpack out) ∈ logOf p seen :=
  setupParams_header_of_mem_support h le (i := 24) (row := 24) (r := 25) (tag := 81) (size := 0)
    (by rfl) (by rw [← Array.getElem?_toList, SetupData.steps, Array.toList_flatten]; rfl) (by rfl)

theorem setupParams_header85_of_mem_support {p : Equiv.Perm Block}
    {params : Array Swirl.F} {start finish seen : Finset Block}
    (h : (some params, finish) ∈ support ((simulateQ (forward p) setupParams).run start))
    (le : finish ⊆ seen) :
    ∃ out : Digest, SignedSlots params 25 out ∧
      J0.Call.mk J0.zero (J0.header 85) (unpack out) ∈ logOf p seen :=
  setupParams_header_of_mem_support h le (i := 25) (row := 25) (r := 26) (tag := 85) (size := 0)
    (by rfl) (by rw [← Array.getElem?_toList, SetupData.steps, Array.toList_flatten]; rfl) (by rfl)

theorem setupParams_header86_of_mem_support {p : Equiv.Perm Block}
    {params : Array Swirl.F} {start finish seen : Finset Block}
    (h : (some params, finish) ∈ support ((simulateQ (forward p) setupParams).run start))
    (le : finish ⊆ seen) :
    ∃ out : Digest, SignedSlots params 26 out ∧
      J0.Call.mk J0.zero (J0.header 86) (unpack out) ∈ logOf p seen :=
  setupParams_header_of_mem_support h le (i := 26) (row := 26) (r := 27) (tag := 86) (size := 0)
    (by rfl) (by rw [← Array.getElem?_toList, SetupData.steps, Array.toList_flatten]; rfl) (by rfl)

end

end VLean.K
