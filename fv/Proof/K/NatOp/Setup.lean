import Proof.K.NatOp.Rows
import Proof.K.ExportCore.Execution
import Batteries.Tactic.OpenPrivate

/-! The two facts about the pinned addresses that the class of a slot row
needs, from the setup of the K parameters.

The setup places each limb of a root digest and its negation in adjacent
parameter slots, and it rejects an arena in which two of the fifteen
pinned addresses share their first limb. Each pin is a root of the setup,
so a successful setup run gives `Pins` for its parameters. A logged
replay of the setup gives the sign pairs and identifies each pin with its
arena node; the distinct first limbs are then a premise on the arena. -/

set_option autoImplicit false
namespace VLean.K.NatOp

open Swirl
open EndToEnd (Block Digest forward forwardSpec mem_support_forward_bind_iff
  mem_support_forward_pure_iff)
open private distinctFirstLimbs from Proof.K.Setup

/-- The root of pin `i`: its slots are the sixteen slots of this root. -/
def root (i : Nat) : Nat := pin i / 16

/-- The setup node of the pinned address of class `i + 1`. -/
def node (i : Nat) : Nat := SetupData.natAddresses.getD i 0

theorem pin_root : ∀ i < 15, pin i = 16 * root i := by decide

theorem address_node : ∀ i < 15, SetupData.natAddresses[i]? = some (node i) := by decide

set_option maxRecDepth 20000 in
theorem root_node : ∀ i < 15, SetupData.roots[root i]? = some (node i) := by decide

/-- The first-limb test of the setup as a recursion over the indices. -/
def scan (arena : Array Digest) : List Nat → Array F → Bool
  | [], _ => true
  | index :: rest, seen =>
    match arena[index]? with
    | some digest => !seen.contains digest[0] && scan arena rest (seen.push digest[0])
    | none => false

theorem distinctFirstLimbs_eq (arena : Array Digest) (indices : Array Nat) :
    distinctFirstLimbs arena indices = scan arena indices.toList #[] := by
  unfold distinctFirstLimbs
  simp only [← Array.forIn_toList]
  generalize indices.toList = l
  generalize (#[] : Array F) = seen
  induction l generalizing seen with
  | nil => simp [scan]
  | cons index rest ih =>
    simp only [List.forIn_cons, scan]
    cases arena[index]? with
    | none => simp
    | some digest =>
      by_cases duplicate : digest[0] ∈ seen
      · simp [duplicate]
      · simpa [duplicate] using ih (seen.push digest[0])

/-- An accepted scan finds an arena entry at every index. Its first limb
has not been seen before, and the first limbs at two positions differ. -/
theorem scan_distinct {arena : Array Digest} {l : List Nat} {seen : Array F}
    (accepted : scan arena l seen = true) :
    (∀ i index : Nat, l[i]? = some index →
      ∃ digest : Digest, arena[index]? = some digest ∧ seen.contains digest[0] = false) ∧
    (∀ (i j x y : Nat) (a b : Digest), l[i]? = some x → l[j]? = some y → arena[x]? = some a →
      arena[y]? = some b → a[0] = b[0] → i = j) := by
  induction l generalizing seen with
  | nil => exact ⟨fun i index at_ => by simp at at_, fun i j x y a b at_ => by simp at at_⟩
  | cons head rest ih =>
    unfold scan at accepted
    cases found : arena[head]? with
    | none => simp [found] at accepted
    | some digest =>
      simp only [found, Bool.and_eq_true, Bool.not_eq_true'] at accepted
      obtain ⟨fresh, later⟩ := accepted
      obtain ⟨present, distinct⟩ := ih later
      have unseen : ∀ i index : Nat, rest[i]? = some index →
          ∃ entry : Digest, arena[index]? = some entry ∧
            seen.contains entry[0] = false ∧ entry[0] ≠ digest[0] := by
        intro i index at_
        obtain ⟨entry, there, absent⟩ := present i index at_
        rw [Array.contains_push, Bool.or_eq_false_iff] at absent
        exact ⟨entry, there, absent.1, by simpa using absent.2⟩
      constructor
      · intro i index at_
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at at_
          subst at_
          exact ⟨digest, found, fresh⟩
        | succ i =>
          obtain ⟨entry, there, absent, _⟩ := unseen i index (by simpa using at_)
          exact ⟨entry, there, absent⟩
      · intro i j x y a b atI atJ atX atY same
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at atI
          subst atI
          have first : a = digest := Option.some.inj (atX.symm.trans found)
          cases j with
          | zero => rfl
          | succ j =>
            obtain ⟨entry, there, _, differs⟩ := unseen j y (by simpa using atJ)
            have second : b = entry := Option.some.inj (atY.symm.trans there)
            subst first second
            exact absurd same.symm differs
        | succ i =>
          cases j with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at atJ
            subst atJ
            have second : b = digest := Option.some.inj (atY.symm.trans found)
            obtain ⟨entry, there, _, differs⟩ := unseen i x (by simpa using atI)
            have first : a = entry := Option.some.inj (atX.symm.trans there)
            subst first second
            exact absurd same differs
          | succ j =>
            have eq := distinct i j x y a b (by simpa using atI) (by simpa using atJ) atX atY same
            rw [eq]

variable {params : Array F}

/-- The parameters of an accepted arena satisfy the two facts about the
pins. -/
theorem Pins.of_setupResult {arena : Array Digest} (done : setupResult arena = some params) :
    Pins params := by
  unfold setupResult at done
  split at done
  · next checks =>
    rw [Bool.and_eq_true, distinctFirstLimbs_eq, distinctFirstLimbs_eq] at checks
    obtain ⟨_, distinct⟩ := scan_distinct checks.2
    generalize rootsEq : (SetupData.roots.mapM fun index => arena[index]?) = digests at done
    cases digests with
    | none => cases done
    | some digests =>
      have paramsEq : params = Generated.signedParams digests := (Option.some.inj done).symm
      subst paramsEq
      have slots : ∀ i < 15, ∃ digest : Digest, arena[node i]? = some digest ∧
          ∀ (l : Nat) (bound : l < 8),
            cell (Generated.signedParams digests) (pin i + 2 * l) = digest[l] ∧
            cell (Generated.signedParams digests) (pin i + 1 + 2 * l) = -digest[l] := by
        intro i lt
        obtain ⟨digest, listed, there⟩ := setup_mapM_lookup rootsEq (root_node i lt)
        refine ⟨digest, there, fun l bound => ?_⟩
        have signed := signedParams_slots_of_lookup listed ⟨l, bound⟩
        rw [pin_root i lt, show 16 * root i + 1 + 2 * l = 16 * root i + 2 * l + 1 by omega]
        exact ⟨congrArg (fun entry : Option F => entry.getD 0) signed.1,
          congrArg (fun entry : Option F => entry.getD 0) signed.2⟩
      constructor
      · intro i lt l bound
        obtain ⟨digest, _, limbs⟩ := slots i lt
        rw [(limbs l bound).1, (limbs l bound).2]
      · intro i lt j bound same
        obtain ⟨first, atFirst, firstLimbs⟩ := slots i lt
        obtain ⟨second, atSecond, secondLimbs⟩ := slots j bound
        have firstLimb := (firstLimbs 0 (by decide)).1
        have secondLimb := (secondLimbs 0 (by decide)).1
        rw [Nat.mul_zero, Nat.add_zero] at firstLimb secondLimb
        rw [firstLimb, secondLimb] at same
        exact distinct i j (node i) (node j) first second
          (by simpa using address_node i lt) (by simpa using address_node j bound)
          atFirst atSecond same
  · cases done

-- Keep the generated data folded while the setup program is opened.
attribute [local irreducible] SetupData.steps SetupData.literals SetupData.roots replaySetup
  setupParams

/-- A successful setup run returns the parameters of an accepted arena. -/
theorem setupResult_of_mem_support {p : Equiv.Perm Block} {start finish : Finset Block}
    (h : (some params, finish) ∈ support ((simulateQ (forward p) setupParams).run start)) :
    ∃ arena : Array Digest, setupResult arena = some params := by
  let next : Option (Array Digest) → OracleComp forwardSpec (Option (Array F)) :=
    fun
    | none => pure none
    | some arena => pure (setupResult arena)
  have setupEq : setupParams = replaySetup SetupData.steps.toList SetupData.literals >>= next := by
    unfold setupParams
    congr 1
    funext result
    cases result <;> rfl
  rw [setupEq] at h
  obtain ⟨result, mid, _, doneRun⟩ := (mem_support_forward_bind_iff
    (program := replaySetup SetupData.steps.toList SetupData.literals) (next := next)).mp h
  cases result with
  | none =>
    change (some params, finish) ∈ support ((simulateQ (forward p)
      (pure none : OracleComp forwardSpec (Option (Array F)))).run mid) at doneRun
    cases (mem_support_forward_pure_iff.mp doneRun).1
  | some arena =>
    change (some params, finish) ∈ support ((simulateQ (forward p)
      (pure (setupResult arena) : OracleComp forwardSpec (Option (Array F)))).run mid) at doneRun
    exact ⟨arena, (mem_support_forward_pure_iff.mp doneRun).1.symm⟩

/-- The parameters of a successful setup run satisfy the two facts about
the pins. -/
theorem pins_of_mem_support {p : Equiv.Perm Block} {start finish : Finset Block}
    (h : (some params, finish) ∈ support ((simulateQ (forward p) setupParams).run start)) :
    Pins params := by
  obtain ⟨arena, done⟩ := setupResult_of_mem_support h
  exact Pins.of_setupResult done

variable {arena : Nat → Vector F 8} {log : J0.Log}

/-- In a logged replay of the setup, the pinned address of class `i + 1`
is the digest of its setup node. -/
theorem pinDigest_of_replay (replay : ExportCore.SetupReplay arena params log) {i : Nat}
    (lt : i < 15) : pinDigest params i = (arena (node i)).toList := by
  rw [pinDigest, pin_root i lt]
  exact ExportCore.root_digest replay (root_node i lt)

/-- A logged replay of the setup gives the sign pairs of the pins. The
distinct first limbs are a premise on the arena of the replay. -/
theorem Pins.of_replay (replay : ExportCore.SetupReplay arena params log)
    (distinct : ∀ i < 15, ∀ j < 15, (arena (node i))[0] = (arena (node j))[0] → i = j) :
    Pins params := by
  have slots : ∀ i < 15, ∀ (l : Nat) (bound : l < 8),
      cell params (pin i + 2 * l) = (arena (node i))[l] ∧
      cell params (pin i + 1 + 2 * l) = -(arena (node i))[l] := by
    intro i lt l bound
    have signed := replay.root (root i) (node i) (root_node i lt) ⟨l, bound⟩
    rw [pin_root i lt, show 16 * root i + 1 + 2 * l = 16 * root i + (2 * l + 1) by omega]
    exact ⟨congrArg (fun entry : Option F => entry.getD 0) signed.1,
      congrArg (fun entry : Option F => entry.getD 0) signed.2⟩
  constructor
  · intro i lt l bound
    rw [(slots i lt l bound).1, (slots i lt l bound).2]
  · intro i lt j bound same
    have first := (slots i lt 0 (by decide)).1
    have second := (slots j bound 0 (by decide)).1
    rw [Nat.mul_zero, Nat.add_zero] at first second
    exact distinct i lt j bound (by rw [← first, ← second]; exact same)

end VLean.K.NatOp
