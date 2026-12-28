import Proof.K.Judgment.Batch

/-! Terms and their digests relative to a block.

A relative digest has no term by itself: it holds references that name a member
of the block by its coordinates. `Reads` relates a digest to a term under a
relation `slot` between the digest of a reference and the number of the slot
that the reference means. It says how each constructor is hashed, so it does not
mention a batch, a row or a rank. Levels, natural numbers and strings have their
closed digests, which the log alone determines. -/

set_option autoImplicit false
namespace VLean.K.Family.Relative
open Swirl J0 Expressions

variable {log : Log} {slot slot' : Digest → Nat → Prop} {d : Digest} {e e' : VLean.Expr}

/-- The digest opens to the term, where a reference means a slot by `slot`. The
head of a constant and the owner of a projection are references. -/
inductive Reads (log : Log) (slot : Digest → Nat → Prop) : Digest → VLean.Expr → Prop
  | bvar {d : Digest} {i : F} : Absorb log zero [16 :: i :: List.replicate 6 0] d →
      Reads log slot d (.bvar i.val)
  | sort {d level : Digest} : Hash log 17 [level] d →
      Reads log slot d (.sort (LevelHash.readLevel log level))
  | const {d ref levels : Digest} {n : Nat} : Hash log 18 [ref, levels] d → slot ref n →
      Reads log slot d (.const n (LevelHash.readLevels log levels))
  | app {d x y : Digest} {f a : VLean.Expr} : Hash log 19 [x, y] d →
      Reads log slot x f → Reads log slot y a → Reads log slot d (.app f a)
  | lam {d x y : Digest} {type body : VLean.Expr} : Hash log 20 [x, y] d →
      Reads log slot x type → Reads log slot y body → Reads log slot d (.lam type body)
  | pi {d x y : Digest} {type body : VLean.Expr} : Hash log 21 [x, y] d →
      Reads log slot x type → Reads log slot y body → Reads log slot d (.pi type body)
  | letE {d x y z : Digest} {type value body : VLean.Expr} : Hash log 22 [x, y, z] d →
      Reads log slot x type → Reads log slot y value → Reads log slot z body →
      Reads log slot d (.letE type value body)
  | proj {d ref x : Digest} {i : F} {n : Nat} {target : VLean.Expr} :
      Absorb log zero [23 :: i :: List.replicate 6 0, ref, x] d → slot ref n →
      Reads log slot x target → Reads log slot d (.proj n i.val target)
  | natLit {d tail : Digest} {rest : List Digest} : Absorb log zero ((24 :: tail) :: rest) d →
      Reads log slot d (.natLit (Literals.natReference log d))
  | strLit {d tail : Digest} {rest : List Digest} : Absorb log zero ((25 :: tail) :: rest) d →
      Reads log slot d (.strLit (Literals.stringReference log d))

/-- A term keeps its digest if every reference keeps its meaning. -/
theorem Reads.mono (h : Reads log slot d e) (le : ∀ {ref n}, slot ref n → slot' ref n) :
    Reads log slot' d e := by
  induction h with
  | bvar h => exact .bvar h
  | sort h => exact .sort h
  | const h ref => exact .const h (le ref)
  | app h _ _ f a => exact .app h f a
  | lam h _ _ f a => exact .lam h f a
  | pi h _ _ f a => exact .pi h f a
  | letE h _ _ _ t v b => exact .letE h t v b
  | proj h ref _ t => exact .proj h (le ref) t
  | natLit h => exact .natLit h
  | strLit h => exact .strLit h

/-- Two terms with one digest are equal if equal references mean the same slot.
The two relations between references and slots may come from different batches. -/
theorem Reads.unique (good : ¬Bad log) (h : Reads log slot d e) (h' : Reads log slot' d e')
    (same : ∀ {ref n n'}, slot ref n → slot' ref n' → n = n') : e = e' := by
  have opened {bs bs' : List Digest} {d : Digest} (h : Absorb log zero bs d) (h' : Absorb log zero bs' d) :
      bs = bs' := (blocks_of_absorb good h).symm.trans (blocks_of_absorb good h')
  induction h generalizing e' with
  | bvar h =>
    cases h' <;> rename_i h' <;> have eq := opened h h' <;> simp_all [header]
  | sort h =>
    cases h' <;> rename_i h' <;> have eq := opened h h' <;> simp_all [header]
  | natLit h =>
    cases h' <;> rename_i h' <;> have eq := opened h h' <;> simp_all [header]
  | strLit h =>
    cases h' <;> rename_i h' <;> have eq := opened h h' <;> simp_all [header]
  | const h ref =>
    cases h' with
    | const h' ref' =>
      have eq := opened h h'
      simp only [List.cons.injEq, and_true, true_and] at eq
      obtain ⟨rfl, rfl⟩ := eq
      rw [same ref ref']
    | bvar h' | sort h' | app h' | lam h' | pi h' | letE h' | proj h' | natLit h' | strLit h' =>
      exact absurd (opened h h') (by simp [header])
  | proj h ref _ ih =>
    cases h' with
    | proj h' ref' target =>
      have eq := opened h h'
      simp only [List.cons.injEq, and_true, true_and] at eq
      obtain ⟨rfl, rfl, rfl⟩ := eq
      rw [same ref ref', ih target]
    | bvar h' | sort h' | const h' | app h' | lam h' | pi h' | letE h' | natLit h' | strLit h' =>
      exact absurd (opened h h') (by simp [header])
  | app h _ _ ihf iha =>
    cases h' with
    | app h' f a =>
      have eq := opened h h'
      simp only [List.cons.injEq, and_true, true_and] at eq
      obtain ⟨rfl, rfl⟩ := eq
      rw [ihf f, iha a]
    | bvar h' | sort h' | const h' | lam h' | pi h' | letE h' | proj h' | natLit h' | strLit h' =>
      exact absurd (opened h h') (by simp [header])
  | lam h _ _ ihf iha =>
    cases h' with
    | lam h' f a =>
      have eq := opened h h'
      simp only [List.cons.injEq, and_true, true_and] at eq
      obtain ⟨rfl, rfl⟩ := eq
      rw [ihf f, iha a]
    | bvar h' | sort h' | const h' | app h' | pi h' | letE h' | proj h' | natLit h' | strLit h' =>
      exact absurd (opened h h') (by simp [header])
  | pi h _ _ ihf iha =>
    cases h' with
    | pi h' f a =>
      have eq := opened h h'
      simp only [List.cons.injEq, and_true, true_and] at eq
      obtain ⟨rfl, rfl⟩ := eq
      rw [ihf f, iha a]
    | bvar h' | sort h' | const h' | app h' | lam h' | letE h' | proj h' | natLit h' | strLit h' =>
      exact absurd (opened h h') (by simp [header])
  | letE h _ _ _ iht ihv ihb =>
    cases h' with
    | letE h' t v b =>
      have eq := opened h h'
      simp only [List.cons.injEq, and_true, true_and] at eq
      obtain ⟨rfl, rfl, rfl⟩ := eq
      rw [iht t, ihv v, ihb b]
    | bvar h' | sort h' | const h' | app h' | lam h' | pi h' | proj h' | natLit h' | strLit h' =>
      exact absurd (opened h h') (by simp [header])

end VLean.K.Family.Relative
