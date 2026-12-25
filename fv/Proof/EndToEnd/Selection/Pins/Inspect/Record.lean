import Proof.EndToEnd.BlockMembers.Fields

/-! What a copy of a pinned record keeps.

A copy has the kind, the name and the counts of its pin. Its terms are the terms
of the pin at other level parameters, so the constants in them are the same. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Encoder.Pin
open ConLeche
open private mentions recursiveDomain from Proof.EndToEnd.Encoder.Declaration

variable {c p : ConstantInfo}

/-- A copy is the pin at the names of the copy, up to the capabilities of a former. -/
theorem copy_cases (h : pinCopyOk c p = true) :
    (∃ v caps v' caps', c = .indInfo v caps ∧ p = .indInfo v' caps' ∧
      v = v'.atLps v.levelParams) ∨ c = p.atLps c.toConstantVal.levelParams := by
  have agrees : pinAgrees c (p.atLps c.toConstantVal.levelParams) = true :=
    (Bool.and_eq_true_iff.mp h).2
  unfold pinAgrees at agrees
  split at agrees
  · rename_i v caps v' caps' eq
    cases p <;> simp only [ConstantInfo.atLps, ConstantInfo.indInfo.injEq, reduceCtorEq] at eq
    exact .inl ⟨_, _, _, _, rfl, rfl, (ConstantVal.eq_of_beqP agrees).trans eq.1.symm⟩
  · exact .inr (ConstantInfo.eq_of_beqP agrees)

theorem copy_arity (h : pinCopyOk c p = true) :
    c.toConstantVal.levelParams.length = p.toConstantVal.levelParams.length :=
  beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2

theorem copy_cv (h : pinCopyOk c p = true) :
    c.toConstantVal = p.toConstantVal.atLps c.toConstantVal.levelParams := by
  rcases copy_cases h with ⟨_, _, _, _, rfl, rfl, eq⟩ | eq
  · exact eq
  · refine (congrArg ConstantInfo.toConstantVal eq).trans ?_
    cases p <;> rfl

theorem copy_name (h : pinCopyOk c p = true) : c.name = p.name :=
  (congrArg ConstantVal.name (copy_cv h) :)

/-- A test that the level parameters and the capabilities do not change
gives the same answer on a copy. -/
theorem copy_invariant {α : Type} (f : ConstantInfo → α)
    (former : ∀ v caps v' caps', f (.indInfo v caps) = f (.indInfo v' caps'))
    (levels : ∀ r ps, f (r.atLps ps) = f r) (h : pinCopyOk c p = true) : f c = f p := by
  rcases copy_cases h with ⟨_, _, _, _, rfl, rfl, _⟩ | eq
  · exact former ..
  · exact (congrArg f eq).trans (levels _ _)

private theorem mentions_levels (names : List Name) (ks : List Name) (us : List Level) :
    ∀ e : Expr, mentions names (e.instantiateLevelParams ks us) = mentions names e
  | .bvar _ | .sort _ | .const .. | .lit _ => rfl
  | .fvar _ e | .proj _ _ e => mentions_levels names ks us e
  | .app a b | .lam a b | .forallE a b =>
    congrArg₂ or (mentions_levels names ks us a) (mentions_levels names ks us b)
  | .letE t v b =>
    congrArg₂ or (congrArg₂ or (mentions_levels names ks us t) (mentions_levels names ks us v))
      (mentions_levels names ks us b)

private theorem recursiveDomain_levels (names : List Name) (ks : List Name) (us : List Level) :
    ∀ e : Expr, recursiveDomain names (e.instantiateLevelParams ks us) = recursiveDomain names e
  | .bvar _ | .sort _ | .const .. | .lit _ | .fvar .. | .proj .. | .app .. | .lam ..
  | .letE .. => rfl
  | .forallE a b =>
    congrArg₂ or (mentions_levels names ks us a) (recursiveDomain_levels names ks us b)

/-- A constructor and its pin have recursive fields for the same family. -/
theorem copy_recursiveDomain (names : List Name) (h : pinCopyOk c p = true) :
    recursiveDomain names c.toConstantVal.type = recursiveDomain names p.toConstantVal.type := by
  rw [copy_cv h]
  exact recursiveDomain_levels ..

end VLean.EndToEnd.Encoder.Pin

#print axioms VLean.EndToEnd.Encoder.Pin.copy_cases
#print axioms VLean.EndToEnd.Encoder.Pin.copy_invariant
#print axioms VLean.EndToEnd.Encoder.Pin.copy_recursiveDomain
