import Proof.K.Nested.Substitution.Expressions

set_option autoImplicit false
namespace VLean.K.Nested.Substitution
open CoreSoundness

/-- Name the universe indices by distinct numeric names, preserving the chosen
constant names. In particular, out-of-range parameters stay distinct. -/
def positionalNames (constant : Nat → ConLeche.Name) : Names :=
  ⟨constant, ConLeche.Name.num .anonymous⟩

def parameterNames (n : Nat) : List ConLeche.Name :=
  (List.range' 0 n).map (ConLeche.Name.num .anonymous)

private theorem substGo_positional (constant : Nat → ConLeche.Name) (us : List Level)
    (start i : Nat) :
    ConLeche.Level.subst.go
      ((List.range' start us.length).map (ConLeche.Name.num .anonymous))
      (us.map (level (positionalNames constant))) (.num .anonymous (start + i)) =
      level (positionalNames constant) ((positionalLookup us i).getD (.param (start + i))) := by
  induction us generalizing start i with
  | nil => simp [ConLeche.Level.subst.go, positionalLookup, level, positionalNames]
  | cons u us ih =>
    cases i with
    | zero => simp [List.range'_succ, ConLeche.Level.subst.go, positionalLookup]
    | succ i =>
      have ne : start ≠ start + (i + 1) := by omega
      simpa [List.range'_succ, ConLeche.Level.subst.go, positionalLookup, ne,
        show start + 1 + i = start + (i + 1) by omega] using ih (start + 1) i

theorem level_subst_positional (constant : Nat → ConLeche.Name) (us : List Level) (u : Level) :
    level (positionalNames constant) (substLevel (positionalLookup us) u) =
      ConLeche.Level.subst (parameterNames us.length) (us.map (level (positionalNames constant)))
        (level (positionalNames constant) u) := by
  induction u with
  | param i =>
    simpa [parameterNames, level, positionalNames, substLevel, ConLeche.Level.subst] using
      (substGo_positional constant us 0 i).symm
  | _ => simp_all [level, substLevel, ConLeche.Level.subst]

theorem level_subst_single (constant : Nat → ConLeche.Name) (p : Nat) (v u : Level) :
    level (positionalNames constant) (substLevel (singleLookup p v) u) =
      ConLeche.Level.subst [ConLeche.Name.num .anonymous p] [level (positionalNames constant) v]
        (level (positionalNames constant) u) := by
  induction u with
  | param i =>
    by_cases h : p = i <;>
      simp [substLevel, singleLookup, h, level, positionalNames, ConLeche.Level.subst,
        ConLeche.Level.subst.go]
  | _ => simp_all [level, substLevel, ConLeche.Level.subst]

theorem levels_subst_positional (constant : Nat → ConLeche.Name) (us vs : List Level) :
    (vs.map (substLevel (positionalLookup us))).map (level (positionalNames constant)) =
      (vs.map (level (positionalNames constant))).map
        (ConLeche.Level.subst (parameterNames us.length) (us.map (level (positionalNames constant)))) := by
  simp [List.map_map, Function.comp_def, level_subst_positional]

theorem expr_subst_positional (constant : Nat → ConLeche.Name) (index : Nat → Nat)
    (us : List Level) (e : VLean.Expr) :
    term (positionalNames constant) index (substExpr (positionalLookup us) e) =
      (term (positionalNames constant) index e).instantiateLevelParams
        (parameterNames us.length) (us.map (level (positionalNames constant))) := by
  induction e <;> simp_all [term, substExpr, ConLeche.Expr.instantiateLevelParams,
    level_subst_positional]

end VLean.K.Nested.Substitution
