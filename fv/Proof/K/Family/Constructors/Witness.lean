import Proof.K.Family.Constructors
import Proof.K.Nested.Normal.Premises

/-! The external readings of the direct constructor loop can hold together
with a unit request on each bus that they interpret. The name reading is
checked against a request that names the recursor. -/

set_option autoImplicit false
namespace VLean.K.Family.Constructors
open Swirl Expressions Core Core.Families

private def zeroLevels (d : Decoders) : Decoders := { d with readLevel := fun _ => .zero }

/-- `FieldReads` holds with a request on each of its three buses. -/
theorem fieldReads_satisfiable (d₀ : Decoders) (ann : Nat → Option Nat) :
    ∃ (traces : List (Option Trace)) (events : List Event) (d : Decoders),
      FieldReads traces events d ann ∧ ((47, [1, 2, 0]), (1 : F)) ∈ events ∧
        ((22, [1, 0, 2, 0, 3]), (1 : F)) ∈ events ∧ ((79, [1, 1]), (1 : F)) ∈ events := by
  refine ⟨[], [((47, [1, 2, 0]), 1), ((22, [1, 0, 2, 0, 3]), 1), ((79, [1, 1]), 1)], zeroLevels d₀,
    ⟨?_, ?_, ?_⟩, by simp, by simp, by simp⟩
  · intro t block _
    rw [Nested.Normal.readExpr_nil]
    exact .occurs_leaf _ _ rfl
  · intro l₁ l₂ rank _
    exact .geq_zero _ _ (.lnorm_atom .zero .zero 0 (.loffset_base _ (by simp)) (.inl rfl))
  · intro t out _
    rw [Nested.Normal.readExpr_nil, Nested.Normal.readExpr_nil]
    exact .keep (.spine_head _ (by simp)) (by intro c us same; cases same)

private def former : List F := [1, 0, 0, 0, 0, 0, 0, 0]
private def recursor : List F := [2, 0, 0, 0, 0, 0, 0, 0]
private def ctor : List F := [3, 0, 0, 0, 0, 0, 0, 0]

private def names (digest : List F) : ConLeche.Name :=
  if digest = former then .str .anonymous "A"
  else if digest = recursor then .str (.str .anonymous "A") "rec"
  else .str (.str .anonymous "A") "mk"

/-- `NameReads` holds for a former, a constructor and a recursor whose name
request occurs. -/
theorem nameReads_satisfiable :
    ∃ (params : Array F) (events : List Event), AppendsRec params events former recursor ∧
      NameReads params events names [former, ctor, recursor] := by
  have message {x out : List F} (sent : AppendsRec #[] [((2, ExportCore.paramDigest #[] 192 ++ former ++
      List.zipWith (· + ·) (ExportCore.paramDigest #[] 193) recursor), 1)] x out) :
      x = former ∧ out = recursor := by
    obtain ⟨xs, outs, sent⟩ := sent
    simp only [List.mem_singleton, Prod.mk.injEq, and_true, true_and] at sent
    obtain ⟨front, result⟩ := List.append_inj sent (by simp [xs, former])
    refine ⟨(List.append_inj front rfl).2, ?_⟩
    have id_ (ys : List F) (len : ys.length = 8) :
        List.zipWith (· + ·) (ExportCore.paramDigest #[] 193) ys = ys := by
      match ys, len with
      | [a, b, e, f, g, h, i, j], _ =>
        simp [ExportCore.paramDigest, List.range_succ, cell]
    rwa [id_ out outs, id_ recursor rfl] at result
  refine ⟨#[], _, ⟨rfl, rfl, List.mem_singleton.mpr rfl⟩, ⟨by decide, ?_⟩⟩
  intro x out sent
  obtain ⟨rfl, rfl⟩ := message sent
  decide

end VLean.K.Family.Constructors
