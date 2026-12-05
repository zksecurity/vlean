import Proof.Families.CandidateCrest

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.SetTheory.Tower

variable {V : Type _} [ConLeche.SetTheory V]

/-- A well-denoted application whose result is a type cannot have used the
proof-point exception for any of its arguments. The actual values therefore
fit the function's telescope. -/
theorem fittedNonpointApplication : ∀ {k : Nat} (T : TeleS V k) {B : List V → V} {f : V}
    {xs : List V}, f ∈ˢ piTele T B → SpineOk f xs → xs.length = k →
    appList f xs ≠ pt → FitsS T xs
  | _, .nil, _, _, [], _, _, _, _ => trivial
  | _, .nil, _, _, _ :: _, _, _, h, _ => Nat.noConfusion h
  | _, .cons _ _, _, _, [], _, _, h, _ => Nat.noConfusion h
  | _, .cons A T, B, f, x :: xs, hf, ⟨step,steps⟩, len, nonpoint => by
    have nf : f ≠ pt := fun eq => nonpoint (eq ▸ appList_pt _)
    change f ∈ˢ piV A (fun x => piTele (T x) (fun ys => B (x :: ys))) at hf
    have xFit := step.mem (mem_piSet_of_mem_piV hf nf)
    refine FitsS_cons.mpr ⟨xFit,?_⟩
    exact fittedNonpointApplication (T x) (app_mem_piV hf xFit) steps (Nat.succ.inj len) nonpoint

/-- At a candidate the index applications of a recursive field really are
at a fitting value spine. This is obtained from the denotation of the
already checked field type after opening and reducing it. -/
theorem candidateTargetFits (d : BlockData V) (c : Nat) (φ : ConLeche.Name → Nat)
    (ps : List V) (X : Nat → V)
    (sized : InTupleSpace (d.w φ) d.toLfp.N (d.toLfp.idx φ ps) X)
    (member : c < d.toLfp.N) (is : List V) (len : is.length = d.nIdx c)
    (spine : SpineOk (d.toLfp.holeVal φ ps X c) is)
    (type : IsTy (appList (d.toLfp.holeVal φ ps X c) is)) :
    FitsS (d.ids c φ ps) is := by
  apply fittedNonpointApplication (d.ids c φ ps) (B := fun _ => univ (d.w φ)) _ spine len type.ne_pt
  unfold LfpDatum.holeVal
  exact lamTele_mem _ (fun indices fit => famSpace_app_univ (sized c member) (ptAt_mkTower_mem fit))
    (fun _ _ => IsTy_univ _)

end VLean.Core.Families
