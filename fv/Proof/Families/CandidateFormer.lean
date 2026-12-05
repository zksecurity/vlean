import Proof.Families.Former

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.SetTheory.Tower

variable {V : Type _} [ConLeche.SetTheory V]

/-- At each parameter spine, a candidate interprets the former by its fibre
over the index tuple. No closure of the candidate is used. -/
noncomputable def candidateFormer (d : BlockData V) (c : Nat)
    (candidate : (ConLeche.Name → Nat) → List V → Nat → V) (vs : List Nat) : V :=
  let φ := ConLeche.Level.assign d.lps vs
  lamTele (d.pars c φ) fun ps => d.toLfp.holeVal φ ps (candidate φ ps) c

theorem candidateFormerMember {d : BlockData V} {c : Nat} (hc : c < d.k)
    (candidate : (ConLeche.Name → Nat) → List V → Nat → V)
    (sized : ∀ φ ps, FitsS (d.pars c φ) ps →
      InTupleSpace (d.w φ) d.toLfp.N (d.toLfp.idx φ ps) (candidate φ ps)) (vs : List Nat) :
    let φ := ConLeche.Level.assign d.lps vs
    candidateFormer d c candidate vs ∈ˢ piTele (d.pars c φ) fun ps =>
      piTele (d.ids c φ ps) fun _ => univ (d.w φ) := by
  intro φ
  unfold candidateFormer LfpDatum.holeVal
  refine lamTele_mem _ (fun ps hp => ?_) (fun ps _ => IsTy_piTele _ fun _ _ => IsTy_univ _)
  refine lamTele_mem _ (fun is hi => ?_) (fun _ _ => IsTy_univ _)
  exact famSpace_app_univ (sized φ ps hp c hc) (ptAt_mkTower_mem hi)

theorem candidateFormerApp {d : BlockData V} {c : Nat}
    (candidate : (ConLeche.Name → Nat) → List V → Nat → V)
    (vs : List Nat) {ps : List V} (fit : FitsS (d.pars c (ConLeche.Level.assign d.lps vs)) ps) :
    let φ := ConLeche.Level.assign d.lps vs
    appList (candidateFormer d c candidate vs) ps = d.toLfp.holeVal φ ps (candidate φ ps) c := by
  exact appList_lamTele _ fit

end VLean.Core.Families
