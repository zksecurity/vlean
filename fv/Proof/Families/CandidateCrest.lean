import Proof.Families.CandidateFormer
import ConLeche.Model.Inductives.BlockOverride

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.SetTheory.Tower
open ConLeche (nestPhs)

variable {V : Type _} [ConLeche.SetTheory V]

/-- At one candidate and one parameter spine, the canonical hole valuation
agrees with the model's read of the corresponding member applications. -/
theorem candidateHoleBack {d : BlockData V} {M : ConLeche.Name → List Nat → V}
    (names : d.names.length = d.k) (φ : ConLeche.Name → Nat) (ps : List V) (X : Nat → V)
    (len : ps.length = d.nP)
    (read : ∀ i, i < d.k → appList (M (d.names.getD i .anonymous) (d.lps.map φ)) ps =
      d.toLfp.holeVal φ ps X i) :
    let σ := crestVal ps (d.toLfp.holes φ ps X)
    substFvarsVal M φ (d.nP + d.names.length) (d.nP + d.names.length)
      (holeBack d.names (d.lps.map .param) d.nP) σ = σ := by
  intro σ
  funext i
  unfold substFvarsVal
  split
  · next bound =>
    unfold holeBack
    split
    · rfl
    · next atHole =>
      rw [eval_mkAppN_appList,eval_const,nestPhs_map_eval,range_map_crestVal len,BlockData.lv_params,
        read _ (by omega)]
      show _ = crestVal ps (d.toLfp.holes φ ps X) i
      rw [crestVal_ge (by omega),len,LfpDatum.holes_getD (by show i - d.nP < d.k; omega)]
  · congr 1; omega

/-- Constructor field domains computed from the canonical crest are the
ordinary stored domains in any model with the selected candidate values. -/
theorem candidateFieldTelescope {d : BlockData V} {M : ConLeche.Name → List Nat → V}
    (names : d.names.length = d.k) (φ : ConLeche.Name → Nat) (ps : List V) (X : Nat → V)
    (len : ps.length = d.nP)
    (read : ∀ i, i < d.k → appList (M (d.names.getD i .anonymous) (d.lps.map φ)) ps =
      d.toLfp.holeVal φ ps X i)
    {cty A : ConLeche.Expr} {n : Nat}
    (closed : cty.hasFvar = false) (raw : (cty.stripPis (d.nP+n)).isSome = true)
    (canon : ConLeche.nestCanonCrest d.names (d.lps.map .param) d.nP cty = some A)
    (crest : (A.stripPis n).isSome = true) :
    evalTele M φ ConLeche.σ₀ n (pushList ps ConLeche.ρ₀) (piBody d.nP cty) =
      evalTele M φ (crestVal ps (d.toLfp.holes φ ps X)) n ConLeche.ρ₀ A := by
  obtain ⟨A0,h0,rfl⟩ := Option.map_eq_some_iff.mp canon
  have hbf := ConLeche.Expr.not_hasFvar_of_fvarsBelow_zero (Rules.fvarsBelow_piBody d.nP
    (ConLeche.Expr.WScoped.of_not_hasFvar (d := 0) closed).fvarsBelow)
  have args : ∀ a ∈ nestPhs d.nP, a.looseBVarsBounded 0 = true := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    rfl
  rw [← candidateHoleBack names φ ps X len read,
    ← evalTele_substFvars (fun i _ => holeBack_closed _ _ _ i) n ConLeche.ρ₀ crest,
    evalTele_eq_of_erasedEq n ConLeche.ρ₀ (holeBack_erasedEq (us := d.lps.map .param) (Nat.le_refl _) closed h0),
    (evalTele_instPisWith (nestPhs d.nP) n ConLeche.ρ₀ args (by rw [nestPhs_length]; exact raw) h0).2.1,
    nestPhs_map_eval,range_map_crestVal len,nestPhs_length,
    ConLeche.Sem.evalTele_fvar_irrel _ _ n _ hbf]

end VLean.Core.Families
