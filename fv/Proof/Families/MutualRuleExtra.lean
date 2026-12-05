import Proof.Families.MutualRuleInputs

set_option autoImplicit false
namespace VLean.TermAdmission
open ConLeche (Name ConstantVal RecRule Level)
open ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.SetTheory.Tower

variable {V : Type _} [ConLeche.SetTheory V] {E F : ConLeche.Env}

/-- The post-recursor laws for constructor `j` of member `c` of a mutual
block. They read the constructor from the same recorded fixed point at Prop
and at nonzero universes. Mutual recursors never have K, so the K witness
is vacuous. -/
theorem mutualRuleExtra (m : EnvModel V E) (D : LfpDatum V) (recorded : D ∈ m.lfpBlocks)
    (types : Nat → ConLeche.Expr) (grade : (Name → Nat) → Nat)
    (calls : (Name → Nat) → List V → Nat → Nat → List V → List (GenIh V))
    (cv : ConstantVal) (c : Nat) (member : c < D.k) (typeAt : types c = cv.type)
    (extended : EnvExtS E F) (wf : ConLeche.EnvWF F)
    {M : Name → List Nat → V} (agree : AgreeOn E m.M M) (own : LfpOwn E D)
    (resolved : cv.type.constsResolve E = true) (levels : cv.type.allLevelParamsDefined cv.levelParams = true)
    {ds : List ConLeche.Expr} (result : cv.type.stripPis (mutualRecursorPrefix D + D.nIdx c + 1) = some (ds,
      .app (ConLeche.Expr.mkAppN (.bvar (mutualRecursorPrefix D + D.nIdx c - (D.nP + c)))
        (ConLeche.structPsAt 1 (D.nIdx c))) (.bvar 0)))
    (split : ∀ ψ, (mutualRecursorFamily m D recorded ψ types (grade ψ) (calls ψ)).Split)
    (φ : Name → Nat) {rl : RecRule} {j : Nat} (ordinal : j < D.nctors c)
    (owner : rl.ctor = D.ctorName c j) (fields : rl.nfields = D.nF c j) (plain : rl.fire = .plain)
    (formals : ∀ q ∈ D.lps, q ∈ cv.levelParams) {isK : Bool} (notK : isK = false)
    (iota : GenIota F M φ cv.name cv (mutualRecursorPrefix D + D.nIdx c) (mutualRecursorPrefix D) rl) :
    RecRuleExtra F M φ cv.name cv (mutualRecursorPrefix D + D.nIdx c) (mutualRecursorPrefix D) isK rl := by
  let G := fun ψ => mutualRecursorFamily m D recorded ψ types (grade ψ) (calls ψ)
  have split' : ∀ ψ, (G ψ).Split := split
  have atCtor := mutualRuleConstructor m D recorded types grade calls c member extended ordinal owner fields
  have nodup := lfpOwn_lps_nodup recorded own member
  have atLevel := mutualRuleLevels m D recorded types grade calls cv c member extended φ ordinal owner plain
    nodup formals
  have count := recRuleLevelsS_plain (env := F) plain
  have spine := mutualRuleSpine m D recorded types grade calls cv c member typeAt agree resolved levels result φ
  have a := (m.lfp_ok D recorded).2.2.2.2.2
  have back := lfpCtorParsBackS_of a.1
  have equiv := genLv_of count atLevel
  have nz := genNZS_of wf split' member spine atCtor
    (fun ψ => (LfpOk.transport m.wf agree (fun n ci hf _ => extended.find n ci hf) (m.lfp_ok D recorded)).2.2.1)
    equiv.2
  apply genRecRuleExtra split' member spine iota _ atCtor nz
  · exact genExtraT_of m agree extended split' member spine nz atCtor count atLevel
      (fun _ => recorded) (fun _ => own.ctorConcl) (fun _ => back) (fun _ => a.2)
  · exact genExtraPS_of m agree extended split' member spine atCtor
      (fun _ => recorded) (fun _ => own.ctorConcl) equiv.1 (fun _ => nodup)
  · exact genExtraU_of m agree extended split' member spine atCtor count atLevel
      (fun _ => recorded) (fun _ => own.ctorConcl) (fun _ => back) (fun _ => a.2)
      (mutualRuleComparedParameters m D recorded types grade calls cv c M φ plain)
  · intro hk
    rw [notK] at hk
    contradiction

end VLean.TermAdmission
