import Proof.Families.Record
import Proof.AdmissionSoundness.SealedCarrier
import Proof.AdmissionSoundness.ConstructorStage

set_option autoImplicit false
namespace VLean.AdmissionSoundness
open ConLeche (Name)
open ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.SetTheory.Tower

variable {V : Type _} [ConLeche.SetTheory V]

-- The hypotheses describe stored syntax and the leaves installed at the
-- previous two stages. The fixed-point record and its ownership are built
-- here, including the read-back law for each stored constructor.
theorem recordPlainFamily {s msgs f namesMap} {env envC : ConLeche.Env} (m : EnvModel V env) (mC : EnvModel V envC)
    (agree : AgreeOn env m.M mC.M) (p : ConLeche.BlockShape) (isorts : List (List ConLeche.Level))
    (ms : ConLeche.MemberShape) (one : p.members = [ms])
    (indices : ms.nIdx = 0) (formals : ms.cvT.levelParams = p.lps) (nd : p.lps.Nodup)
    (u : ConLeche.Level) (params : List ConLeche.Expr)
    (formerType : ms.cvT.type.stripPis (p.nP + ms.nIdx) = some (params,.sort u))
    (formationScope : ms.cvT.type.constsResolve env = true)
    (levelEq : ∀ φ, u.eval φ = p.resSort.eval φ)
    (caps : ConLeche.IndCaps) (capsTele : caps.nparams = p.nP ∧ caps.nIdx = 0)
    (capsAll : caps.all = [ms.cvT.name]) (capsCtors : caps.ctors = ms.ctors.map (·.1.name))
    (distinct : (ms.ctors.map (·.1.name)).Nodup)
    (found : envC.find? ms.cvT.name = some (.indInfo ms.cvT caps))
    (ctors : ∀ j, j < ms.ctors.length → let ct := blkCtor p 0 j
      envC.find? ct.1.name = some (.ctorInfo ct.1 p.nP ct.2 ms.cvT.name) ∧ ct.1.levelParams = p.lps ∧
      (∀ ψ, TeleEq (teleS mC.M ψ p.nP ct.1.type) ((BlockData.ofRun m.M p isorts).params ψ)) ∧
      ConLeche.nestCanonCrest p.memberNames (p.lps.map .param) p.nP ct.1.type = some (blkCrest p 0 j) ∧
      (blkCrest p 0 j).nestOcc p.memberNames 0 0 = false ∧ blkIdxArgs p 0 j = [] ∧
      ∃ (field : SealedFields s msgs f namesMap p 0 j), ∀ a ∈ field.ds, a.constsResolve env = true)
    (formerLeaf : mC.M ms.cvT.name = (BlockData.ofRun m.M p isorts).formerLeaf 0)
    (ctorLeaves : ∀ j, j < ms.ctors.length →
      mC.M (blkCtor p 0 j).1.name = ctorLeafAt (BlockData.ofRun m.M p isorts) 0 j)
    (small : ∀ (φ : Name → Nat) (ps : List V), FitsS ((BlockData.ofRun m.M p isorts).params φ) ps →
      p.resSort.eval φ ≠ 0 → ∀ j, j < ms.ctors.length → ∀ hs,
      TeleIn (p.resSort.eval φ) ((BlockData.ofRun m.M p isorts).fields φ 0 j ps hs))
    (cover : LfpCover mC [ms.cvT.name]) :
    let d := BlockData.ofRun m.M p isorts
    ∃ m' : EnvModel V envC, m'.M = mC.M ∧ m'.lfpBlocks = d.toLfp :: mC.lfpBlocks ∧
      LfpCover m' [] := by
  apply recordSingleFamily m mC p isorts ms one indices nd u params formerType
    ms.cvT formals (fun _ => rfl) (fun _ => (eval_congr_M agree ConLeche.ρ₀ formationScope).symm)
    (formals ▸ (mC.wf.consts _ (List.mem_of_find?_eq_some found)).2.1)
    env (AgreeOn.agreeOff agree) levelEq caps capsTele capsAll capsCtors distinct found _ formerLeaf ctorLeaves small cover
  intro j hj
  obtain ⟨hit,lp,par,canon,absent,idx,field,domains⟩ := ctors j hj
  exact ⟨hit,lp,par,canon,absent,idx,⟨field.ds,canon,absent,idx,field.crest,field.domainsBelow,
    ⟨field.B,_,field.openParams,field.raw⟩,field.storedResult⟩,
    domains⟩

end VLean.AdmissionSoundness
