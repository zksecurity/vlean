import Proof.Families.RecursiveCandidateTelescope
import Proof.Families.RecursiveWalkedTelescope

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness ConLeche.Model ConLeche.Sem ConLeche.SetModel
open ConLeche.SetTheory ConLeche.SetTheory.Tower

variable {V : Type _} [ConLeche.SetTheory V]

/-- Transport a typed walked-telescope equation to the fixed-point
datum's actual constructor fields. This is the read premise of the
recursive accessibility producer. -/
theorem RecursiveOpening.candidateRead {b member ctor Γ params level names}
    (opening : RecursiveOpening b member ctor Γ params level names)
    (injective : Function.Injective names.constant) (numParams : params.length = b.numParams)
    (normal : ConLeche.Expr) (result : ConLeche.Level) (j : Nat) (atCtor : member.ctors[j]? = some ctor)
    (isorts : List (List ConLeche.Level)) {E : ConLeche.Env}
    {M M' : ConLeche.Name → List Nat → V}
    (agree : AgreeOff E [names.constant member.former.index] M M')
    (φ : ConLeche.Name → Nat) (ps : List V) (X : Nat → V) (count : ps.length = b.numParams)
    (read : appList (M' (names.constant member.former.index) ((familyFormals b.numUniverses).map φ)) ps =
      (BlockData.ofRun M (singleBlock b member names normal result) isorts).toLfp.holeVal φ ps X 0)
    (closed : (ctor.toConstant.translate names (familyFormals b.numUniverses)).type.hasFvar = false)
    (refs : (ctor.toConstant.translate names (familyFormals b.numUniverses)).type.constsResolve E = true)
    (Dom : Nat → (Nat → V) → V)
    (normalized : let d := BlockData.ofRun M (singleBlock b member names normal result) isorts
      TeleEq (evalTele M' φ ConLeche.σ₀ ctor.numFields (pushList ps ConLeche.ρ₀)
          (piBody params.length (ctor.toConstant.translate names (familyFormals b.numUniverses)).type))
        (teleOfDom (fun i prior hs => Dom i (blockFrame d.nP d.k ps hs prior))
          (d.toLfp.holes φ ps X) 0 ctor.numFields [])) :
    let d := BlockData.ofRun M (singleBlock b member names normal result) isorts
    TeleEq (d.fields φ 0 j ps (d.toLfp.holes φ ps X))
      (teleOfDom (fun i prior hs => Dom i (blockFrame d.nP d.k ps hs prior))
        (d.toLfp.holes φ ps X) 0 (d.nF 0 j) []) := by
  intro d
  have hit : blkCtor (singleBlock b member names normal result) 0 j =
      (ctor.toConstant.translate names (familyFormals b.numUniverses),ctor.numFields) := by
    simp [singleBlock,blkCtor,blkMem,List.getD_eq_getElem?_getD,List.getElem?_map,atCtor]
  have size : d.nF 0 j = ctor.numFields := congrArg (fun entry => entry.2) hit
  have raw := opening.candidateTelescope injective numParams normal result j atCtor isorts agree
    φ ps X count read closed refs
  dsimp only at raw
  rw [raw,size,← numParams]
  exact normalized

end VLean.Core.Families
