import Proof.Families.RecursiveCrest
import ConLeche.Model.Inductives.BlockEvalKit

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory

/-- Parameter opening of a closed constructor introduces only parameter
locals. Its result indices therefore do not read a member-hole slot. -/
theorem RecursiveOpening.resultIndicesScope {b member ctor Γ params level names}
    (opening : RecursiveOpening b member ctor Γ params level names)
    (closed : (ctor.toConstant.translate names (familyFormals b.numUniverses)).type.hasFvar = false) :
    ∀ index ∈ opening.resultIndices, index.fvarsBelow params.length := by
  have scope := (wscoped_instPisWith_phs closed opening.opens).fvarsBelow
  have endpoint := ConLeche.Model.Rules.fvarsBelow_piBody ctor.numFields scope
  rw [← stripPis_snd_eq_piBody ctor.numFields opening.head] at endpoint
  intro index member
  apply ConLeche.Expr.fvarsBelow_getAppArgs _ endpoint
  simp only [ConLeche.Expr.getAppArgs_mkAppN,ConLeche.Expr.getAppArgs,List.nil_append]
  exact List.mem_append_right _ member

/-- The result indices recorded by the fixed-point datum are the
constructor's actual parameter-opened result indices. -/
theorem RecursiveOpening.resultReading {b member ctor Γ params level names}
    (opening : RecursiveOpening b member ctor Γ params level names)
    (injective : Function.Injective names.constant) (numParams : params.length = b.numParams)
    (normal : ConLeche.Expr) (result : ConLeche.Level) (j : Nat) (atCtor : member.ctors[j]? = some ctor)
    {V : Type _} [ConLeche.SetTheory V] (M : ConLeche.Name → List Nat → V)
    (isorts : List (List ConLeche.Level)) (φ : ConLeche.Name → Nat) (ps hs fs : List V) :
    (BlockData.ofRun M (singleBlock b member names normal result) isorts).resIdx φ 0 j ps hs fs =
      opening.resultIndices.map (eval M φ (crestVal ps hs) (pushList fs ConLeche.ρ₀)) := by
  let shape := singleBlock b member names normal result
  have hit : blkCtor shape 0 j =
      (ctor.toConstant.translate names (familyFormals b.numUniverses),ctor.numFields) := by
    simp [shape,singleBlock,blkCtor,blkMem,List.getD_eq_getElem?_getD,List.getElem?_map,atCtor]
  obtain ⟨crest,domains,canonical,raw,clear⟩ := opening.canonical injective numParams
  have actual : blkCrest shape 0 j = crest := by
    unfold blkCrest
    rw [hit]
    change (ConLeche.nestCanonCrest [names.constant member.former.index]
      ((familyFormals b.numUniverses).map ConLeche.Level.param) b.numParams
      (ctor.toConstant.translate names (familyFormals b.numUniverses)).type).getD default = crest
    rw [canonical]; rfl
  change (blkIdxArgs shape 0 j).map _ = _
  unfold blkIdxArgs
  rw [hit,actual,← stripPis_snd_eq_piBody ctor.numFields raw]
  simp only [ConLeche.Expr.getAppArgs_mkAppN,ConLeche.Expr.getAppArgs,List.nil_append]

/-- For a fixed constructor field list, result indices are identical at
every pair of candidate hole lists. No fitting assumption is needed. -/
theorem RecursiveOpening.resultInvariant {b member ctor Γ params level names}
    (opening : RecursiveOpening b member ctor Γ params level names)
    (injective : Function.Injective names.constant) (numParams : params.length = b.numParams)
    (closed : (ctor.toConstant.translate names (familyFormals b.numUniverses)).type.hasFvar = false)
    (normal : ConLeche.Expr) (result : ConLeche.Level) (j : Nat) (atCtor : member.ctors[j]? = some ctor)
    {V : Type _} [ConLeche.SetTheory V] (M : ConLeche.Name → List Nat → V)
    (isorts : List (List ConLeche.Level)) (φ : ConLeche.Name → Nat) (ps hs hs' fs : List V)
    (count : ps.length = params.length) :
    let d := BlockData.ofRun M (singleBlock b member names normal result) isorts
    d.resIdx φ 0 j ps hs fs = d.resIdx φ 0 j ps hs' fs := by
  intro d
  rw [opening.resultReading injective numParams normal result j atCtor M isorts φ ps hs fs,
    opening.resultReading injective numParams normal result j atCtor M isorts φ ps hs' fs]
  apply List.map_congr_left
  intro index member
  exact eval_congr_σ (fun q bound => (crestVal_lt (count.symm ▸ bound)).trans
    (crestVal_lt (count.symm ▸ bound)).symm) _ (opening.resultIndicesScope closed index member)

end VLean.Core.Families
