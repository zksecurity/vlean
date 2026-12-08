import Proof.Families.DirectRecursiveFixedPoint
import Proof.Families.ConstructorDenotation

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.SetTheory.Tower

variable {V : Type _} [ConLeche.SetTheory V]

/-- At the installed carrier, both the raw constructor telescope and the
canonical crest read the same fields, including the recursive fibre. -/
theorem directRecursiveValues {b : Block} {member : Member} (n : Names) (l : Level)
    (np : b.numParams = 0) (ni : member.numIndices = 0)
    {EF : ConLeche.Env} (M₀ MF : ConLeche.Name → List Nat → V)
    (flags : Nat → Bool)
    (rows : ∀ j : Fin member.ctors.length, DirectRecursiveRow (directBlock b member n l) j EF M₀ MF (flags j))
    (off : AgreeOff EF (directBlock b member n l).memberNames M₀ MF)
    (localLv : (BlockData.ofRun M₀ (directBlock b member n l) [[]]).LvLocal)
    (former : MF (n.constant member.former.index) = (BlockData.ofRun M₀ (directBlock b member n l) [[]]).formerLeaf 0)
    (j : Fin member.ctors.length) :
    let p := directBlock b member n l
    let d := BlockData.ofRun M₀ p [[]]
    let ct := blkCtor p 0 j
    SingleConstructorTyping p j EF MF d ∧
    ∀ φ ys, ys.length = p.nP + ct.2 →
      (FitsS (teleS MF φ ys.length ct.1.type) ys ↔ FitsS (d.params φ) (ys.take p.nP) ∧
        FitsS (d.fields φ 0 j (ys.take p.nP) (d.toLfp.holes φ (ys.take p.nP)
          (d.toLfp.carrier φ (ys.take p.nP)))) (ys.drop p.nP)) := by
  intro p d ct
  let row := rows j
  have one : p.k = 1 := rfl
  have nP : p.nP = 0 := np
  have names : p.memberNames.length = p.k := rfl
  have hc : 0 < p.k := by rw [one]; decide
  have hj : j.val < (blkMem p 0).ctors.length := by
    change j.val < (member.ctors.map _).length
    simpa using j.isLt
  have f (i : Nat) (hi : i < p.k) : MF (p.memberNames.getD i .anonymous) = d.formerLeaf i := by
    have e : i = 0 := by omega
    subst i
    exact former
  obtain ⟨ds,raw⟩ := row.stored
  obtain ⟨cds,crest⟩ := row.shape
  have rawSome : (ct.1.type.stripPis (p.nP + ct.2)).isSome = true := by rw [raw]; rfl
  have crestSome : ((blkCrest p 0 j).stripPis ct.2).isSome = true := by rw [crest]; rfl
  have crestRefs := nestCanonCrest_constsResolve row.refs row.crest
  have tail : piBody ct.2 (blkCrest p 0 j) =
      ConLeche.Expr.mkAppN (.fvar (p.nP + 0) (.sort .zero)) (blkIdxArgs p 0 j) := by
    rw [← stripPis_snd_eq_piBody _ crest,row.res,nP]; rfl
  have par (φ : ConLeche.Name → Nat) : TeleEq (teleS MF φ p.nP ct.1.type) (d.params φ) := by
    suffices ∀ (k : Nat) (A B : TeleS V k), k = 0 → TeleEq A B from this _ _ _ nP
    intro k A B h
    subst k
    rw [TeleS.eq_nil A,TeleS.eq_nil B]
    exact TeleEq.refl _
  obtain ⟨indexOK,accessible,resultFit,small⟩ := directFixedPointInputs n l np ni M₀ MF flags rows
  refine ⟨⟨row.noVar,row.levels,row.lbr,row.refs,row.typed,?_,ds,[],raw⟩,?_⟩
  · intro vals
    rw [ofStored_ctorType_eval (env₀ := EF) (M := MF) off localLv names
      (fun i hi => congrFun (f i hi) _) hc row.noVar
      (ConLeche.Model.Rules.stripPis_mono rawSome (Nat.le_add_right ..)) row.crest
      crestSome tail crestRefs row.clear (by rw [row.res]; simp)
      (par _) (fun ps hp fs _ => resultFit _ ps hp 0 hc j hj _ fs)]
    exact ofStored_ctorLeaf_mem hc hj indexOK accessible
      (fun ψ ps hp c h j h' fs _ => resultFit ψ ps hp c h j h' _ fs) small vals
  · intro φ ys len
    exact ofStored_ctorTele (c := 0) (j := j) (env₀ := EF) (M := MF) off localLv names
      (fun i hi => congrFun (f i hi) _) row.noVar rawSome row.crest crestSome crestRefs row.clear (par φ) ys len

end VLean.Core.Families
