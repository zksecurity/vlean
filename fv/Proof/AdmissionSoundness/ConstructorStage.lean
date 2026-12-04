import Proof.AdmissionSoundness.ParameterizedConstructor
import Proof.AdmissionSoundness.CheckedReferences

set_option autoImplicit false
namespace VLean.AdmissionSoundness
open VLean.Core VLean.CoreSoundness VLean.AdmissionRules
variable {tables : RecursorRows.Declarations}
open ConLeche (Name)
open ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.SetTheory.Tower ConLeche.Model

private theorem constructorFormation {s : Store} {j : Inputs s} {reserved buses} (v : s.Valid j reserved buses)
    {pubs : List Publication} (row : InductiveFamily s j pubs) {k np nf rank : Cell}
    (hit : (⟨1,.free,.ctorData k np nf rank⟩ : Publication) ∈ pubs)
    (src : Core.Environment)
    (checks : ∀ a t q, j.available (.check a t q) → (Ranged q → q.val < rank.val) →
      Checked.Check src tables (s.term a) (s.term t))
    (reds : ∀ a t q, j.available (.red a t q) → (Ranged q → q.val < rank.val) →
      Checked.Red src tables (s.term a) (s.term t)) :
    s.stored .slot k ∧ Typing src tables (s.term (s.slot k).ty) (.sort .zero) False := by
  cases row <;> simp [MemberPublication.outputs] at hit
  case family_ctor =>
    expose_names
    obtain ⟨rfl,rfl,rfl,rfl⟩ := hit
    refine ⟨by apply ‹s.allStored .slot _›; simp,⟨⟨s.term S,s.decodeLevel (s.expr sortId).x,
      checks _ _ _ ‹j.read (.check _ S _)›.1 (fun rq => earlierRank rq ‹Ranged rank› (by assumption)),
      ?_⟩,False.elim⟩⟩
    have view := (v.expressions sortId (by apply ‹s.allStored .expr _›; simp)).1
    simp only [Store.exprView,‹(s.expr sortId).kind = 2›] at view
    rw [← view.2]
    by_cases h : S = sortId
    · exact Or.inl (congrArg s.term h)
    · exact Or.inr (reds _ _ _ (‹S ≠ sortId → j.read _› h).1 (fun rq =>
        earlierRank rq ‹Ranged rank› (‹S ≠ sortId → Lt28 premise1Rank rank› h)))

variable {V : Type _} [ConLeche.SetTheory V]

-- Install the constructors over any modeled prefix containing the former.
-- The formation reads use the source and declaration tables at their rank.
theorem stageFamilyConstructors {s : Store} {j : Inputs s} {reserved buses} {f : FamilyContext}
    (valid : s.Valid j reserved buses) (n : Names)
    {E EF : ConLeche.Env} (m : EnvModel V E) (mF : EnvModel V EF) (agree : AgreeOn E m.M mF.M)
    (p : ConLeche.BlockShape) (isorts : List (List ConLeche.Level))
    (present : 0 < p.k) (parent : Name) (nameEq : p.memberNames.getD 0 .anonymous = parent)
    (off : OffBase EF mF.M) (cover : LfpCover mF [parent])
    (former : ∀ i, i < p.k → mF.M (p.memberNames.getD i .anonymous) = (BlockData.ofRun m.M p isorts).formerLeaf i)
    (localLevels : (BlockData.ofRun m.M p isorts).LvLocal)
    (indexFree : ∀ c, c < p.k → (blkMem p c).nIdx = 0)
    (result : ∀ c, c < p.k → ∀ t, t < (blkMem p c).ctors.length → blkIdxArgs p c t = [])
    (domains : ∀ c, c < p.k → ∀ t, t < (blkMem p c).ctors.length → ∃ ds r,
      (blkCrest p c t).stripPis (blkCtor p c t).2 = some (ds,r) ∧ ∀ a ∈ ds, a.fvarsBelow p.nP)
    (small : ∀ φ ps, FitsS ((BlockData.ofRun m.M p isorts).params φ) ps →
      p.resSort.eval φ ≠ 0 → ∀ c, c < p.k → ∀ t, t < (blkMem p c).ctors.length → ∀ hs,
      TeleIn (p.resSort.eval φ) ((BlockData.ofRun m.M p isorts).fields φ c t ps hs))
    (slot : Fin (blkMem p 0).ctors.length → Cell) (arity : ∀ t, p.lps.length = (s.slot (slot t)).u.val)
    (records : ∀ t, (blkCtor p 0 t.val).1 = (⟨n.constant (slot t).val,p.lps,
      term (declarationNames n p.lps) id (s.term (s.slot (slot t)).ty)⟩ : ConLeche.ConstantVal))
    (fields : ∀ t : Fin (blkMem p 0).ctors.length, SealedFields s j f n p 0 t.val)
    (shape : ∀ t : Fin (blkMem p 0).ctors.length,
      ConLeche.nestCanonCrest p.memberNames (p.lps.map .param) p.nP (blkCtor p 0 t.val).1.type = some (blkCrest p 0 t.val) ∧
      (blkCrest p 0 t.val).nestOcc p.memberNames 0 0 = false ∧
      (∀ a ∈ (fields t).ds, a.constsResolve E = true) ∧
      ∀ φ, TeleEq (teleS mF.M φ p.nP (blkCtor p 0 t.val).1.type) ((BlockData.ofRun m.M p isorts).params φ))
    (rows : ∀ t, ∃ pubs np nf rank src tables, InductiveFamily s j pubs ∧
      (⟨1,.free,.ctorData (slot t) np nf rank⟩ : Publication) ∈ pubs ∧
      CoreSoundness.Recursive.Agreements src tables (declarationNames n p.lps) EF ∧
      (∀ a u q, j.available (.check a u q) → (Ranged q → q.val < rank.val) → Checked.Check src tables (s.term a) (s.term u)) ∧
      (∀ a u q, j.available (.red a u q) → (Ranged q → q.val < rank.val) → Checked.Red src tables (s.term a) (s.term u)))
    (distinct : ((List.finRange (blkMem p 0).ctors.length).map fun t => (blkCtor p 0 t.val).1.name).Nodup)
    (fresh : ∀ t : Fin (blkMem p 0).ctors.length, EF.find? (blkCtor p 0 t.val).1.name = none)
    (ordinary : ∀ t : Fin (blkMem p 0).ctors.length, let nm := (blkCtor p 0 t.val).1.name
      ConLeche.reservedBasisNames.contains nm = false ∧ ConLeche.natOpName nm = false ∧
      ConLeche.litGuardNames.contains nm = false) :
    let ci := fun t : Fin (blkMem p 0).ctors.length => ConLeche.ConstantInfo.ctorInfo
      (blkCtor p 0 t.val).1 p.nP (blkCtor p 0 t.val).2 parent
    let EC : ConLeche.Env := ⟨((List.finRange _).map ci).reverse ++ EF.consts,EF.tables⟩
    ∃ mC : EnvModel V EC, AgreeOn EF mF.M mC.M ∧ mC.lfpBlocks = mF.lfpBlocks ∧
      OffBase EC mC.M ∧ LfpCover mC [parent] ∧
      ∀ t : Fin (blkMem p 0).ctors.length, mC.M (blkCtor p 0 t.val).1.name =
        ctorLeafAt (BlockData.ofRun m.M p isorts) 0 t.val := by
  let ci := fun t : Fin (blkMem p 0).ctors.length => ConLeche.ConstantInfo.ctorInfo
    (blkCtor p 0 t.val).1 p.nP (blkCtor p 0 t.val).2 parent
  let d := BlockData.ofRun m.M p isorts
  let L := fun t : Fin (blkMem p 0).ctors.length => ctorLeafAt d 0 t.val
  have data (t : Fin (blkMem p 0).ctors.length) :
      (ci t).toConstantVal.type.constsResolve EF = true ∧
      (∀ {E' : ConLeche.Env}, ConLeche.EnvWF E' → (ci t).toConstantVal.type.constsResolve E' = true →
        ConLeche.EnvWF (E'.consC (ci t))) ∧ (∀ C, (ctorEntry C (ci t)).isSome = true → C ∈ [parent]) ∧
      ∀ vals : List Nat, vals.length = (ci t).toConstantVal.levelParams.length →
        WellDenotedTy mF.M (ConLeche.Level.assign (ci t).toConstantVal.levelParams vals)
          ConLeche.σ₀ ConLeche.ρ₀ (ci t).toConstantVal.type ∧
        L t vals ∈ˢ evalS mF.M (ConLeche.Level.assign (ci t).toConstantVal.levelParams vals) (ci t).toConstantVal.type := by
    obtain ⟨pubs,np,nf,r,src,tables,row,hit,ag,checks,reds⟩ := rows t
    obtain ⟨stored,typed⟩ := constructorFormation valid row hit src checks reds
    obtain ⟨fv,lb,noFV,bound,levels⟩ := namedTemplateBounds valid stored (.inl rfl) n p.lps (arity t)
    have wd := pointSemantics mF ag typed fv lb False.elim
    obtain ⟨_,_,ck,_⟩ := typed.formation
    have resolves := closedCheckResolves mF ag.environment ck fv
    have dataEq : (ci t).toConstantVal = _ := records t
    have noVar : (blkCtor p 0 t.val).1.type.hasFvar = false := by rw [records]; exact noFV
    obtain ⟨ds,raw⟩ := (fields t).storedResult
    rw [nameEq] at raw
    obtain ⟨canon,clear,domainsHere,par⟩ := shape t
    refine ⟨by rw [dataEq]; exact resolves,?_,?_,?_⟩
    · intro E' wf res
      apply ConLeche.envWF_cons_ctor wf noVar _ res _
        (ConLeche.litShapeAt_of_check (ConLeche.litShapeOk_of_not_lit (ordinary t).2.2))
        ⟨_,ConLeche.piResult_getAppFn_of_stripPis _ raw⟩
      · change (blkCtor p 0 t.val).1.type.allLevelParamsDefined (blkCtor p 0 t.val).1.levelParams = true
        rw [records]; exact levels
      · change (blkCtor p 0 t.val).1.type.looseBVarsBounded 0 = true
        rw [records]; exact bound
    · intro C hC
      exact List.mem_singleton.mpr (ctorEntry_head (c₀ := ci t) rfl raw
        (by rw [ConLeche.Expr.getAppFn_mkAppN]; rfl) hC)
    · intro vals hl
      have leaf := (sealedConstructorType present t.isLt (fields t) canon clear (result 0 present t.val t.isLt)
        noVar isorts (M' := mF.M) (AgreeOn.agreeOff agree) domainsHere localLevels former par indexFree result domains small).1 vals
      rw [dataEq] at hl ⊢
      rw [records] at leaf
      refine ⟨(wd _).1,?_⟩
      change ctorLeafAt d 0 t.val vals ∈ˢ _
      simpa only [ctorLeafAt,show d.lps = p.lps from rfl,hl,ite_true] using leaf
  have loop := consCtors ci L (envB := EF) mF.M (fun t => ⟨_,_,_,_,rfl⟩)
    (fun t => (ordinary t).1) (fun t => (ordinary t).2.1) (fun t => (data t).1) (fun t => (data t).2.2.2)
    (fun t vs h => by
      rw [show (ci t).toConstantVal = _ from records t] at h
      exact ite_eq_right h)
    (fun t => (data t).2.1) [parent] (fun t => (data t).2.2.1) (List.finRange _) EF mF distinct
    (fun t _ => fresh t) (fun _ => id) (fun _ _ => rfl) off cover
  obtain ⟨mC,ag,blocks,base,cov,leaves⟩ := loop
  exact ⟨mC,ag,blocks,base,cov,fun t => leaves t (List.mem_finRange t)⟩

end VLean.AdmissionSoundness
