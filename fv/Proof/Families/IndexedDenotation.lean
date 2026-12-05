import Proof.Families.IndexedCrest
import Proof.Families.ConstructorIndices
import Proof.Families.ConstructorDenotation
import ConLeche.Model.RecRulesCons

set_option autoImplicit false
namespace VLean.Core.Families
open VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.SetTheory.Tower

variable {V : Type _} [ConLeche.SetTheory V]

private theorem applyResolves {E : ConLeche.Env} (as : List ConLeche.Expr) {h : ConLeche.Expr}
    (head : h.constsResolve E = true) (args : ∀ a ∈ as, a.constsResolve E = true) :
    (h.mkAppN as).constsResolve E = true := by
  induction as generalizing h with
  | nil => exact head
  | cons a as ih =>
    exact ih (h := .app h a) (Bool.and_eq_true_iff.mpr ⟨head,args _ List.mem_cons_self⟩)
      (fun a ha => args _ (List.mem_cons_of_mem _ ha))

private theorem domainsResolve {E : ConLeche.Env} {T p : ConLeche.Expr} {ds : List ConLeche.Expr} {k : Nat}
    (reads : T.stripPis k = some (ds,p)) (resolves : T.constsResolve E = true) :
    ∀ a ∈ ds, a.constsResolve E = true := by
  induction k generalizing T ds with
  | zero => obtain ⟨rfl,_⟩ := Prod.mk.inj (Option.some.inj reads); simp
  | succ k ih =>
    cases T <;> try contradiction
    case forallE a body =>
      obtain ⟨⟨xs,t⟩,h,r⟩ := Option.map_eq_some_iff.mp reads
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj r
      exact List.forall_mem_cons.mpr ⟨(Bool.and_eq_true_iff.mp resolves).1,ih h (Bool.and_eq_true_iff.mp resolves).2⟩

theorem IndexedCrest.references {p : ConLeche.BlockShape} {c j : Nat} {E : ConLeche.Env}
    (o : IndexedCrest p c j) (refs : (blkCtor p c j).1.type.constsResolve E = true) :
    (∀ a ∈ o.fields, a.constsResolve E = true) ∧ (∀ a ∈ blkIdxArgs p c j, a.constsResolve E = true) := by
  have enough := nestCanonCrest_constsResolve refs o.canonical
  refine ⟨domainsResolve o.crest enough,?_⟩
  have tail := constsResolve_piBody (blkCtor p c j).2 enough
  rw [← stripPis_snd_eq_piBody _ o.crest] at tail
  exact (constsResolve_mkAppN _ tail).2

-- Raw leaves at fitting parameters and fields read the datum's indices.
-- The argument order comes from the actual checked constructor, not from
-- a guessed telescope or a chosen set of index values.
theorem IndexedCrest.read {p : ConLeche.BlockShape} {c j : Nat} (o : IndexedCrest p c j)
    (hc : c < p.k) {E : ConLeche.Env} {M M' : ConLeche.Name → List Nat → V}
    (isorts : List (List ConLeche.Level)) (agree : AgreeOff E p.memberNames M M')
    (localLv : (BlockData.ofRun M p isorts).LvLocal)
    (former : ∀ i, i < p.k → M' (p.memberNames.getD i .anonymous) = (BlockData.ofRun M p isorts).formerLeaf i)
    (noFvars : (blkCtor p c j).1.type.hasFvar = false)
    (resolves : (blkCtor p c j).1.type.constsResolve E = true)
    (formed : ∀ φ, WellDenotedTy M' φ ConLeche.σ₀ ConLeche.ρ₀ (blkCtor p c j).1.type)
    (params : ∀ φ, TeleEq (teleS M' φ p.nP (blkCtor p c j).1.type) ((BlockData.ofRun M p isorts).params φ)) :
    let d := BlockData.ofRun M p isorts
    ∀ φ ps, FitsS (d.params φ) ps → ∀ fs,
      FitsS (d.fields φ c j ps (d.toLfp.holes φ ps (d.toLfp.carrier φ ps))) fs →
        FitsS (d.ids c φ ps) (d.resIdx φ c j ps (d.toLfp.holes φ ps (d.toLfp.carrier φ ps)) fs) ∧
        (o.rawIndices.map (eval M' φ ConLeche.σ₀ (pushList (ps ++ fs) ConLeche.ρ₀))) =
          d.resIdx φ c j ps (d.toLfp.holes φ ps (d.toLfp.carrier φ ps)) fs := by
  intro d φ ps fit fs hfs
  obtain ⟨fieldsResolve,indicesResolve⟩ := o.references resolves
  have nameCount : p.memberNames.length = p.k := by simp [ConLeche.BlockShape.memberNames,ConLeche.BlockShape.k]
  have f (i) (hi : i < p.k) : M' (p.memberNames.getD i .anonymous) (p.lps.map φ) =
      d.formerLeaf i (p.lps.map φ) := congrFun (former i hi) _
  obtain ⟨ds,stored⟩ := o.storedResult
  have strip : ((blkCtor p c j).1.type.stripPis (p.nP + (blkCtor p c j).2)).isSome = true := by rw [stored]; rfl
  have crest := o.crest
  have crestSome : ((blkCrest p c j).stripPis (blkCtor p c j).2).isSome = true := by rw [crest]; rfl
  have tail : piBody (blkCtor p c j).2 (blkCrest p c j) =
      ConLeche.Expr.mkAppN (.fvar (p.nP+c) (.sort .zero)) (blkIdxArgs p c j) :=
    (stripPis_snd_eq_piBody _ crest).symm
  have head : (piBody (p.nP + (blkCtor p c j).2) (blkCtor p c j).1.type).getAppFn =
      .const (p.memberNames.getD c .anonymous) (p.lps.map .param) := by
    rw [← stripPis_snd_eq_piBody _ stored,ConLeche.Expr.getAppFn_mkAppN]; rfl
  have crestResolve : (blkCrest p c j).constsResolve E = true := by
    exact stripResolves crest fieldsResolve (applyResolves _ rfl indicesResolve)
  have len : (ps ++ fs).length = p.nP + (blkCtor p c j).2 := by
    rw [List.length_append,fit.length_eq,hfs.length_eq]; rfl
  have plen : ps.length = p.nP := fit.length_eq
  have tak : (ps ++ fs).take p.nP = ps := by rw [← plen]; exact List.take_append_length
  have dr : (ps ++ fs).drop p.nP = fs := by rw [← plen]; exact List.drop_append_length
  have ctorFits := (ofStored_ctorTele agree localLv nameCount f noFvars strip o.canonical crestSome
    crestResolve o.clear (params φ) (ps ++ fs) len).mpr (by rw [tak,dr]; exact ⟨fit,hfs⟩)
  rw [len] at ctorFits
  have indicesFit := constructorIndexFitAt isorts localLv φ ps fs stored (formed φ) ctorFits
    (former c hc) fit o.indexCount
  have reads := ofStored_resIdx agree localLv nameCount f hc noFvars strip head o.canonical crestSome tail
    o.clear indicesResolve fit hfs
  rw [← piBody_add,← stripPis_snd_eq_piBody _ stored,ConLeche.Expr.getAppArgs_mkAppN,
    show (ConLeche.Expr.const (p.memberNames.getD c .anonymous) (p.lps.map .param)).getAppArgs = [] from rfl,
    List.nil_append,List.drop_left' (by simp [ConLeche.structPsAt]),← pushList_append] at reads
  exact ⟨reads ▸ indicesFit,reads⟩

theorem IndexedCrest.denotation {p : ConLeche.BlockShape} {c j : Nat} (o : IndexedCrest p c j)
    (hc : c < p.k) (hj : j < (blkMem p c).ctors.length)
    {E : ConLeche.Env} {M M' : ConLeche.Name → List Nat → V}
    (isorts : List (List ConLeche.Level)) (agree : AgreeOff E p.memberNames M M')
    (localLv : (BlockData.ofRun M p isorts).LvLocal)
    (former : ∀ i, i < p.k → M' (p.memberNames.getD i .anonymous) = (BlockData.ofRun M p isorts).formerLeaf i)
    (noFvars : (blkCtor p c j).1.type.hasFvar = false)
    (resolves : (blkCtor p c j).1.type.constsResolve E = true)
    (params : ∀ φ, TeleEq (teleS M' φ p.nP (blkCtor p c j).1.type) ((BlockData.ofRun M p isorts).params φ)) :
    let d := BlockData.ofRun M p isorts
    (∀ φ ps, FitsS (d.params φ) ps → ∀ fs,
      FitsS (d.fields φ c j ps (d.toLfp.holes φ ps (d.toLfp.carrier φ ps))) fs →
        FitsS (d.ids c φ ps) (d.resIdx φ c j ps (d.toLfp.holes φ ps (d.toLfp.carrier φ ps)) fs)) →
    (∀ φ ps, FitsS (d.params φ) ps → ∀ i, i < d.k → TeleIn (d.u i φ) (d.ids i φ ps)) →
    (∀ φ ps, FitsS (d.params φ) ps → ∃ A, (d.w φ ≠ 0 → A ∈ˢ (tg (d.w φ) : V)) ∧ d.toLfp.FitAcc φ ps A) →
    (∀ φ ps, FitsS (d.params φ) ps → ∀ i, i < d.k → ∀ l, l < d.nctors i → ∀ fs,
      FitsS (d.fields φ i l ps (d.toLfp.holes φ ps (d.toLfp.carrier φ ps))) fs →
      FitsS (d.ids i φ ps) (d.resIdx φ i l ps (d.toLfp.holes φ ps (d.toLfp.carrier φ ps)) fs)) →
    (∀ φ ps, FitsS (d.params φ) ps → d.w φ ≠ 0 → ∀ X,
      InTupleSpace (d.w φ) d.toLfp.N (d.toLfp.idx φ ps) X → ∀ i, i < d.k → ∀ l, l < d.nctors i →
         TeleIn (d.w φ) (d.fields φ i l ps (d.toLfp.holes φ ps X))) →
    ∀ vals, d.ctorLeaf c j vals ∈ˢ evalS M' (ConLeche.Level.assign p.lps vals) (blkCtor p c j).1.type := by
  intro d fit idx accessible fitAll small vals
  let ψ := ConLeche.Level.assign p.lps vals
  have names : p.memberNames.length = p.k := by simp [ConLeche.BlockShape.memberNames,ConLeche.BlockShape.k]
  obtain ⟨ds,stored⟩ := o.storedResult
  have strip : ((blkCtor p c j).1.type.stripPis (p.nP + (blkCtor p c j).2)).isSome = true := by rw [stored]; rfl
  have crest := o.crest
  have someCrest : ((blkCrest p c j).stripPis (blkCtor p c j).2).isSome = true := by rw [crest]; rfl
  have crestRefs := nestCanonCrest_constsResolve resolves o.canonical
  have r := ofStored_ctorType_eval agree localLv names (ψ := ψ)
    (fun i hi => congrFun (former i hi) _) hc noFvars
    (Rules.stripPis_mono strip (Nat.le_add_right ..)) o.canonical someCrest
    (stripPis_snd_eq_piBody _ crest).symm crestRefs o.clear (o.references resolves).2 (params ψ) (fit ψ)
  rw [r]
  exact ofStored_ctorLeaf_mem hc hj idx accessible fitAll small vals

end VLean.Core.Families
