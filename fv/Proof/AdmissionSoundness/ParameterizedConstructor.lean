import Proof.AdmissionSoundness.SealedCarrier
import ConLeche.Model.Inductives.BlockOverride

set_option autoImplicit false
namespace VLean.AdmissionSoundness
open VLean.AdmissionRules VLean.CoreSoundness
open ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.SetTheory.Tower

theorem stripResolves {env : ConLeche.Env} {k : Nat} {e r : ConLeche.Expr}
    {ds : List ConLeche.Expr} (st : e.stripPis k = some (ds,r))
    (dsOk : ∀ a ∈ ds, a.constsResolve env = true) (rOk : r.constsResolve env = true) :
    e.constsResolve env = true := by
  induction k generalizing e ds with
  | zero =>
    simp [ConLeche.Expr.stripPis] at st
    exact st.2.symm ▸ rOk
  | succ k ih =>
    cases e <;> try contradiction
    case forallE a body =>
      simp only [ConLeche.Expr.stripPis,Option.map_eq_some_iff] at st
      obtain ⟨⟨tail,rest⟩,ht,h⟩ := st
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      exact Bool.and_eq_true_iff.mpr ⟨dsOk _ List.mem_cons_self,
        ih ht (fun x hx => dsOk _ (List.mem_cons_of_mem _ hx))⟩

-- Read the installed constructor's stored type at its actual parameters.
-- The same constructor telescope supplies the structure table's fit law.
theorem sealedConstructorType {s : Store} {j : Inputs s} {f : FamilyContext} {n : Names}
    {p : ConLeche.BlockShape} {c k : Nat} (hc : c < p.k) (hk : k < (blkMem p c).ctors.length)
    (fields : SealedFields s j f n p c k)
    (canonical : ConLeche.nestCanonCrest p.memberNames (p.lps.map .param) p.nP (blkCtor p c k).1.type =
      some (blkCrest p c k))
    (clear : (blkCrest p c k).nestOcc p.memberNames 0 0 = false)
    (emptyIndices : blkIdxArgs p c k = [])
    (noFvars : (blkCtor p c k).1.type.hasFvar = false)
    {V : Type _} [ConLeche.SetTheory V] {E : ConLeche.Env} {M M' : ConLeche.Name → List Nat → V}
    (isorts : List (List ConLeche.Level)) (agree : AgreeOff E p.memberNames M M')
    (resolves : ∀ a ∈ fields.ds, a.constsResolve E = true)
    (lvLocal : (BlockData.ofRun M p isorts).LvLocal)
    (former : ∀ i, i < p.k → M' (p.memberNames.getD i .anonymous) = (BlockData.ofRun M p isorts).formerLeaf i)
    (params : ∀ φ, TeleEq (teleS M' φ p.nP (blkCtor p c k).1.type) ((BlockData.ofRun M p isorts).params φ))
    (indexFree : ∀ i, i < p.k → (blkMem p i).nIdx = 0)
    (result : ∀ i, i < p.k → ∀ k, k < (blkMem p i).ctors.length → blkIdxArgs p i k = [])
    (domains : ∀ i, i < p.k → ∀ k, k < (blkMem p i).ctors.length → ∃ ds r,
      (blkCrest p i k).stripPis (blkCtor p i k).2 = some (ds,r) ∧ ∀ a ∈ ds, a.fvarsBelow p.nP)
    (small : ∀ φ ps, FitsS ((BlockData.ofRun M p isorts).params φ) ps →
      p.resSort.eval φ ≠ 0 → ∀ i, i < p.k → ∀ k, k < (blkMem p i).ctors.length → ∀ hs,
      TeleIn (p.resSort.eval φ) ((BlockData.ofRun M p isorts).fields φ i k ps hs)) :
    let d := BlockData.ofRun M p isorts
    (∀ vals, d.ctorLeaf c k vals ∈ˢ evalS M' (ConLeche.Level.assign p.lps vals) (blkCtor p c k).1.type) ∧
    ∀ φ ys, ys.length = p.nP + (blkCtor p c k).2 →
      (FitsS (teleS M' φ ys.length (blkCtor p c k).1.type) ys ↔
        FitsS (d.params φ) (ys.take p.nP) ∧
        FitsS (d.fields φ c k (ys.take p.nP)
          (d.toLfp.holes φ (ys.take p.nP) (d.toLfp.carrier φ (ys.take p.nP)))) (ys.drop p.nP)) := by
  let d := BlockData.ofRun M p isorts
  have nameCount : p.memberNames.length = p.k := by simp [ConLeche.BlockShape.memberNames,ConLeche.BlockShape.k]
  obtain ⟨ds,stored⟩ := fields.storedResult
  have strip : ((blkCtor p c k).1.type.stripPis (p.nP + (blkCtor p c k).2)).isSome := by rw [stored]; rfl
  have crest := fields.crest
  have crestStored : (blkCrest p c k).constsResolve E = true :=
    stripResolves crest resolves rfl
  have tail : piBody (blkCtor p c k).2 (blkCrest p c k) =
      ConLeche.Expr.mkAppN (.fvar (p.nP+c) (.sort .zero)) (blkIdxArgs p c k) := by
    rw [← stripPis_snd_eq_piBody _ crest,emptyIndices]; rfl
  have fit := nonrecursiveFitAcc M p isorts indexFree result domains
  constructor
  · intro vals
    let ψ := ConLeche.Level.assign p.lps vals
    have read := ofStored_ctorType_eval (env₀ := E) (M := M') agree lvLocal nameCount
      (ψ := ψ) (fun i hi => by rw [former i hi]; rfl) hc noFvars
      (ConLeche.Model.Rules.stripPis_mono strip (Nat.le_add_right ..)) canonical
      (by rw [crest]; rfl) tail crestStored clear (by rw [emptyIndices]; simp)
      (params ψ) (fun ps hp fs _ => (fit ψ ps hp).2.2 c hc k hk _ fs)
    rw [read]
    have noIndices (ps hs fs : List V) : d.resIdx ψ c k ps hs fs = [] := by
      change (blkIdxArgs p c k).map _ = _
      rw [emptyIndices]; rfl
    change d.ctorLeaf c k vals ∈ˢ piTele (d.params ψ) fun ps =>
      let hs := d.toLfp.holes ψ ps (d.toLfp.carrier ψ ps)
      piTele (d.fields ψ c k ps hs) fun fs =>
        app (d.toLfp.carrier ψ ps c) (ptAt (d.u c ψ) (mkTower (d.resIdx ψ c k ps hs fs)))
    simp only [noIndices]
    exact nonrecursiveCtorLeaf M p isorts indexFree result domains small c k hc hk vals
  · intro φ ys len
    exact ofStored_ctorTele (c := c) (j := k) (env₀ := E) (M := M') agree lvLocal nameCount
      (ψ := φ) (fun i hi => by rw [former i hi]; rfl) noFvars strip canonical
      (by rw [crest]; rfl) crestStored clear (params φ) ys len

end VLean.AdmissionSoundness
