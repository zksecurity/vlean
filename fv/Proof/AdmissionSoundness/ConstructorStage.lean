import Proof.AdmissionSoundness.NonrecursiveCarrier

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

variable {V : Type _} [ConLeche.SetTheory V]

-- The loop installs the actual constructor slots of member zero. The same
-- bare result and field list identify each stored type at both models.
-- A pending cover exemption stays on the former until the block is sealed.
theorem stageFamilyConstructors {s : Store} {j : Inputs s} {reserved buses}
    (valid : s.Valid j reserved buses) (ks : List Cell) (i : Cell) (caps : ConLeche.IndCaps)
    (m : EnvModel V (target s ks))
    (mF : EnvModel V ((target s ks).consC (.indInfo (cv s i) caps)))
    (agree : AgreeOn (target s ks) m.M mF.M)
    (off : OffBase ((target s ks).consC (.indInfo (cv s i) caps)) mF.M) (cover : LfpCover mF [(cv s i).name]) (iFresh : i ∉ ks)
    (p : ConLeche.BlockShape) (isorts : List (List ConLeche.Level))
    (params : p.nP = 0) (present : 0 < p.k) (nd : p.lps.Nodup)
    (former : mF.M (cv s i).name = (BlockData.ofRun m.M p isorts).formerLeaf 0)
    (indexFree : ∀ c, c < p.k → (blkMem p c).nIdx = 0)
    (result : ∀ c, c < p.k → ∀ t, t < (blkMem p c).ctors.length → blkIdxArgs p c t = [])
    (domains : ∀ c, c < p.k → ∀ t, t < (blkMem p c).ctors.length → ∃ ds r,
      (blkCrest p c t).stripPis (blkCtor p c t).2 = some (ds,r) ∧ ∀ a ∈ ds, a.fvarsBelow p.nP)
    (small : ∀ (φ : Name → Nat) (ps : List V), FitsS ((BlockData.ofRun m.M p isorts).params φ) ps →
      p.resSort.eval φ ≠ 0 → ∀ c, c < p.k → ∀ t, t < (blkMem p c).ctors.length → ∀ hs,
      TeleIn (p.resSort.eval φ) ((BlockData.ofRun m.M p isorts).fields φ c t ps hs))
    (slot : Fin (blkMem p 0).ctors.length → Cell) (formalsEq : ∀ t, formals s (slot t) = p.lps)
    (records : ∀ t : Fin (blkMem p 0).ctors.length, (blkCtor p 0 t.val).1 = cv s (slot t))
    (shape : ∀ t : Fin (blkMem p 0).ctors.length, ∃ ds terminal, (blkCrest p 0 t.val).stripPis (blkCtor p 0 t.val).2 = some (ds,terminal) ∧
      (blkCtor p 0 t.val).1.type.stripPis (blkCtor p 0 t.val).2 =
        some (ds,.const (cv s i).name (p.lps.map .param)) ∧
      ∀ a ∈ ds, a.fvarsBelow 0 ∧ a.constsResolve (target s ks) = true)
    (rows : ∀ t, ∃ pubs nf rank, InductiveFamily s j pubs ∧
      (⟨1,.free,.ctorData (slot t) 0 nf rank⟩ : Publication) ∈ pubs ∧ nf.val = (blkCtor p 0 t.val).2 ∧
      (∀ a u q, j.available (.check a u q) → (Ranged q → q.val < rank.val) →
        Checked.Check (formerSource s j ks i rank.val) RecursorRows.emptyDeclarations (s.term a) (s.term u)) ∧
      (∀ a u q, j.available (.red a u q) → (Ranged q → q.val < rank.val) →
        Checked.Red (formerSource s j ks i rank.val) RecursorRows.emptyDeclarations (s.term a) (s.term u)))
    (distinct : ((List.finRange _).map fun t => (cv s (slot t)).name).Nodup)
    (fresh : ∀ t, (((target s ks).consC (.indInfo (cv s i) caps)).find? (cv s (slot t)).name) = none) :
    let ci := fun t => ConLeche.ConstantInfo.ctorInfo (cv s (slot t)) 0 (blkCtor p 0 t.val).2 (cv s i).name
    let EF := (target s ks).consC (.indInfo (cv s i) caps)
    let EC : ConLeche.Env := ⟨((List.finRange _).map ci).reverse ++ EF.consts,EF.tables⟩
    ∃ mC : EnvModel V EC, AgreeOn EF mF.M mC.M ∧ mC.lfpBlocks = mF.lfpBlocks ∧
      OffBase EC mC.M ∧ LfpCover mC [(cv s i).name] ∧
      ∀ t, mC.M (cv s (slot t)).name = ctorLeafAt (BlockData.ofRun m.M p isorts) 0 t.val := by
  let ci := fun t => ConLeche.ConstantInfo.ctorInfo (cv s (slot t)) 0 (blkCtor p 0 t.val).2 (cv s i).name
  let E := (target s ks).consC (.indInfo (cv s i) caps)
  let d := BlockData.ofRun m.M p isorts
  let L := fun t : Fin (blkMem p 0).ctors.length => ctorLeafAt d 0 t.val
  have data (t : Fin (blkMem p 0).ctors.length) :
      (cv s (slot t)).type.constsResolve E = true ∧
      (∀ {env' : ConLeche.Env}, ConLeche.EnvWF env' → (cv s (slot t)).type.constsResolve env' = true →
        ConLeche.EnvWF (env'.consC (ci t))) ∧
      (∀ C, (ctorEntry C (ci t)).isSome = true → C ∈ [(cv s i).name]) ∧
      ∀ vals : List Nat, vals.length = (ci t).toConstantVal.levelParams.length →
        WellDenotedTy mF.M (ConLeche.Level.assign (ci t).toConstantVal.levelParams vals)
          ConLeche.σ₀ ConLeche.ρ₀ (ci t).toConstantVal.type ∧
        L t vals ∈ˢ eval mF.M (ConLeche.Level.assign (ci t).toConstantVal.levelParams vals)
          ConLeche.σ₀ ConLeche.ρ₀ (ci t).toConstantVal.type := by
    obtain ⟨ds,r,st,raw,cl⟩ := shape t
    rw [records t] at raw
    obtain ⟨pubs,nf,rank,row,hit,_,checks,reds⟩ := rows t
    obtain ⟨stored,typed⟩ := constructorFormation valid row hit _ checks reds
    obtain ⟨fv,lb,noFV,bound,levels⟩ := templateBounds valid stored (.inl rfl)
    have wd := pointSemantics mF
      (emptyAgreement (formerAgreement j ks i iFresh caps rank.val (declarationNames slotNames (formals s (slot t))) rfl)
        (fun _ _ _ _ h => h) (fun _ => rfl))
      typed fv lb False.elim
    have res : (cv s (slot t)).type.constsResolve E = true :=
      stripResolves raw (fun a ha => ConLeche.Expr.constsResolve_mono (cl a ha).2)
        (show (E.find? (cv s i).name).isSome = true by exact congrArg Option.isSome (ConLeche.Env.find?_cons_self (.indInfo (cv s i) caps) (target s ks)))
    have wf : ∀ {env' : ConLeche.Env}, ConLeche.EnvWF env' → (cv s (slot t)).type.constsResolve env' = true →
        ConLeche.EnvWF (env'.consC (ci t)) := by
      intro env' wf' resolves
      exact ConLeche.envWF_cons_ctor wf' noFV levels resolves bound
        (ConLeche.litShapeAt_of_check (ConLeche.litShapeOk_of_not_lit (by rfl)))
        ⟨_,ConLeche.piResult_getAppFn_of_stripPis (args := []) _ raw⟩
    have head : ∀ C, (ctorEntry C (ci t)).isSome = true → C ∈ [(cv s i).name] := by
      intro C hc
      have eq := ctorEntry_head (nPc := 0) (nF := (blkCtor p 0 t.val).2) (by rfl : ci t = .ctorInfo ..)
        (by simpa only [Nat.zero_add] using raw) (by rfl) hc
      exact List.mem_singleton.mpr eq
    have typedLeaf (vals : List Nat) (hl : vals.length = (ci t).toConstantVal.levelParams.length) :
        WellDenotedTy mF.M (ConLeche.Level.assign (ci t).toConstantVal.levelParams vals)
          ConLeche.σ₀ ConLeche.ρ₀ (ci t).toConstantVal.type ∧
        L t vals ∈ˢ eval mF.M (ConLeche.Level.assign (ci t).toConstantVal.levelParams vals)
          ConLeche.σ₀ ConLeche.ρ₀ (ci t).toConstantVal.type := by
      refine ⟨(wd _).1,?_⟩
      change vals.length = (formals s (slot t)).length at hl
      rw [formalsEq] at hl
      have eq := constructorTypeAtFormer agree p isorts 0 t.val params (indexFree 0 present)
        nd former st (records t ▸ raw) cl vals hl
      rw [records t] at eq
      change ctorLeafAt d 0 t.val vals ∈ˢ eval mF.M (ConLeche.Level.assign (formals s (slot t)) vals) ConLeche.σ₀ ConLeche.ρ₀ (cv s (slot t)).type
      rw [formalsEq,eq]
      simpa only [ctorLeafAt,show d.lps = p.lps from rfl,hl,ite_true] using
        nonrecursiveCtorLeaf m.M p isorts indexFree result domains small 0 t.val present t.isLt vals
    exact And.intro res (And.intro (@wf) (And.intro head typedLeaf))
  have loop := consCtors ci L (envB := E) mF.M (fun t => ⟨_,_,_,_,rfl⟩)
    (fun _ => by rfl) (fun _ => by rfl) (fun t => (data t).1) (fun t => (data t).2.2.2)
    (fun t vs h => by
      change vs.length ≠ (formals s (slot t)).length at h
      rw [formalsEq] at h
      exact ite_eq_right h)
    (fun t => (data t).2.1) [(cv s i).name] (fun t => (data t).2.2.1)
    (List.finRange _) E mF distinct (fun t _ => fresh t)
    (fun _ => id) (fun _ _ => rfl) off cover
  obtain ⟨mC,ag,blocks,base,cov,leaves⟩ := loop
  exact ⟨mC,ag,blocks,base,cov,fun t => leaves t (List.mem_finRange t)⟩

end VLean.AdmissionSoundness
