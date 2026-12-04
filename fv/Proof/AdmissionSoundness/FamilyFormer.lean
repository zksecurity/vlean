import Proof.AdmissionSoundness.CheckedReferences
import Proof.AdmissionSoundness.References
import Proof.AdmissionSoundness.Install
import ConLeche.Model.Inductives.BlockInstall

set_option autoImplicit false
namespace VLean.AdmissionSoundness
open VLean.Core VLean.CoreSoundness VLean.AdmissionRules
variable {tables : RecursorRows.Declarations}
open ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.SetTheory.Tower

-- The publication at first can use only messages from before that rank. The
-- second result is the actual Check on the stored former, used for resolution.
private theorem formerFormation {s : Store} {j : Inputs s} {reserved buses} (v : s.Valid j reserved buses)
    {c b last first : Cell} (row : Admission s j
      [⟨1,.free,.constType c (s.slot c).u (s.slot c).ty first⟩,⟨1,.free,.familyType b c last first⟩])
    (src : Core.Environment)
    (checks : ∀ i t q, j.available (.check i t q) → (Ranged q → q.val < first.val) →
      Checked.Check src tables (s.term i) (s.term t))
    (reds : ∀ i t q, j.available (.red i t q) → (Ranged q → q.val < first.val) →
      Checked.Red src tables (s.term i) (s.term t)) :
    s.stored .slot c ∧ Typing src tables (s.term (s.slot c).ty) (.sort .zero) False := by
  generalize he : ([⟨1,.free,.constType c (s.slot c).u (s.slot c).ty first⟩,
    ⟨1,.free,.familyType b c last first⟩] : List Publication) = pubs at row
  have pub : (⟨1,.free,.familyType b c last first⟩ : Publication) ∈ pubs := by rw [← he]; simp
  clear he
  cases row <;> simp [MemberPublication.outputs] at pub
  case adm_family_type =>
    expose_names
    obtain ⟨rfl,rfl,rfl,rfl⟩ := pub
    refine ⟨by apply ‹s.allStored .slot _›; simp,⟨⟨s.term S,s.decodeLevel (s.expr sortId).x,
      checks _ _ _ ‹j.read (.check _ S _)›.1 (fun rq => earlierRank rq ‹Ranged first› (by assumption)),
      ?_⟩,False.elim⟩⟩
    have view := (v.expressions sortId (by apply ‹s.allStored .expr _›; simp)).1
    simp only [Store.exprView,‹(s.expr sortId).kind = 2›] at view
    rw [← view.2]
    by_cases h : S = sortId
    · exact Or.inl (congrArg s.term h)
    · exact Or.inr (reds _ _ _ (‹S ≠ sortId → j.read _› h).1 (fun rq =>
        earlierRank rq ‹Ranged first› (‹S ≠ sortId → Lt28 premise1Rank first› h)))

-- In the constructor stage the former has its authenticated type at each
-- available staging rank below the consumer, while constValue comes from
-- the point prefix. This includes nested_stage publications for a direct slot.
def formerSource (s : Store) (j : Inputs s) (ks : List Cell) (i : Cell) (cut : Nat) :
    Core.Environment :=
  { source s ks with
    constType := fun c ar t r =>
      (source s ks).constType c ar t r ∨ c = i.val ∧ ar = (s.slot i).u.val ∧
        t = s.term (s.slot i).ty ∧ ∃ q : Cell, r = q.val ∧ q.val < cut ∧
        j.available (.constType i (s.slot i).u (s.slot i).ty q) }

theorem formerAgreement {s : Store} (j : Inputs s) (ks : List Cell) (i : Cell)
    (freshId : i ∉ ks) (caps : ConLeche.IndCaps) (cut : Nat) (n : Names)
    (names : n.constant = slotNames.constant) :
    EnvironmentAgreement (formerSource s j ks i cut) n ((target s ks).consC (.indInfo (cv s i) caps)) := by
  let c := ConLeche.ConstantInfo.indInfo (cv s i) caps
  have fresh : (target s ks).find? c.name = none := by
    change (target s ks).find? (slotNames.constant i.val) = none
    simpa only [recordName] using freshSlot (s := s) freshId
  have base := agrees s ks n names
  constructor
  · intro _ _ _ cls h pos; change 0 = cls at h; omega
  · intro _ _ _ _ h; contradiction
  · intro _ _ _ _ h; contradiction
  · intro _ _ _ h; contradiction
  · rintro _ _ _ _ ⟨h,_⟩; contradiction
  · intro _ _ _ h; contradiction
  · intro x ar r t read
    rcases read with h | ⟨rfl,rfl,rfl,_⟩
    · obtain ⟨ci,found,rest⟩ := base.typeLookup _ _ _ _ h
      exact ⟨ci, ConLeche.Env.find?_cons_of_fresh fresh found,rest⟩
    · refine ⟨c,?_,formalLength s i,formalDistinct s i,?_⟩
      · rw [names]; exact ConLeche.Env.find?_cons_self _ _
      · have d : declarationNames n (formals s i) = declarationNames slotNames (formals s i) := by
          cases n; simp_all [declarationNames,slotNames]
        change template s i (s.slot i).ty = _
        rw [show c.toConstantVal.levelParams = formals s i from rfl,d]; rfl
  · intro x ar r t val ty body classOk
    rcases ty with ht | ⟨rfl,_,_,_⟩
    · obtain ⟨cv',hint,h⟩ := base.definitionLookup _ _ _ _ _ ht body classOk
      exact ⟨cv',hint,ConLeche.Env.find?_cons_of_fresh fresh h⟩
    · obtain ⟨k,mem,eq,_⟩ := body
      exact (freshId (Fin.ext eq ▸ mem)).elim

-- Install the first member at its actual least-fixed-point interpretation.
-- The input shape identifies its telescope and level parameters. At member
-- zero the parameter telescope is the block's by definition, even when the
-- member has indices. Coverage exempts the new name until constructors are
-- installed and the fixed-point datum can be recorded.
theorem stageFamilyFormer {s : Store} {j : Inputs s} {reserved buses}
    (v : s.Valid j reserved buses) {i b last first : Cell} (row : Admission s j
      [⟨1,.free,.constType i (s.slot i).u (s.slot i).ty first⟩,⟨1,.free,.familyType b i last first⟩])
    (source : Core.Environment)
    (checks : ∀ a t q, j.available (.check a t q) → (Ranged q → q.val < first.val) →
      Checked.Check source tables (s.term a) (s.term t))
    (reds : ∀ a t q, j.available (.red a t q) → (Ranged q → q.val < first.val) →
      Checked.Red source tables (s.term a) (s.term t))
    (p : ConLeche.BlockShape) (recursive : Bool) (indexSorts : List (List ConLeche.Level))
    (present : 0 < p.k) (names : Names) (cv : ConLeche.ConstantVal)
    (record : cv = ⟨names.constant i.val,p.lps,term (declarationNames names p.lps) id (s.term (s.slot i).ty)⟩)
    (arity : p.lps.length = (s.slot i).u.val) (declared : (blkMem p 0).declared = cv)
    (ds : List ConLeche.Expr) (u : ConLeche.Level)
    (tele : (blkMem p 0).cvT.type.stripPis (p.nP + (blkMem p 0).nIdx) = some (ds,.sort u))
    (sameLevel : ∀ φ, u.eval φ = p.resSort.eval φ)
    {V : Type _} [ConLeche.SetTheory V] {env : ConLeche.Env} (m : EnvModel V env)
    (formation : ∀ φ, evalS m.M φ cv.type = evalS m.M φ (blkMem p 0).cvT.type)
    (ag : CoreSoundness.Recursive.Agreements source tables (declarationNames names p.lps) env)
    (fresh : env.find? cv.name = none) (ordinary : ConLeche.reservedBasisNames.contains cv.name = false)
    (lit : ConLeche.litGuardNames.contains cv.name = false)
    (op : cv.name ∉ ConLeche.natOpNames) (divmod : cv.name ∉ ConLeche.natDivModNames)
    (off : OffBase env m.M) (cover : LfpCover m []) :
    let caps := ConLeche.blockCapsAt p 0 recursive
    let E := env.consC (.indInfo cv caps)
    ∃ m' : EnvModel V E, AgreeOn env m.M m'.M ∧ OffBase E m'.M ∧
      LfpCover m' [cv.name] ∧ m'.M cv.name = (BlockData.ofRun m.M p indexSorts).formerLeaf 0 ∧
      E.find? cv.name = some (.indInfo cv caps) := by
  obtain ⟨stored,typed⟩ := formerFormation v row source checks reds
  let caps := ConLeche.blockCapsAt p 0 recursive
  let c := ConLeche.ConstantInfo.indInfo cv caps
  change env.find? c.name = none at fresh
  change ConLeche.litGuardNames.contains c.name = false at lit
  obtain ⟨fv,lb,noVar,bounded,defined⟩ := namedTemplateBounds v stored (.inl rfl) names p.lps arity
  obtain ⟨_,_,ck,_⟩ := typed.formation
  have res : cv.type.constsResolve env = true := by
    rw [record]; exact closedCheckResolves m ag.environment ck fv
  have sem := pointSemantics m ag typed fv lb False.elim
  let d := BlockData.ofRun m.M p indexSorts
  let L : List Nat → V := d.formerLeaf 0
  have agree := agreeOn_MWith (M := m.M) L fresh
  have typedLeaf : ConstTy (MWith m.M c.name L) c := by
    apply constTyS_of_rows m fresh res
    intro vs _
    let φ := ConLeche.Level.assign p.lps vs
    refine ⟨by change WellDenotedTy m.M _ _ _ cv.type; rw [record]; exact (sem _).1,?_⟩
    have eq := ofStored_former_eval (V := V) (M₀ := m.M) (names := p.memberNames)
      (lps := p.lps) (k := p.k) (nP := p.nP) (resSort := p.resSort)
      (nIdx := fun j => (blkMem p j).nIdx) (formerTy := fun j => (blkMem p j).cvT.type)
      (u := fun j ψ => idxUniv (restrictLv p.lps ψ) (indexSorts.getD j []))
      (nctors := fun j => (blkMem p j).ctors.length) (ctorName := fun j k => (blkCtor p j k).1.name)
      (nF := fun j k => (blkCtor p j k).2) (crest := blkCrest p) (idxArgs := blkIdxArgs p)
      (mm := 0) (by rw [tele]; rfl) (stripPis_snd_eq_piBody _ tele).symm sameLevel φ
    change L vs ∈ˢ evalS m.M (ConLeche.Level.assign cv.levelParams vs) cv.type
    rw [show cv.levelParams = p.lps by rw [record], formation]
    rw [eq]
    exact BlockData.formerLeaf_mem (d := d) present vs (TeleEq.refl _)
  have nr : ∀ a b d e f, c ≠ .recInfo a b d e f := fun _ _ _ _ _ h => nomatch h
  have nc : ∀ a b d e, c ≠ .ctorInfo a b d e := fun _ _ _ _ h => nomatch h
  have wf : ConLeche.EnvWF (env.consC c) := by
    apply ConLeche.EnvWF.cons (ConLeche.litShapeOk_of_not_lit lit) m.wf _
      _ (.of_not_ctor nc) (.of_not_rec nr)
    · unfold ConLeche.ConstWF
      exact ⟨by rw [show c.toConstantVal = cv from rfl,record]; exact noVar,
        by rw [show c.toConstantVal = cv from rfl,record]; exact defined,
        ConLeche.Expr.constsResolve_mono res,by rw [show c.toConstantVal = cv from rfl,record]; exact bounded,
        (fun _ _ _ h => nomatch h),(fun _ _ _ _ _ h => nomatch h)⟩
    · intro cv' caps' h
      change ConLeche.ConstantInfo.indInfo _ _ = .indInfo cv' caps' at h
      cases h
      change caps.neverZero = true → (ConLeche.formerZ cv).isNever = true
      rw [← declared]
      exact fun yes => (ConLeche.blockCapsAt_neverZero p 0 recursive).symm.trans yes
  obtain ⟨m',hM,hB⟩ := harvestCons m L fresh wf ordinary nr nc typedLeaf
    (Defn.of_not_defn fun _ _ _ h => nomatch h)
    (reduceOpsS_cons_fresh m.laws.reduce_ops fresh agree (Or.inl (fun _ h => nomatch h)))
    (ownedLawsS_fresh m fresh wf op divmod nr) (consTransport.lfp m fresh wf agree)
  have head : m'.M cv.name = L := by rw [hM]; apply MWith_self
  refine ⟨m',by rw [hM]; exact agree,by rw [hM]; exact offBase_MWith off L,?_,head,ConLeche.Env.find?_cons_self _ _⟩
  apply cover.cons fresh hB (fun _ hn => nomatch hn) (fun _ _ _ => Or.inr List.mem_cons_self)
    (fun n hn => Or.inr (List.mem_singleton.mp hn))
  intro _ _ _ _ h
  exact nomatch h

end VLean.AdmissionSoundness
