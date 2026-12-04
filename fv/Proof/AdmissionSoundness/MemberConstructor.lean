import Proof.AdmissionSoundness.FieldOpening
import Proof.AdmissionSoundness.Syntax

set_option autoImplicit false
namespace VLean.AdmissionSoundness
open VLean.Core VLean.CoreSoundness VLean.AdmissionRules

private theorem memberEntry {s : Store} {j : Inputs s} {reserved buses} (v : s.Valid j reserved buses)
    {ps : List Publication} {f : FamilyContext} (member : Admission s j ps)
    (out : (⟨1,.free,.familyContext f⟩ : Publication) ∈ ps) :
    ∃ vs, (s.terms f.block)[f.i.val]? = some (.const f.ind.val vs) := by
  cases member <;> simp [MemberPublication.outputs] at out
  case adm_family =>
    expose_names
    subst f
    rw [‹family = _›]
    have h := (v.expressions indEntry (by apply ‹s.allStored .expr _›; simp)).1
    simp only [Store.exprView,‹(s.expr indEntry).kind = 3›,‹(s.expr indEntry).x = c›] at h
    exact ⟨_,(lookupExpr ‹j.read (.get block i indEntry)›.2).trans (congrArg some h.2.2)⟩

theorem singleMemberNames {s : Store} {j : Inputs s} {reserved buses} (v : s.Valid j reserved buses)
    {ps : List Publication} {f : FamilyContext} (member : Admission s j ps)
    (out : (⟨1,.free,.familyContext f⟩ : Publication) ∈ ps)
    (one : (s.terms f.block).length = 1) (n : Names) :
    memberNames n (s.terms f.block) = [n.constant f.ind.val] := by
  obtain ⟨vs,h⟩ := memberEntry v member out
  cases eq : s.terms f.block with
  | nil => simp_all
  | cons a xs =>
    rw [eq,List.length_cons] at one
    obtain rfl : xs = [] := List.length_eq_zero_iff.mp (by omega)
    rw [eq] at h
    obtain ⟨rfl⟩ := List.mem_singleton.mp (List.mem_of_getElem? h)
    rfl

private theorem namedClosed (n : Names) (e : Expr) (h : e.fvb = 0) : (term n id e).hasFvar = false := by
  induction e <;> simp_all [Expr.fvb,term,ConLeche.Expr.hasFvar]

-- The hypotheses select the actual constructor row in the nonrecursive
-- prefix of the member fold. Read its parameter opening, its closed result
-- at the member's original universe formals, and every raw field domain.
set_option maxHeartbeats 2500000 in
theorem publishedPlainConstructor {s : Store} {j : Inputs s} {reserved buses} (v : s.Valid j reserved buses)
    (opens : OpenRows s j) (plain : PlainHypsRows s j)
    (inst : ∀ a xs d t, j.inst a xs d t → Inst a xs d t)
    (linst : ∀ a us t, j.linst a us t → LInst a us t)
    {ps ms : List Publication} {f : FamilyContext} (member : Admission s j ms)
    (context : (⟨1,.free,.familyContext f⟩ : Publication) ∈ ms) (hidx : f.indexCount.val = 0)
    (row : InductiveFamily s j ps) {q ax er nl : Cell} {spec rules : Digest}
    (chain : (⟨1,.free,.familyChain f q ax 0 er nl spec rules⟩ : Publication) ∈ ps)
    {k np nf rank : Cell} (dataAt : (⟨1,.free,.ctorData k np nf rank⟩ : Publication) ∈ ps)
    (n : Names) (uniqueNames : Function.Injective n.constant) :
    let T := term (declarationNames n (formals s f.ind)) id (s.term (s.slot k).ty)
    let us := (formals s f.ind).map ConLeche.Level.param
    ∃ B raw, ConLeche.instPisWith (ConLeche.nestPhs np.val) T = some B ∧
      B.stripPis nf.val = some (raw,ConLeche.Expr.mkAppN (.const (n.constant f.ind.val) us)
        (ConLeche.nestPhs np.val)) ∧ (∀ d ∈ raw, d.nestOcc (memberNames n (s.terms f.block)) 0 0 = false) ∧
      ∃ fs ds idx erasable r index, j.available (.familyFields f.block fs ds idx f.level erasable r) ∧
        Lt28 r f.rank ∧ Le28 r f.ready ∧
        (s.terms fs).length = nf.val ∧ Function.Injective index ∧
        FieldOpeningAt (declarationNames n (familyRecFormals s f)) index (s.terms f.params) (s.terms fs) (s.terms ds) B := by
  cases row <;> simp [MemberPublication.outputs] at dataAt
  case family_ctor =>
    expose_names
    obtain ⟨rfl,rfl,rfl,rfl⟩ := dataAt
    simp [MemberPublication.outputs] at chain
    obtain ⟨rfl,_,_,rz,_,_,_,_⟩ := chain
    let ns := declarationNames n (familyRecFormals s f)
    let us := (formals s f.ind).map ConLeche.Level.param
    have varEq := (familyUniverseLayout v member context n).2.2
    have resultMember := memberEntry v member context
    have fEq := ‹f = _›
    have fi : f.ind = c := by rw [fEq]
    have fb : f.block = block := by rw [fEq]
    have shift : f.shifted = shifted := by rw [fEq]
    rw [fEq] at resultMember hidx
    dsimp only at resultMember hidx
    have flag : isRec = 0 := by
      rcases ‹IsBit prevRecursive› with h | h <;> rcases ‹IsBit isRec› with k | k <;>
        simp +decide [bitOr,h,k] at rz ⊢
    have hyp := ‹j.read (.familyHyps ..)›.1
    rw [flag] at hyp
    have lp (a : Cell) (h) := (v.exprArrays a (‹s.allStored .exprArray _› _ h)).2.1
    have pc := lp params (by simp)
    have fc := lp fields (by simp)
    have pd := lp paramDomains (by simp)
    rw [‹(s.exprArray paramDomains).len = (s.exprArray params).len›] at pd
    have ord := orderedOfLocals ‹j.read (.localsAfter fullFields 0)›.2
    have psfs := concatList ‹j.read (.concat params fields fullFields)›.2
    rw [psfs] at ord
    dsimp only
    rw [pc,fc]
    have opening := indexFreeOpening ns (s.terms params) (s.terms fields) (s.terms paramDomains) (s.terms domains)
      ord (pc.symm.trans pd) _ (namedClosed (declarationNames n (formals s f.ind)) _ (templateBounds v (i := k) (e := (s.slot k).ty) (by apply ‹s.allStored .slot _›; simp) (.inl rfl)).1)
      (n.constant f.ind.val) us (memberNames n (s.terms f.block))
    suffices h : _ by
      obtain ⟨B,ds,op,body,clear,index,inj,hd⟩ := opening h
      refine ⟨B,ds,op,body,clear,fields,domains,resultIndices,erasable,premise2Rank,index,?_,?_,?_,rfl,inj,?_⟩
      · simpa only [fEq] using ‹j.read (.familyFields ..)›.1
      · simpa only [fEq] using ‹Lt28 premise2Rank rank›
      · simpa only [fEq] using ‹Le28 premise2Rank ready›
      · simpa only [ns,fEq] using hd
    intro index inj
    obtain ⟨op,dom⟩ := rawOpening v opens inst ‹j.read (.openTele kShifted block params 1 fullFields fullDomains result _)›.1 ns index
    have substituted := linst _ _ _ ‹j.read (.lInst (s.slot k).ty shifted kShifted)›.2
    rw [← shift] at substituted
    have raw := atFamilyFormals v member context n index substituted
    rw [psfs,raw] at op dom
    rw [concatList ‹j.read (.concat paramDomains domains fullDomains)›.2] at dom
    obtain ⟨slot,vs,tail,atSlot,count,head,args,_⟩ :=
      recursiveTarget ns uniqueNames index ‹j.read (.indApp result block i shifted params nidx)›.2
    obtain ⟨_,atFormer⟩ := resultMember
    rw [atFormer] at atSlot
    obtain ⟨rfl,rfl⟩ := Expr.const.inj (Option.some.inj atSlot)
    obtain rfl : tail = [] := List.length_eq_zero_iff.mp (count.trans hidx)
    have body := ConLeche.Expr.mkAppN_getApp (term ns index (s.term result))
    rw [head,args,List.append_nil,← shift,varEq] at body
    rw [← body,← fi] at op
    refine ⟨op,dom,?_⟩
    rw [fb]
    exact plainFieldOccurrences v plain hyp ns uniqueNames index

end VLean.AdmissionSoundness
