import Proof.AdmissionSoundness.MemberConstructor
import Proof.AdmissionSoundness.NonrecursiveCarrier

set_option autoImplicit false
namespace VLean.AdmissionSoundness
open VLean.Core VLean.CoreSoundness VLean.AdmissionRules
open ConLeche.Model ConLeche.SetModel ConLeche.SetTheory ConLeche.SetTheory.Tower

private theorem openedBelow {as : List ConLeche.Expr} {T B : ConLeche.Expr} {np : Nat}
    (xs : ∀ a ∈ as, a.fvarsBelow np) (initial : T.fvarsBelow np) (op : ConLeche.instPisWith as T = some B) :
    B.fvarsBelow np := by
  induction as generalizing T with
  | nil => exact Option.some.inj op ▸ initial
  | cons x as ih =>
    cases T <;> try contradiction
    case forallE d b =>
      exact ih (fun a h => xs a (List.mem_cons_of_mem _ h))
        (ConLeche.Expr.fvarsBelow_instantiate1_gen (xs x List.mem_cons_self) 0 initial.2) op

private theorem rawBelow {B endTy : ConLeche.Expr} {ds : List ConLeche.Expr} {nf np : Nat}
    (hb : B.fvarsBelow np) (h : B.stripPis nf = some (ds,endTy)) : ∀ d ∈ ds, d.fvarsBelow np := by
  induction nf generalizing B ds with
  | zero => obtain ⟨rfl,_⟩ := Prod.mk.inj (Option.some.inj h); simp
  | succ nf ih =>
    cases B <;> try contradiction
    case forallE a b =>
      obtain ⟨⟨tail,rest⟩,ht,h⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      intro d hd
      exact (List.mem_cons.mp hd).elim (fun eq => eq ▸ hb.1) (ih hb.2 ht _)

private theorem paramCount {s : Store} {j : Inputs s} {reserved buses} (v : s.Valid j reserved buses)
    {ms : List Publication} {f : FamilyContext} (member : Admission s j ms)
    (context : (⟨1,.free,.familyContext f⟩ : Publication) ∈ ms) :
    (s.exprArray f.params).len.val = (s.terms f.params).length := by
  cases member <;> simp [MemberPublication.outputs] at context
  case adm_family =>
    expose_names
    subst f
    rw [‹family = _›]
    exact (v.exprArrays params (by apply ‹s.allStored .exprArray _›; simp)).2.1

def assembledMember {s : Store} {j : Inputs s} {f : FamilyContext} (n : Names)
    (rows : (i : Fin (s.terms f.ctors).length) → CtorPosition s j f i.val) : ConLeche.MemberShape :=
  let F := familyFormer s n f
  ⟨F,F,f.indexCount.val,(familyCtors n rows).map fun (nm,t,nf) => (⟨nm,F.levelParams,t⟩,nf)⟩

-- For every constructor of the assembled member, the canonical field domains
-- use only parameter variables. This ties the authenticated field-chain flags
-- to the candidate fixed point at all its hole tuples.
theorem sealedCarrierShape {s : Store} {j : Inputs s} {reserved buses} (v : s.Valid j reserved buses)
    (opens : OpenRows s j) (plain : PlainHypsRows s j)
    (inst : ∀ a xs d t, j.inst a xs d t → Inst a xs d t)
    (linst : ∀ a us t, j.linst a us t → LInst a us t)
    {ms : List Publication} {f : FamilyContext} (member : Admission s j ms)
    (ctx : (⟨1,.free,.familyContext f⟩ : Publication) ∈ ms) (hidx : f.indexCount.val = 0)
    (one : (s.terms f.block).length = 1) (n : Names) (names : Function.Injective n.constant)
    (rows : (i : Fin (s.terms f.ctors).length) → CtorPosition s j f i.val) (flags : ∀ i, (rows i).SealedPlain)
    (p : ConLeche.BlockShape) (np : p.nP = (s.terms f.params).length)
    (members : p.members = [assembledMember n rows]) :
    ∀ c, c < p.k → (blkMem p c).nIdx = 0 ∧ ∀ k, k < (blkMem p c).ctors.length →
      ConLeche.nestCanonCrest p.memberNames (p.lps.map .param) p.nP (blkCtor p c k).1.type =
        some (blkCrest p c k) ∧ (blkCrest p c k).nestOcc p.memberNames 0 0 = false ∧
      blkIdxArgs p c k = [] ∧ ∃ ds r, (blkCrest p c k).stripPis (blkCtor p c k).2 = some (ds,r) ∧
        ∀ d ∈ ds, d.fvarsBelow p.nP := by
  intro c hc
  obtain rfl : c = 0 := by simpa [ConLeche.BlockShape.k,members] using hc
  have mem : blkMem p 0 = assembledMember n rows := by simp [blkMem,members,List.getD]
  refine ⟨by rw [mem]; exact hidx,?_⟩
  intro k hk
  let i : Fin (s.terms f.ctors).length := ⟨k,by simpa [mem,assembledMember,familyCtors] using hk⟩
  let row := rows i
  obtain ⟨q,ax,er,nl,spec,rules,out⟩ := (flags i).2
  obtain ⟨B,ds,op,body,clear,_⟩ := publishedPlainConstructor v opens plain inst linst member ctx hidx row.row out row.dataAt n names
  let T := term (declarationNames n (formals s f.ind)) id (s.term (s.slot row.slot).ty)
  have atCtor : blkCtor p 0 k =
      (⟨n.constant row.slot.val,formals s f.ind,T⟩,(s.exprArray row.fields).len.val) := by
    have lt := i.isLt
    change k < (s.terms f.ctors).length at lt
    simp [lt,blkCtor,mem,assembledMember,familyCtors,familyFormer,List.getD_eq_getElem?_getD,List.getElem?_ofFn,i,row,T]
  have atNames : p.memberNames = [n.constant f.ind.val] := by simp [ConLeche.BlockShape.memberNames,members,assembledMember,familyFormer]
  have atLevels : p.lps = formals s f.ind := by simp [ConLeche.BlockShape.lps,members,assembledMember,familyFormer]
  have count := (paramCount v member ctx).trans np.symm
  rw [count] at op body
  rw [singleMemberNames v member ctx one n,← atNames] at clear
  have raw : B.stripPis (blkCtor p 0 k).2 = some (ds,
      ConLeche.Expr.mkAppN (.const (p.memberNames.getD 0 .anonymous) (p.lps.map .param))
        (ConLeche.nestPhs p.nP ++ [])) := by simpa [atCtor,atNames,atLevels,List.getD] using body
  have ho : ConLeche.instPisWith (ConLeche.nestPhs p.nP) (blkCtor p 0 k).1.type = some B := by rw [atCtor]; exact op
  obtain ⟨hcrest,strip,clearAll,idx⟩ := parameterizedPlainCrest (by simp [atNames]) (c := 0)
    (by simp [atNames]) k ho raw clear (by simp)
  refine ⟨hcrest,clearAll,idx,ds,_,strip,rawBelow (openedBelow (as := ConLeche.nestPhs p.nP) ?_ ?_ op) body⟩
  · intro x hx
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
    exact List.mem_range.mp hj
  · have fv := (templateBounds v row.stored (.inl rfl)).1
    have cl (t : Expr) (f : t.fvb = 0) : (term (declarationNames n (formals s row.slot)) id t).hasFvar = false := by
      induction t <;> simp_all [Expr.fvb,term,ConLeche.Expr.hasFvar]
    have same : formals s row.slot = formals s f.ind := by simp [formals,row.universes]
    exact ConLeche.Expr.fvarsBelow_mono (Nat.zero_le _) (fvarsBelow_zero_of_hasFvar (same ▸ cl _ fv))

-- This is the accessibility input to the least-fixed-point constructor
-- membership lemma. Its index and hole-independence facts are consequences
-- of the sealed rows; the parameter valuation can be any fitting one.
theorem sealedCarrierAccess {s : Store} {j : Inputs s} {reserved buses} (v : s.Valid j reserved buses)
    (opens : OpenRows s j) (plain : PlainHypsRows s j)
    (inst : ∀ a xs d t, j.inst a xs d t → Inst a xs d t)
    (linst : ∀ a us t, j.linst a us t → LInst a us t)
    {ms : List Publication} {f : FamilyContext} (member : Admission s j ms)
    (ctx : (⟨1,.free,.familyContext f⟩ : Publication) ∈ ms) (hidx : f.indexCount.val = 0)
    (one : (s.terms f.block).length = 1) (n : Names) (names : Function.Injective n.constant)
    (rows : (i : Fin (s.terms f.ctors).length) → CtorPosition s j f i.val) (flags : ∀ i, (rows i).SealedPlain)
    (p : ConLeche.BlockShape) (np : p.nP = (s.terms f.params).length)
    (members : p.members = [assembledMember n rows])
    {V : Type _} [ConLeche.SetTheory V] (M : ConLeche.Name → List Nat → V)
    (isorts : List (List ConLeche.Level)) (φ : ConLeche.Name → Nat) (ps : List V)
    (fit : FitsS ((BlockData.ofRun M p isorts).params φ) ps) :
    let d := BlockData.ofRun M p isorts
    (∀ c, c < d.k → TeleIn (d.u c φ) (d.ids c φ ps)) ∧ d.toLfp.FitAcc φ ps empty ∧
      ∀ c, c < d.k → ∀ j, j < d.nctors c → ∀ hs fs, FitsS (d.ids c φ ps) (d.resIdx φ c j ps hs fs) := by
  have shape := sealedCarrierShape v opens plain inst linst member ctx hidx one n names rows flags p np members
  exact nonrecursiveFitAcc M p isorts (fun c hc => (shape c hc).1)
    (fun c hc k hk => ((shape c hc).2 k hk).2.2.1) (fun c hc k hk => ((shape c hc).2 k hk).2.2.2) φ ps fit

end VLean.AdmissionSoundness
