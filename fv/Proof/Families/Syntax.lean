import Proof.Families.Constructor
import Proof.Families.Crest
import Proof.Families.Carrier

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.AdmissionSoundness ConLeche.Model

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

-- These are the constructor facts used by the fixed-point and read-back laws.
structure ConstructorSyntax (p : ConLeche.BlockShape) (c k : Nat) where
  ds : List ConLeche.Expr
  canonical : ConLeche.nestCanonCrest p.memberNames (p.lps.map .param) p.nP
    (blkCtor p c k).1.type = some (blkCrest p c k)
  clear : (blkCrest p c k).nestOcc p.memberNames 0 0 = false
  indexFree : blkIdxArgs p c k = []
  crest : (blkCrest p c k).stripPis (blkCtor p c k).2 = some
    (ds,ConLeche.Expr.fvar (p.nP+c) (.sort .zero))
  domainsBelow : ∀ a ∈ ds, a.fvarsBelow p.nP
  openedFields : ∃ B endTy, ConLeche.instPisWith (ConLeche.nestPhs p.nP) (blkCtor p c k).1.type = some B ∧
    B.stripPis (blkCtor p c k).2 = some (ds,endTy)
  storedResult : ∃ bs, (blkCtor p c k).1.type.stripPis (p.nP + (blkCtor p c k).2) = some
    (bs,ConLeche.Expr.mkAppN (.const (p.memberNames.getD c .anonymous) (p.lps.map .param))
      (ConLeche.structPsAt (blkCtor p c k).2 p.nP))

theorem PlainMember.constructorSyntax {b : Block} {m : Member} {roles : Roles} {Γ : Context}
    {annotations : Nat → Option Nat}
    (family : PlainMember roles annotations Γ b m) (n : Names) (inj : Function.Injective n.constant)
    (norm : ConLeche.Expr) (result : ConLeche.Level)
    (closed : ∀ c ∈ m.ctors, Closed b.numUniverses c.type) :
    let p := singleBlock b m n norm result
    ∀ j, j < m.ctors.length → Nonempty (ConstructorSyntax p 0 j) := by
  intro p j hj
  let c := m.ctors[j]
  have atCtor : blkCtor p 0 j = (c.toConstant.translate n (familyFormals b.numUniverses),c.numFields) := by
    simp [p,singleBlock,blkCtor,blkMem,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hj,c]
  have members : p.memberNames = [n.constant m.former.index] := rfl
  have lps : p.lps = familyFormals b.numUniverses := rfl
  have nP : p.nP = b.numParams := rfl
  obtain ⟨w,params,pd,minors,md,k,shifted,endTy,erase,np,order,_,_,_,_,_,nm,ne,ctors,_⟩ := family.shape
  have lm : j < minors.length := by omega
  have le : j < erase.length := by omega
  have certified := ctors j c (minors[j]) (erase[j])
    (List.getElem?_eq_getElem hj) (List.getElem?_eq_getElem lm) (List.getElem?_eq_getElem le)
  obtain ⟨B,raw,fs,fd,bs,index,_,op,body,clear,spine,_⟩ :=
    constructorOpening certified (orderedOfLocals order).left n inj (closed c (List.getElem_mem ..))
  rw [np] at op body spine
  have ho : ConLeche.instPisWith (ConLeche.nestPhs p.nP) (blkCtor p 0 j).1.type = some B := by rw [atCtor]; exact op
  have hr : B.stripPis (blkCtor p 0 j).2 = some (raw,ConLeche.Expr.mkAppN
      (.const (p.memberNames.getD 0 .anonymous) (p.lps.map .param)) (ConLeche.nestPhs p.nP ++ [])) := by
    simpa [atCtor,members,lps,List.getD,nP] using body
  rw [← members] at clear
  obtain ⟨canon,cres,absent,idx⟩ := parameterizedPlainCrest (by simp [members]) (c := 0)
    (by simp [members]) j ho hr clear (by simp)
  have noVar : (blkCtor p 0 j).1.type.hasFvar = false := by
    rw [atCtor]
    have noFree (e : Expr) (fv : e.fvb = 0) : (term (declarationNames n (familyFormals b.numUniverses)) id e).hasFvar = false := by
      induction e <;> simp_all [Expr.fvb,term,ConLeche.Expr.hasFvar]
    exact noFree _ (closed c (List.getElem_mem ..)).1
  refine ⟨⟨raw,canon,absent,idx,by simpa [ConLeche.Expr.mkAppN] using cres,
    rawBelow (wscoped_instPisWith_phs noVar ho).fvarsBelow hr,⟨B,_,ho,hr⟩,bs,?_⟩⟩
  simpa [atCtor,lps,members,List.getD,nP] using spine

end VLean.Core.Families
