import Spec.AdmissionSoundness.Declarations
import Proof.AdmissionSoundness.FamilyEntries
import Proof.AdmissionSoundness.FormerArity
import Proof.AdmissionSoundness.RecursorMajor

set_option autoImplicit false
namespace VLean.AdmissionSoundness
open VLean.Core VLean.CoreSoundness VLean.AdmissionRules
open ConLeche (BlockShape ConstantVal Name RecRule)

private theorem MemberOrder.minors {s : Store} {j : Inputs s} {g : FamilyGroupContext}
    {fs : List FamilyContext} {count : Nat} (h : MemberOrder s j g fs count) :
    count = (fs.map (fun f => (s.terms f.ctors).length)).sum := by
  induction h with
  | nil => rfl
  | snoc _ _ ih => simp [ih]

-- A single member starts at ordinal and minor offset zero. All the minor
-- entries of this seal are accounted for by its constructor fold.
theorem singleSealedMember {s : Store} {j : Inputs s} {reserved buses} (v : s.Valid j reserved buses)
    (groups : GroupProviders s j) (ctors : CtorProviders s j)
    {g : FamilyGroupContext} {rec : Cell} {pubs : List Publication}
    (sealRow : Admission s j pubs) (out : (⟨1,.free,.familyGroup g rec⟩ : Publication) ∈ pubs)
    (one : (s.terms g.block).length = 1) :
    ∃ f, MemberPosition s j g 0 0 f ∧ (s.terms g.minors).length = (s.terms f.ctors).length ∧
      (s.terms f.pre).length = (s.terms f.params).length + 1 + (s.terms f.ctors).length ∧
      (rec = 0 → ∀ i < (s.terms f.ctors).length, ∃ c : CtorPosition s j f i, c.SealedPlain) := by
  have motives : (s.terms g.motives).length = (s.terms g.block).length := by
    cases sealRow <;> simp [MemberPublication.outputs] at out
    case adm_family_block =>
      expose_names
      obtain ⟨rfl,_⟩ := out
      rw [‹g = _›]
      have arr (a) (ha : a ∈ [block,recEntries,params,motives,minors,pre,prefixWithMotives]) :=
        (v.exprArrays a (‹s.allStored .exprArray _› _ ha)).2.1
      exact (arr motives (by simp)).symm.trans
        ((congrArg Fin.val ‹(s.exprArray motives).len = (s.exprArray block).len›).trans (arr block (by simp)))
  obtain ⟨_,_,_,pre,_⟩ := sealedPositions v groups ctors sealRow out
  have chooseOrder : ∃ fs, fs.length = (s.terms g.block).length ∧ MemberOrder s j g fs (s.terms g.minors).length ∧
      (rec = 0 → ∀ f ∈ fs, ∀ i < (s.terms f.ctors).length, ∃ c : CtorPosition s j f i, c.SealedPlain) := by
    by_cases zero : rec = 0
    · obtain ⟨fs,len,order,plain⟩ := sealedPlainPositions v groups ctors sealRow (zero ▸ out)
      exact ⟨fs,len,order,fun _ => plain⟩
    · obtain ⟨fs,len,order,_⟩ := sealedPositions v groups ctors sealRow out
      exact ⟨fs,len,order,fun h => (zero h).elim⟩
  obtain ⟨fs,count,order,plain⟩ := chooseOrder
  have len := count.trans one
  generalize total : (s.terms g.minors).length = m at order ⊢
  cases order with
  | nil => contradiction
  | @snoc fs o f earlier pos =>
    have zero : fs = [] := List.length_eq_zero_iff.mp (by simpa using len)
    subst fs
    obtain rfl : o = 0 := earlier.minors
    obtain ⟨_,_,params,_,prefixEq,_,_⟩ := pos.groupArrays
    refine ⟨f,pos,by simp,?_,fun h => plain h f (by simp)⟩
    rw [prefixEq,pre,List.length_append,List.length_append,motives,one,← params,total,Nat.zero_add]

def familyFormer (s : Store) (n : Names) (f : FamilyContext) : ConstantVal :=
  ⟨n.constant f.ind.val,formals s f.ind,term (declarationNames n (formals s f.ind)) id (s.term (s.slot f.ind).ty)⟩

def familyRecFormals (s : Store) (f : FamilyContext) : List Name :=
  if f.large = 1 then (Name.str .anonymous "motive") :: formals s f.ind else formals s f.ind

def familyRecType (s : Store) (n : Names) (f : FamilyContext) : ConLeche.Expr :=
  term (declarationNames n (familyRecFormals s f)) id (s.term (s.slot f.recursor).ty)

def familyCtors {s : Store} {j : Inputs s} {f : FamilyContext} (n : Names)
    (row : (i : Fin (s.terms f.ctors).length) → CtorPosition s j f i.val) : List (Name × ConLeche.Expr × Nat) :=
  List.ofFn fun i => let c := row i
    (n.constant c.slot.val,term (declarationNames n (formals s f.ind)) id (s.term (s.slot c.slot).ty),
      (s.exprArray c.fields).len.val)

def familyRules {s : Store} {j : Inputs s} {f : FamilyContext} (n : Names)
    (row : (i : Fin (s.terms f.ctors).length) → CtorPosition s j f i.val) : List RecRule :=
  List.ofFn fun i => (row i).recRule n (familyRecFormals s f)

-- Read the K flag from the same admission row as the former and recursor.
-- Its one-bit multiplicity controls whether RecK is available.
private theorem familyK {s : Store} {j : Inputs s} {ps : List Publication} {f : FamilyContext}
    (row : Admission s j ps) (pub : (⟨1,.free,.familyContext f⟩ : Publication) ∈ ps) :
    ∃ k : Cell, (⟨k,.free,.recK f.recursor (s.exprArray f.params).len f.rank⟩ : Publication) ∈ ps := by
  cases row <;> simp [MemberPublication.outputs] at pub
  case adm_family =>
    expose_names
    subst f
    refine ⟨hasK,?_⟩
    simp [‹family = _›]

-- The recursor level formals put the elimination universe first when large.
-- Its major, the constructor types, field counts and rule bodies come from
-- the chosen member of the sealed block. No checker run is an input.

theorem assembleSingleFamily {s : Store} {j : Inputs s} {reserved buses} (v : s.Valid j reserved buses)
    (groups : GroupProviders s j) (ctors : CtorProviders s j)
    (decode : ∀ a xs d k b, j.abs a xs d k b → Abs a xs d k b)
    {g : FamilyGroupContext} {rec : Cell} {ps : List Publication}
    (sealRow : Admission s j ps) (out : (⟨1,.free,.familyGroup g rec⟩ : Publication) ∈ ps)
    (one : (s.terms g.block).length = 1) (n : Names)
    (opens : FormerOpenRows s j) (inst : ∀ e xs k out, j.inst e xs k out → Inst e xs k out)
    (universes : ∀ e us out, j.linst e us out → LInst e us out)
    (reds : ∀ e t q, j.available (.red e t q) → ∃ env tables, Checked.Red env tables (s.term e) (s.term t)) :
    ∃ (f : FamilyContext) (rows : (i : Fin (s.terms f.ctors).length) → CtorPosition s j f i.val)
      (pubs : List Publication) (k : Cell) (p : BlockShape),
      MemberPosition s j g 0 0 f ∧ Admission s j pubs ∧ (⟨1,.free,.familyContext f⟩ : Publication) ∈ pubs ∧
      (⟨k,.free,.recK f.recursor (s.exprArray f.params).len f.rank⟩ : Publication) ∈ pubs ∧
      (rec = 0 → ∀ i, (rows i).SealedPlain) ∧
      let F := familyFormer s n f
      let cs := familyCtors n rows
      let rs := familyRules n rows
      let np := (s.terms f.params).length
      let rp := (s.terms f.pre).length
      let mi := rp + f.indexCount.val
      ConLeche.readBlock np (oneMemberRecords F np cs (familyRecFormals s f) (familyRecType s n f) mi rp (k == 1) rs) =
        .ok p ∧ p.nP = np ∧ p.members = [⟨F,F,f.indexCount.val,cs.map (fun (nm,t,nf) => (⟨nm,F.levelParams,t⟩,nf))⟩] ∧
        p.recs = [⟨⟨F.name.str "rec",familyRecFormals s f,familyRecType s n f⟩,rp,mi,0,rs,k == 1⟩] := by
  obtain ⟨f,pos,_,len,plain⟩ := singleSealedMember v groups ctors sealRow out one
  obtain ⟨pubs,adm,ctx⟩ := pos.memberRow
  obtain ⟨k,hk⟩ := familyK adm ctx
  have choices (i : Fin (s.terms f.ctors).length) : ∃ c : CtorPosition s j f i.val, rec = 0 → c.SealedPlain := by
    by_cases h : rec = 0
    · obtain ⟨c,hc⟩ := plain h i i.isLt; exact ⟨c,fun _ => hc⟩
    · exact ⟨Classical.choice (pos.constructors i i.isLt),fun q => (h q).elim⟩
  let rows (i : Fin (s.terms f.ctors).length) := (choices i).choose
  let n' := declarationNames n (familyRecFormals s f)
  obtain ⟨_,_,_,_,_,major⟩ := publishedRecursorMajor v decode adm ctx n'
  let F := familyFormer s n f
  obtain ⟨p,h⟩ := readOneFromMajor F (s.terms f.params).length f.indexCount.val (familyCtors n rows)
    (familyRecFormals s f) (familyRecType s n f) (s.terms f.pre).length (k == 1) (familyRules n rows)
    major (by simpa [familyCtors] using len) (fun _ _ h => publishedFormerArity v opens inst universes reds adm ctx _ h)
  exact ⟨f,rows,pubs,k,p,pos,adm,ctx,hk,fun z i => (choices i).choose_spec z,h⟩

end VLean.AdmissionSoundness
