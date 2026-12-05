import Spec.Rules.Families

set_option autoImplicit false
namespace VLean.Core.Families
open VLean.CoreSoundness.Checked

-- These unindexed views retain the parametrization of the earlier
-- installer. They are proof-side views of IndexedMember.
-- One entry of the ordered list of constructors. An erasable field of an
-- unindexed family must itself live in Prop.
structure PlainConstructor (annotations : Nat → Option Nat) (ΓF ΓR : Context) (b : Block) (m : Member) (c : Constructor)
    (params pre : List Expr) (motive minor : Expr) (result : Level) (erasable : Bool) : Prop where
  formed : ∃ u, HasSort ΓF c.type u
  shape : ∃ (shifted : Expr) (fields pdoms domains : List Expr) (minorDepth : Nat) (minorType : Expr)
      (sorts : List Level),
    let us := universes b.numUniverses b.large.toNat
    let ctorApp := apps (.const c.index us) (params ++ fields)
    let target := apps (.const m.former.index us) params
    let recHead := Expr.const m.recursor.index (universes (b.numUniverses+b.large.toNat) 0)
    LInst c.type us shifted ∧ Opens annotations ΓF true params.length shifted (params ++ fields) (pdoms ++ domains) target ∧
    pdoms.length = params.length ∧ fields.length = c.numFields ∧ LocalsAfter fields (arrayFvb pre) ∧
    (∀ a ∈ pdoms ++ domains, Occurs a [.const m.former.index []] false) ∧
    domains.length = sorts.length ∧ (∀ (i : Nat) a l, domains[i]? = some a → sorts[i]? = some l →
      HasSort ΓF a l ∧ (Zero result ∨ Leq l result)) ∧
    erasable = sorts.all Level.isZero ∧ minor = .fvar minorDepth minorType ∧
    ClosePi Abs (.app motive ctorApp) fields minorType ∧
    CloseLam Abs (apps minor fields) (pre ++ fields) c.rhs ∧
    ∃ shiftedRhs tail reduct actual expected,
      LInstS c.rhs (universes (b.numUniverses+b.large.toNat) 0) shiftedRhs ∧
      LamTail shiftedRhs (pre ++ fields).length tail ∧ Inst tail (pre ++ fields).reverse 0 reduct ∧
      Infer ΓR.1 ΓR.2 (.app (apps recHead pre) ctorApp) expected ∧
      Infer ΓR.1 ΓR.2 reduct actual ∧ Converts ΓR actual expected

-- Positivity at this level is the plain-field case: there is no recursive
-- occurrence and hence no induction hypothesis or recursive call.
structure PlainMember (roles : Roles) (annotations : Nat → Option Nat) (before : Context) (b : Block) (m : Member) : Prop where
  single : b.members = [m]
  nonrecursive : b.recursive = false
  indexFree : m.numIndices = 0
  formed : ∃ u, HasSort before m.former.type u
  independent : Occurs m.former.type [.const m.former.index []] false
  shape : ∃ (result blockLevel : Level) (params pdoms minors : List Expr) (motiveDepth majorDepth : Nat)
      (shifted terminal : Expr) (erasure : List Bool),
    let us := universes b.numUniverses b.large.toNat
    let majorType := apps (.const m.former.index us) params
    let motive := Expr.fvar motiveDepth (.pi majorType (.sort (if b.large then .param 0 else .zero)))
    let pre := params ++ motive :: minors
    let major := Expr.fvar majorDepth majorType
    let ΓF := withTypes before b roles b.formers
    let ΓR := withTypes before b roles b.entries
    params.length = b.numParams ∧ LocalsAfter (pre ++ [major]) 0 ∧
    LInst m.former.type us shifted ∧ Opens annotations ΓF false 0 shifted params pdoms terminal ∧
    Reduces ΓF terminal (.sort result) ∧
    BlockLevel result blockLevel ∧
    b.large = (positive blockLevel || m.ctors.isEmpty || (m.ctors.length == 1 && erasure.all id)) ∧
    m.isK = (blockLevel.isZero && m.ctors.length == 1 && m.ctors.all (fun c => c.numFields == 0)) ∧
    minors.length = m.ctors.length ∧ erasure.length = m.ctors.length ∧
    (∀ (i : Nat) c x flag, m.ctors[i]? = some c → minors[i]? = some x → erasure[i]? = some flag →
      PlainConstructor annotations ΓF ΓR b m c params pre motive x blockLevel flag) ∧
    ClosePi Abs (.app motive major) (pre ++ [major]) m.recursor.type ∧
    ∃ u, Check ΓR.1 ΓR.2 m.recursor.type (.sort u)

private theorem openingLengths {ann Γ raw shared t xs ds z} (op : Opens ann Γ raw shared t xs ds z) :
    xs.length = ds.length := by
  induction op with
  | nil => rfl
  | pi _ _ _ _ _ _ _ _ _ ih => simp only [List.length_cons,ih]

private theorem openingLbr {ann Γ raw shared t xs ds z} (op : Opens ann Γ raw shared t xs ds z) :
    ∀ x ∈ xs, x.lbr = 0 := by
  induction op with
  | nil => simp
  | pi _ _ _ _ _ _ _ _ _ ih => exact List.forall_mem_cons.mpr ⟨rfl,ih⟩

private theorem appsLbr {head : Expr} {args : List Expr} (h : head.lbr = 0)
    (xs : ∀ a ∈ args, a.lbr = 0) : (apps head args).lbr = 0 := by
  induction args generalizing head with
  | nil => exact h
  | cons a as ih =>
    have first := xs a List.mem_cons_self
    exact ih (head := .app head a) (by simp [Expr.lbr,h,first])
      (fun a ha => xs a (List.mem_cons_of_mem _ ha))

private theorem zeroFieldErasures (fields : List Expr) (sorts : List Level) (len : fields.length = sorts.length) :
    sorts.all Level.isZero = true ↔ ∀ (i : Nat) x l, fields[i]? = some x → sorts[i]? = some l → l.isZero = true := by
  constructor
  · intro yes i x l hx hl
    exact List.all_eq_true.mp yes _ (List.mem_iff_getElem?.mpr ⟨i,hl⟩)
  · intro yes; apply List.all_eq_true.mpr
    intro l mem
    obtain ⟨i,hl⟩ := List.getElem?_of_mem mem
    have bound : i < fields.length := len.symm ▸ (List.getElem?_eq_some_iff.mp hl).1
    exact yes i fields[i] l (List.getElem?_eq_getElem bound) hl

private theorem indexedPlainConstructor {ann F R b} {m : Member} {c ps pre mot minor l flag} (idx : m.numIndices = 0)
    (h : IndexedConstructor ann F R b m c ps pre mot minor l flag) :
    PlainConstructor ann F R b m c ps pre mot minor l flag := by
  obtain ⟨shifted,fields,paramDomains,domains,is,depth,ty,ls,op,sorts,motive,eq⟩ := h.shape
  have emp : is = [] := List.length_eq_zero_iff.mp (op.indexCount.trans idx)
  subst is
  have len := openingLengths op.telescope
  simp only [List.length_append,op.paramCount] at len
  have fl : fields.length = ls.length := (Nat.add_left_cancel len).trans sorts.count
  have erase : flag = ls.all Level.isZero := by
    have visible : flag = true ↔ ∀ (i : Nat) x l, fields[i]? = some x → ls[i]? = some l → l.isZero = true := by
      simpa only [List.mem_nil_iff,or_false] using sorts.visible
    have same : flag = true ↔ ls.all Level.isZero = true := visible.trans (zeroFieldErasures fields ls fl).symm
    cases a : flag <;> cases b : ls.all Level.isZero <;> simp_all
  refine ⟨h.formed,shifted,fields,paramDomains,domains,depth,ty,ls,op.shift,
    by simpa only [List.append_nil] using op.telescope,op.paramCount,op.fieldCount,op.fieldOrder,
    op.independentDomains,sorts.count,sorts.formed,erase,motive.localExpr,?_,motive.equationBody,?_⟩
  · exact motive.typeShape
  · simpa only [List.append_nil] using eq.check

private theorem plainIndexedConstructor {ann F R b} {m : Member} {c ps pre mot minor l flag} (idx : m.numIndices = 0)
    (h : PlainConstructor ann F R b m c ps pre mot minor l flag) :
    IndexedConstructor ann F R b m c ps pre mot minor l flag := by
  obtain ⟨shifted,fields,paramDomains,domains,depth,ty,ls,shift,op,np,nf,order,noMention,nl,sorts,erase,
    nm,mn,rhs,check⟩ := h.shape
  have len := openingLengths op
  simp only [List.length_append,np] at len
  have fl : fields.length = ls.length := (Nat.add_left_cancel len).trans nl
  refine ⟨h.formed,shifted,fields,paramDomains,domains,[],depth,ty,ls,
    ⟨shift,by simpa only [List.append_nil] using op,np,nf,idx.symm,order,noMention,by simp⟩,
    ⟨nl,sorts,?_⟩,⟨nm,mn,rhs⟩,⟨?_⟩⟩
  · rw [erase]
    simpa only [List.mem_nil_iff,or_false] using zeroFieldErasures fields ls fl
  · simpa only [List.append_nil] using check

private theorem closePiEmptyEq {t out : Expr} {xs : List Expr} (h : ClosePi Abs t xs out) (empty : xs = []) : out = t := by
  cases h <;> simp_all

theorem IndexedMember.toPlain {roles ann Γ b m} (h : IndexedMember roles ann Γ b m) (idx : m.numIndices = 0) :
    PlainMember roles ann Γ b m := by
  refine ⟨h.single,h.nonrecursive,idx,h.formed,h.independent,?_⟩
  obtain ⟨w,l,ps,is,pds,ids,minors,d,e,t,r,motiveTy,flags,opening,elim,nm,nf,ctors,rec⟩ := h.shape
  have emp : is = [] := List.length_eq_zero_iff.mp (opening.indexCount.trans idx)
  subst is
  have len := openingLengths opening.telescope
  simp only [List.append_nil,List.length_append,opening.paramDomainCount] at len
  obtain rfl : ids = [] := List.length_eq_zero_iff.mp (by omega)
  have motive := closePiEmptyEq rec.motiveShape rfl
  subst motiveTy
  refine ⟨w,l,ps,pds,minors,d,e,t,r,flags,opening.paramCount,?_,opening.shift,?_,opening.resultSort,
    opening.sameLevel,elim.large,elim.isK,nm,nf,?_,?_,rec.formed⟩
  · simpa only [List.append_nil] using rec.localOrder
  · simpa only [List.append_nil] using opening.telescope
  · intro j c minor flag hc hm hf
    simpa only [List.append_nil] using indexedPlainConstructor idx (ctors j c minor flag hc hm hf)
  · simpa only [List.append_nil,apps,List.foldl_nil] using rec.typeShape

theorem PlainMember.toIndexed {roles ann Γ b m} (h : PlainMember roles ann Γ b m) :
    IndexedMember roles ann Γ b m := by
  refine ⟨h.single,h.nonrecursive,h.formed,h.independent,?_⟩
  obtain ⟨w,l,ps,pds,minors,d,e,t,r,flags,np,order,shift,opening,done,level,large,k,nm,nf,ctors,rec,formed⟩ := h.shape
  let majorType := apps (.const m.former.index (universes b.numUniverses b.large.toNat)) ps
  let motiveType := Expr.pi majorType (.sort (if b.large then .param 0 else .zero))
  have closed : majorType.lbr = 0 := appsLbr rfl (openingLbr opening)
  have motiveClosed : motiveType.lbr = 0 := by
    simp [motiveType,Expr.lbr,closed]
  refine ⟨w,l,ps,[],pds,[],minors,d,e,t,r,motiveType,flags,
    ⟨np,h.indexFree.symm,(openingLengths opening).symm,shift,?_,by simp,done,level⟩,⟨large,k⟩,nm,nf,?_,
    ⟨?_,?_,?_,formed⟩⟩
  · simpa only [List.append_nil] using opening
  · intro j c minor flag hc hm hf
    simpa only [List.append_nil] using plainIndexedConstructor h.indexFree (ctors j c minor flag hc hm hf)
  · simpa only [List.append_nil] using order
  · simpa only [List.append_nil] using ClosePi.close_pi_nil (abs := Abs) _ motiveClosed
  · simpa only [motiveType,majorType,List.append_nil,apps,List.foldl_nil] using rec

theorem FamilyStep.plain {roles ann Γ b} (m : Member)
    (family : PlainMember roles ann (withColumns Γ b roles) b m)
    (indexNames : (b.entries.map (·.constant.index)).Nodup)
    (declNames : (b.entries.map (·.constant.name)).Nodup)
    (recName : m.recursor.name = .str m.former.name "rec")
    (types : ∀ e ∈ b.entries, Closed e.universes e.constant.type)
    (bodies : ∀ c ∈ m.ctors, Closed (b.numUniverses+b.large.toNat) c.rhs) :
    FamilyStep roles ann Γ b (published roles Γ b) :=
  .nonrecursive m family.toIndexed indexNames declNames recName types bodies

end VLean.Core.Families
