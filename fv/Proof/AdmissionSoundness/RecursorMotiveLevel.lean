import Proof.AdmissionSoundness.PlainRuleTelescope
import Proof.AdmissionSoundness.MotiveTyping

set_option autoImplicit false
namespace VLean.AdmissionSoundness
open VLean.Core VLean.CoreSoundness VLean.AdmissionRules
open ConLeche.Model ConLeche.Sem

-- In the index-free case the motive binder is exactly a function into a
-- sort. Closing any earlier parameter preserves that sort in its codomain.
private def motiveAt : ConLeche.Expr → Nat → ConLeche.Level → Prop
  | .forallE A _, 0, u => ∃ dom, A = .forallE dom (.sort u)
  | .forallE _ B, k+1, u => motiveAt B k u
  | _, _, _ => False

private theorem motiveAtAbstract {T : ConLeche.Expr} {i : Nat} {u : ConLeche.Level}
    (h : motiveAt T i u) (d k : Nat) : motiveAt (T.abstract1 d k) i u := by
  induction i generalizing T k with
  | zero =>
    cases T <;> try contradiction
    case forallE =>
      obtain ⟨A,rfl⟩ := h
      exact ⟨_,rfl⟩
  | succ i ih =>
    cases T <;> try contradiction
    case forallE => exact ih h (k+1)

private theorem motiveAtClose (ns : Names) {xs : List Expr}
    (vars : ∀ x ∈ xs, x = .fvar (localDepth x) (localDomain x))
    (endType : ConLeche.Expr) {k : Nat} {d : Nat} {A : Expr} {u : ConLeche.Level}
    (atMotive : xs[k]? = some (.fvar d A)) (domain : ∃ T, term ns id A = .forallE T (.sort u)) :
    motiveAt (closePiAt ns id xs endType) k u := by
  induction xs generalizing k with
  | nil => simp at atMotive
  | cons x xs ih =>
    have hx := vars x List.mem_cons_self
    cases x <;> cases hx
    case fvar.refl kx a =>
      cases k with
      | zero => cases atMotive; exact domain
      | succ k =>
        exact motiveAtAbstract (ih (fun z hz => vars z (List.mem_cons_of_mem _ hz)) atMotive) kx 0

private theorem motiveAtLevels (ps : List ConLeche.Name) (us : List ConLeche.Level)
    {T : ConLeche.Expr} {u : ConLeche.Level} {i : Nat} (h : motiveAt T i u) :
    motiveAt (T.instantiateLevelParams ps us) i (u.subst ps us) := by
  induction i generalizing T with
  | zero =>
    cases T <;> try contradiction
    case forallE =>
      obtain ⟨_,rfl⟩ := h
      exact ⟨_,rfl⟩
  | succ i ih =>
    cases T <;> try contradiction
    case forallE => exact ih h

private theorem motiveAtStrip {T r : ConLeche.Expr} {pre : List ConLeche.Expr} {u : ConLeche.Level}
    {rp np : Nat} (lt : np < rp) (h : motiveAt T np u) (peel : T.stripPis rp = some (pre,r)) :
    (pre.getD np default).piResult = .sort u := by
  induction rp generalizing T pre np with
  | zero => omega
  | succ rp ih =>
    cases T <;> try contradiction
    case forallE =>
      obtain ⟨⟨xs,_⟩,hp,eq⟩ := Option.map_eq_some_iff.mp peel
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      cases np with
      | zero =>
        obtain ⟨dom,rfl⟩ := h
        rfl
      | succ k => exact ih (np := k) (pre := xs) (by omega) h hp

private theorem storedMotiveAt {s : Store} {j : Inputs s} {reserved buses} (v : s.Valid j reserved buses)
    (groups : GroupProviders s j) (ctors : CtorProviders s j)
    (decode : ∀ a xs d k b, j.abs a xs d k b → Abs a xs d k b)
    {g : FamilyGroupContext} {rec : Cell} {pubs : List Publication} (sealRow : Admission s j pubs)
    (out : (⟨1,.free,.familyGroup g rec⟩ : Publication) ∈ pubs)
    {f : FamilyContext} {o : Nat} (pos : MemberPosition s j g 0 o f)
    (unindexed : f.indexCount.val = 0) (n : Names) :
    let ns := declarationNames n (familyRecFormals s f)
    motiveAt (familyRecType s n f) (s.terms f.params).length
      (if f.large = 1 then .param (ns.levelParam 0) else .zero) := by
  let ns := declarationNames n (familyRecFormals s f)
  obtain ⟨_,member,ctx⟩ := pos.memberRow
  obtain ⟨indices,_,_,_,_,_,size,rfl,mot,_,ty,_⟩ := familyRecursorType v decode member ctx ns id Function.injective_id
  obtain rfl : indices = [] := List.length_eq_zero_iff.mp (size.trans unindexed)
  simp only [List.append_nil,List.nil_append] at ty
  obtain ⟨_,_,_,layout,_,_⟩ := sealedPositions v groups ctors sealRow out
  obtain ⟨_,_,hp,_,hpre,hmot,hmin⟩ := pos.groupArrays
  have pre : s.terms f.pre = s.terms f.params ++ (s.terms f.motives ++ s.terms f.minors) := by
    rw [hp,hpre,hmot,hmin,layout,List.append_assoc]
  have ord : OrderedBinders (s.terms f.pre) := hpre ▸ orderedPrefix v groups ctors sealRow out pos
  rw [pos.ordinal] at mot
  have hit : (s.terms f.pre)[(s.terms f.params).length]? = some (s.term f.motive) := by
    rw [pre,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self,
      List.getElem?_append_left (List.getElem?_eq_some_iff.mp mot).1,mot]
  obtain ⟨d,a,is,len,var,close⟩ := publishedMotive v member ctx
  obtain rfl : is = [] := List.length_eq_zero_iff.mp (len.trans unindexed)
  have aEq := closePiEq decode close ns id Function.injective_id
  rw [var] at hit
  rw [show familyRecType s n f = _ from ty,closePiAt,List.foldr_append]
  apply motiveAtClose ns ord.locals _ hit
  rw [aEq]
  by_cases large : f.large = 1 <;> simp [large,closePiAt,term,level,ns]

-- Instantiating the recursor at actual universe arguments commutes with
-- the motive sort read by the model's fired-rule contract.
theorem publishedMotiveLevel {s : Store} {j : Inputs s} {reserved buses} (v : s.Valid j reserved buses)
    (groups : GroupProviders s j) (ctors : CtorProviders s j)
    (decode : ∀ a xs d k b, j.abs a xs d k b → Abs a xs d k b)
    {g : FamilyGroupContext} {rec : Cell} {pubs : List Publication} (sealRow : Admission s j pubs)
    (out : (⟨1,.free,.familyGroup g rec⟩ : Publication) ∈ pubs)
    {f : FamilyContext} {o : Nat} (pos : MemberPosition s j g 0 o f)
    (unindexed : f.indexCount.val = 0) (n : Names)
    (us : List ConLeche.Level) (φ : ConLeche.Name → Nat) (len : us.length = (familyRecFormals s f).length)
    {pre idx : List ConLeche.Expr} {rest body : ConLeche.Expr} {u : ConLeche.Level}
    (peel : ((familyRecType s n f).instantiateLevelParams (familyRecFormals s f) us).stripPis
      (s.terms f.pre).length = some (pre,rest))
    (tail : rest.stripPis 1 = some (idx,body)) (motive : ConLeche.motiveLevel? pre 0 body = some u) :
    u.eval φ = if f.large = 1 then
      ConLeche.Level.assign (familyRecFormals s f) (lv φ us)
        ((declarationNames n (familyRecFormals s f)).levelParam 0) else 0 := by
  let ps := familyRecFormals s f
  let rp := (s.terms f.pre).length
  let np := (s.terms f.params).length
  let ns := declarationNames n ps
  let level0 : ConLeche.Level := if f.large = 1 then .param (ns.levelParam 0) else .zero
  have atSlot : motiveAt (familyRecType s n f) np level0 := storedMotiveAt v groups ctors decode sealRow out pos unindexed n
  obtain ⟨lt,ds,raw⟩ := publishedRecursorResult v groups ctors decode sealRow out pos unindexed n
  have slots := motiveAtStrip lt (motiveAtLevels ps us atSlot) peel
  change (pre.getD np default).piResult = .sort (level0.subst ps us) at slots
  have both := ConLeche.stripPis_append _ peel tail
  rw [ConLeche.Expr.stripPis_instantiateLevelParams,raw] at both
  have b : body = .app (.bvar (rp-np)) (.bvar 0) := (Prod.mk.inj (Option.some.inj both)).2.symm
  have sz : pre.length = rp := ConLeche.Expr.stripPis_length _ peel
  have ltn : np < rp := lt
  rw [b] at motive
  simp only [ConLeche.motiveLevel?,ConLeche.Expr.getAppFn,Nat.zero_add,sz,
    if_pos (by omega : 1 ≤ rp-np ∧ rp-np < 1+rp),show rp-1-(rp-np-1) = np by omega,slots,
    Option.some.injEq] at motive
  rw [← motive]
  by_cases large : f.large = 1
  · have inside : ns.levelParam 0 ∈ ps := by
      simp [ns,ps,declarationNames,familyRecFormals,large]
    simp only [level0,large,if_true,ConLeche.Level.eval_subst,ConLeche.Level.eval]
    exact (assign_map_eval φ ps us len _ inside).symm
  · simp [level0,large,ConLeche.Level.subst,ConLeche.Level.eval]

end VLean.AdmissionSoundness
