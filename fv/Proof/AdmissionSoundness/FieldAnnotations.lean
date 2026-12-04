import Proof.AdmissionSoundness.LocalLayout
import Spec.AdmissionSoundness.Trace
import Proof.AdmissionSoundness.FamilyTelescope

set_option autoImplicit false
namespace VLean.AdmissionSoundness
open VLean.Core VLean.CoreSoundness VLean.AdmissionRules

private theorem spineSlot {s : Store} {j : Inputs s} {reserved buses} (v : s.Valid j reserved buses)
    {e h : Expr} {xs : List Expr} (spine : Spine e h xs)
    {id : Cell} (stored : s.stored .expr id) (atId : s.term id = e)
    {c : Nat} {us : List Level} (head : h = .const c us) :
    ∃ k : Cell, k.val = c ∧ s.stored .slot k := by
  induction spine generalizing id with
  | spine_head =>
    have view := (v.expressions id stored).1
    simp only [Store.exprView] at view
    split at view <;> grind
  | spine_app f a h args earlier ih =>
    have view := (v.expressions id stored).1
    simp only [Store.exprView] at view
    suffices s.child id (s.expr id).x ∧ s.term (s.expr id).x = f by exact ih this.1.1 this.2 head
    split at view <;> grind

-- Among import-free unpinned declarations, annotations cannot change a
-- field domain. The only step that strips a head checks one of four
-- concrete addresses in rule/family.rs.
theorem unpinnedAnnotation {s : Store} {j : Inputs s} {reserved buses} (v : s.Valid j reserved buses)
    (unpinned : ∀ i, s.stored .slot i → VLean.AdmissionSoundness.unpinned s i)
    {id : Cell} (stored : s.stored .expr id) {out : Expr}
    (read : Annotation s.annotationCount s.earlierInner (s.term id) out) : s.term id = out := by
  generalize eq : s.term id = e at read
  cases read with
  | annotation_leaf | annotation_const => rfl
  | annotation_step e c us args sp count inner out get earlier tail =>
    obtain ⟨k,rfl,hk⟩ := spineSlot v sp stored eq rfl
    have hu := unpinned k hk
    have none : s.binderAnnotationCount k args.length = 0 := by
      unfold Store.binderAnnotationCount
      apply List.countP_eq_zero.mpr
      intro pin mem
      have outside : s.signature k ≠ pin.1 := by
        intro same
        apply hu
        rw [same]
        have member := List.mem_map_of_mem (f := Prod.fst) mem
        simp only [Reserved.declarations,List.mem_append]
        grind
      simp [outside]
    rw [v.annotationMatches k args.length hk,none] at count
    contradiction

-- After the shared parameter prefix the row uses the stripped domain.
-- Unpinned slots make this the declared domain of the same field.
theorem rawFieldAnnotations {s : Store} {j : Inputs s} {reserved buses} (v : s.Valid j reserved buses)
    (unpinned : ∀ i, s.stored .slot i → VLean.AdmissionSoundness.unpinned s i)
    (providers : OpenRows s j) {t block params xs ds result rank : Cell}
    (read : j.available (.openTele t block params 1 xs ds result rank)) :
    (s.terms xs).length = (s.terms ds).length ∧
    ∀ i x, (s.terms params).length ≤ i → (s.terms xs)[i]? = some x →
      ∃ k A, x = .fvar k A ∧ (s.terms ds)[i]? = some A := by
  generalize he : (s.terms xs).length = n
  induction n using Nat.strongRecOn generalizing xs ds result rank with
  | ind n ih =>
    cases providers _ _ _ _ _ _ _ read <;> expose_names
    case open_tele_nil =>
      rw [← he,nilArray v (xs := xs) (by apply ‹s.allStored .exprArray _›; simp) (by assumption),
        nilArray v (xs := ds) (by apply ‹s.allStored .exprArray _›; simp) (by assumption)]
      simp
    case open_tele_snoc =>
      have arr (a) (ha : a ∈ [p,xs,nil,args,block,params,ds,previousDomains]) :=
        ‹s.allStored .exprArray _› a ha
      have ex (e) (ha : e ∈ [t,cursor,pi,A,X,body,x,result,stripped]) := ‹s.allStored .expr _› e ha
      have hx := snocArray v (arr xs (by simp)) ‹(s.exprArray xs).snoc = 1›
      have hd := snocArray v (arr ds (by simp)) ‹(s.exprArray ds).snoc = 1›
      rw [‹(s.exprArray xs).prev = p›,‹(s.exprArray xs).entry = x›] at hx
      rw [‹(s.exprArray ds).prev = previousDomains›,‹(s.exprArray ds).entry = A›] at hd
      rw [hx,List.length_append,List.length_singleton] at he
      obtain ⟨len,old⟩ := ih _ (by omega : (s.terms p).length < n) ‹j.read (.openTele ..)›.1 rfl
      refine ⟨by simp [hd,← len,← he],?_⟩
      intro i e hp get
      rw [hx] at get
      rw [hd]
      by_cases lt : i < (s.terms p).length
      · rw [List.getElem?_append_left lt] at get
        rw [List.getElem?_append_left (len ▸ lt)]
        exact old _ _ hp get
      · have idx := (List.getElem?_eq_some_iff.mp get).1
        simp at idx
        obtain rfl : i = (s.terms p).length := by omega
        have plen := v.exprArrays p (arr p (by simp))
        have par := v.exprArrays params (arr params (by simp))
        have flag : shared = 0 := by
          rcases ‹IsBit shared› with h | h
          · exact h
          · have bad := earlierRank plen.1 par.1 (‹shared = 1 → Lt28 _ _› h)
            rw [plen.2.1,par.2.1] at bad
            omega
        have dom := unpinnedAnnotation v unpinned (ex A (by simp)) ‹j.read (.annotation A stripped)›.2
        rw [‹shared = 0 → stripped = X› flag] at dom
        have var := (v.expressions x (ex x (by simp))).1
        simp only [Store.exprView,‹(s.expr x).kind = 1›,‹(s.expr x).x = d›,‹(s.expr x).y = X›] at var
        simp at get
        refine ⟨d.val,s.term A,?_,by simp [len]⟩
        rw [← get,var.2.1,dom]

end VLean.AdmissionSoundness
