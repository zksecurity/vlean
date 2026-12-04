import Proof.AdmissionSoundness.FamilyRules

set_option autoImplicit false
namespace VLean.AdmissionSoundness
open VLean.AdmissionRules VLean.Core VLean.CoreSoundness

def closePiAt (names : Names) (index : Nat → Nat) (xs : List Expr) (body : ConLeche.Expr) :
    ConLeche.Expr := xs.foldr (fun x rest => match x with
    | .fvar d a => .forallE (term names index a) (rest.abstract1 (index d) 0)
    | _ => rest) body

theorem closePiEq {abs} {e out : Expr} {xs : List Expr}
    (decode : ∀ a s d k b, abs a s d k b → Abs a s d k b)
    (row : ClosePi abs e xs out) (names : Names) (index : Nat → Nat) (inj : Function.Injective index) :
    term names index out = closePiAt names index xs (term names index e) := by
  induction row with
  | close_pi_nil => rfl
  | close_pi_snoc e ty body out d p bound ab _ _ _ ih =>
    rw [ih]
    simp only [closePiAt,List.foldr_append,List.foldr_cons,List.foldr_nil,term]
    rw [abstractMapped names (decode _ _ _ _ _ ab) index bound (fun _ lt eq => (Nat.ne_of_lt lt) (inj eq))]

private theorem closeVariables {abs} {e out : Expr} {xs : List Expr} (h : ClosePi abs e xs out) :
    ∀ x ∈ xs, ∃ d a, x = .fvar d a := by
  induction h with
  | close_pi_nil => simp
  | close_pi_snoc _ _ _ _ _ _ _ _ _ _ _ ih =>
    intro x hx
    rcases List.mem_append.mp hx with prev | last
    · exact ih x prev
    · exact ⟨_,_,List.mem_singleton.mp last⟩

private theorem arrayBound_append (xs ys : List Expr) :
    arrayFvb (xs ++ ys) = max (arrayFvb xs) (arrayFvb ys) := by
  induction xs with
  | nil => simp [arrayFvb]
  | cons x xs ih =>
    change max x.fvb (arrayFvb (xs ++ ys)) = max (max x.fvb (arrayFvb xs)) (arrayFvb ys)
    rw [ih,Nat.max_assoc]

private theorem storedArrayBound {s : Store} {j : Inputs s} {reserved buses} (v : s.Valid j reserved buses)
    (xs : Cell) (mem : s.stored .exprArray xs) : arrayFvb (s.terms xs) < 2 ^ 28 := by
  obtain ⟨_,_,_,_,h | h⟩ := v.exprArrays xs mem
  · rw [h.2.2.2]; decide
  · obtain ⟨_,prev,_,e,equation⟩ := h
    have ih := storedArrayBound v _ prev
    have hx := v.expressions _ e
    have ex := hx.2.2.2.2.2.1
    change (s.expr _).fvb.val < 2 ^ 28 at ex
    rw [hx.2.2.1] at ex
    rw [equation,arrayBound_append]
    simpa [arrayFvb] using Nat.max_lt.mpr ⟨ih,ex⟩
termination_by (s.terms xs).length
decreasing_by simp [equation]

-- The recursor type is closed over the precise sequence fed to the family
-- row, with the selected motive applied to the indices and the major.
set_option maxHeartbeats 1500000 in
theorem familyRecursorType {s : Store} {j : Inputs s} {reserved buses} (v : s.Valid j reserved buses)
    (decode : ∀ a xs d k b, j.abs a xs d k b → Abs a xs d k b)
    {pubs : List Publication} (row : Admission s j pubs) {f : FamilyContext}
    (published : (⟨1,.free,.familyContext f⟩ : Publication) ∈ pubs)
    (names : Names) (index : Nat → Nat) (inj : Function.Injective index) :
    ∃ (indices : List Expr) (maj : Expr) (depth : Nat) (majorTy : Expr) (S q : Cell),
      indices.length = f.indexCount.val ∧ maj = .fvar depth majorTy ∧
      (s.terms f.motives)[f.i.val]? = some (s.term f.motive) ∧
      term names index majorTy = ConLeche.Expr.mkAppN (term names index (s.term f.indConst))
        (((s.terms f.params) ++ indices).map (term names index)) ∧
      term names index (s.term (s.slot f.recursor).ty) =
        closePiAt names index (s.terms f.pre ++ indices ++ [maj])
          (ConLeche.Expr.mkAppN (term names index (s.term f.motive)) ((indices ++ [maj]).map (term names index))) ∧
      j.available (.check (s.slot f.recursor).ty S q) ∧ Lt28 q f.rank ∧ (∃ u, s.term S = .sort u) ∧
      (∀ x ∈ s.terms f.pre ++ indices, ∃ d a, x = .fvar d a) ∧
      s.term f.indConst = .const f.ind.val (s.universes f.shifted) ∧
      LocalsAfter indices (arrayFvb (s.terms f.pre)) ∧ arrayFvb (s.terms f.pre) ≤ depth ∧
      s.stored .exprArray f.pre ∧ (∃ e, s.stored .expr e ∧ s.term e = maj) := by
  cases row <;> simp [MemberPublication.outputs] at published
  case adm_family =>
    expose_names
    subst f
    obtain rfl := ‹family = _›
    dsimp only
    have stored (e : Cell) (h : e ∈ [tShifted,resultSort,indConst,majorType,major,motiveSort,motiveTail,
        motiveTy,motive,atMajor,conclusion,recBody,recConst,recApplied,indEntry,recEntry,terminal,recS]) :=
      ‹s.allStored .expr _› e h
    have majorEq := (v.expressions major (stored _ (by simp))).1
    simp only [Store.exprView,‹(s.expr major).kind = 1›,‹(s.expr major).y = majorType›] at majorEq
    have app := (v.expressions conclusion (stored _ (by simp))).1
    simp only [Store.exprView,‹(s.expr conclusion).kind = 4›,‹(s.expr conclusion).x = atMajor›,
      ‹(s.expr conclusion).y = major›] at app
    have sort := (v.expressions recS (stored _ (by simp))).1
    simp only [Store.exprView,‹(s.expr recS).kind = 2›] at sort
    have arr := snocArray v (xs := majorArray) (by apply ‹s.allStored .exprArray _›; simp) (by assumption)
    rw [‹(s.exprArray majorArray).entry = major›] at arr
    have size := (v.exprArrays majorArray (by apply ‹s.allStored .exprArray _›; simp)).2.1
    rw [‹(s.exprArray majorArray).len = 1›,arr,List.length_append,List.length_singleton] at size
    have nil : s.terms (s.exprArray majorArray).prev = [] := List.length_eq_zero_iff.mp (by simpa using size.symm)
    rw [nil,List.nil_append] at arr
    refine ⟨s.terms indices,s.term major,(s.expr major).x.val,s.term majorType,recS,premise2Rank,
      ((v.exprArrays indices (by apply ‹s.allStored .exprArray _›; simp)).2.1).symm,majorEq.2.1,
      lookupExpr ‹j.read (.get motives i motive)›.2,?_,?_,
      ‹j.read (.check (s.slot r).ty recS premise2Rank)›.1,by assumption,⟨_,sort.2⟩,?_,?_⟩
    · rw [appsEq ‹j.read (.apps indConst fullIndices majorType)›.2,
        concatList ‹j.read (.concat params indices fullIndices)›.2,RecursorProof.translateApps]
    · rw [closePiEq decode ‹j.read (.closePi recBody pre (s.slot r).ty)›.2 names index inj,
        closePiEq decode ‹j.read (.closePi conclusion majorArgs recBody)›.2 names index inj,
        concatList ‹j.read (.concat indices majorArray majorArgs)›.2,arr,app.2.2,term,
        appsEq ‹j.read (.apps motive indices atMajor)›.2,RecursorProof.translateApps]
      simp only [closePiAt,List.foldr_append,List.map_append,List.map_cons,List.map_nil,
        ConLeche.Expr.mkAppN_append_one]
    · intro x hx
      rcases List.mem_append.mp hx with hp | hi
      · exact closeVariables ‹j.read (.closePi recBody pre (s.slot r).ty)›.2 x hp
      · apply closeVariables ‹j.read (.closePi conclusion majorArgs recBody)›.2 x
        rw [concatList ‹j.read (.concat indices majorArray majorArgs)›.2]
        exact List.mem_append_left _ hi
    · constructor
      · have h := (v.expressions indConst (stored _ (by simp))).1
        simp only [Store.exprView,‹(s.expr indConst).kind = 3›,
        ‹(s.expr indConst).x = c›,‹(s.expr indConst).y = shifted›] at h
        exact h.2.2
      · have sp : s.stored .exprArray pre := by apply ‹s.allStored .exprArray _›; simp
        have eq := (v.exprArrays pre sp).2.2.2.1
        rw [← eq]
        refine ⟨‹j.read (.localsAfter indices (s.exprArray pre).fvb)›.2,?_,sp,major,stored _ (by simp),rfl⟩
        have hp := storedArrayBound v pre sp
        rw [← eq] at hp
        have le := ‹Le28 (s.exprArray pre).fvb (s.expr major).x›
        simp only [Le28,Ranged,Fin.val_sub] at le
        omega

end VLean.AdmissionSoundness
