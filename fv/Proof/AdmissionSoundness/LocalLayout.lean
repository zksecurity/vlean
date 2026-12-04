import Proof.AdmissionSoundness.FamilyLayout
import Proof.AdmissionSoundness.RecursorType

set_option autoImplicit false
namespace VLean.AdmissionSoundness
open VLean.Core VLean.CoreSoundness VLean.AdmissionRules

def localDepth : VLean.Expr → Nat
  | .fvar k _ => k
  | _ => 0

def localDomain : VLean.Expr → VLean.Expr
  | .fvar _ t => t
  | _ => .sort .zero

private theorem memBound {x : VLean.Expr} {xs : List VLean.Expr} (h : x ∈ xs) :
    x.fvb ≤ arrayFvb xs := by
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
    change _ ≤ max y.fvb (arrayFvb ys)
    rcases List.mem_cons.mp h with rfl | m
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih m) (Nat.le_max_right _ _)

-- Depths may have gaps in a real certificate. All input variables remain
-- distinct even outside the list where they are renumbered consecutively.
private def binderIndex (ds : List Nat) (k : Nat) : Nat :=
  if k ∈ ds then ds.idxOf k else ds.length + k

private theorem injectiveBinderIndex (ds : List Nat) : Function.Injective (binderIndex ds) := by
  intro a b eq
  by_cases ha : a ∈ ds <;> by_cases hb : b ∈ ds <;> simp only [binderIndex,ha,hb,↓reduceIte] at eq
  · have h₁ := List.idxOf_lt_length_of_mem ha
    have h₂ := List.idxOf_lt_length_of_mem hb
    exact (List.getElem_idxOf h₁).symm.trans ((getElem_congr_idx (c := ds) eq).trans (List.getElem_idxOf h₂))
  · have := List.idxOf_lt_length_of_mem ha; omega
  · have := List.idxOf_lt_length_of_mem hb; omega
  · omega

structure OrderedBinders (xs : List VLean.Expr) : Prop where
  locals : ∀ x ∈ xs, x = .fvar (localDepth x) (localDomain x)
  increasing : (xs.map localDepth).Pairwise (· < ·)

private theorem orderedOfLocals {xs d} (h : LocalsAfter xs d) : OrderedBinders xs := by
  induction h with
  | locals_after_nil => exact ⟨by simp,by simp⟩
  | locals_after_snoc p a d k hpk _ _ ih =>
    refine ⟨?_,?_⟩
    · intro x hx
      rcases List.mem_append.mp hx with prev | last
      · exact ih.locals x prev
      · obtain rfl := List.mem_singleton.mp last; rfl
    · rw [List.map_append,List.pairwise_append]
      refine ⟨ih.increasing,by simp,?_⟩
      intro i hi j hj
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
      have h := memBound hx
      have eq := ih.locals x hx
      have f : x.fvb = localDepth x + 1 := congrArg VLean.Expr.fvb eq
      simp only [List.map_cons,List.map_nil,List.mem_singleton,localDepth] at hj
      omega

private theorem lowerBound {xs d x} (h : LocalsAfter xs d) (hx : x ∈ xs) : d ≤ localDepth x := by
  induction h with
  | locals_after_nil => simp at hx
  | locals_after_snoc p a d k _ lo _ ih =>
    rcases List.mem_append.mp hx with prev | last
    · exact ih prev
    · obtain rfl := List.mem_singleton.mp last; exact lo

private theorem OrderedBinders.join {xs ys} (a : OrderedBinders xs) (b : LocalsAfter ys (arrayFvb xs)) :
    OrderedBinders (xs ++ ys) := by
  have c := orderedOfLocals b
  refine ⟨fun x h => (List.mem_append.mp h).elim (a.locals x) (c.locals x),?_⟩
  rw [List.map_append,List.pairwise_append]
  refine ⟨a.increasing,c.increasing,?_⟩
  intro i hi j hj
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hj
  have f : x.fvb = localDepth x + 1 := congrArg VLean.Expr.fvb (a.locals x hx)
  have := memBound hx
  have := lowerBound b hy
  omega

private theorem OrderedBinders.left {xs ys} (h : OrderedBinders (xs ++ ys)) : OrderedBinders xs := by
  exact ⟨fun x hx => h.locals x (List.mem_append_left _ hx),
    (List.pairwise_append.mp (List.map_append ▸ h.increasing)).1⟩

theorem memberParamsOrdered {s : Store} {j : Inputs s} {pubs : List Publication}
    (row : Admission s j pubs) {f : FamilyContext}
    (published : (⟨1,.free,.familyContext f⟩ : Publication) ∈ pubs) : OrderedBinders (s.terms f.params) := by
  cases row <;> simp [MemberPublication.outputs] at published
  case adm_family =>
    expose_names
    subst f
    rw [‹family = _›]
    have ordered := orderedOfLocals ‹j.read (.localsAfter fullIndices 0)›.2
    rw [concatList ‹j.read (.concat params indices fullIndices)›.2] at ordered
    exact ordered.left

theorem orderedPrefix {s : Store} {j : Inputs s} {reserved buses} (v : s.Valid j reserved buses)
    (groups : GroupProviders s j) (ctors : CtorProviders s j) {g : FamilyGroupContext} {rec : Cell}
    {pubs : List Publication} (sealRow : Admission s j pubs)
    (out : (⟨1,.free,.familyGroup g rec⟩ : Publication) ∈ pubs) {f : FamilyContext}
    {o i} (pos : MemberPosition s j g i o f) : OrderedBinders (s.terms g.pre) := by
  obtain ⟨_,_,_,layout,motives,minors⟩ := sealedPositions v groups ctors sealRow out
  obtain ⟨_,row,hf⟩ := pos.memberRow
  have params := memberParamsOrdered row hf
  rw [pos.groupArrays.2.2.1] at params
  rw [layout]
  exact (params.join motives).join minors

-- The same renumbering is used in each domain, in the RHS, and in the
-- recursor result. On every binder it returns the generator's position.
theorem consecutiveBinders (names : Names) {xs : List VLean.Expr} (h : OrderedBinders xs) :
    ∃ (index : Nat → Nat) (ds : List ConLeche.Expr), Function.Injective index ∧ xs.length = ds.length ∧
      ∀ i x, xs[i]? = some x → ∃ k a, x = .fvar k a ∧ index k = i ∧ ds[i]? = some (term names index a) := by
  let keys := xs.map localDepth
  let index := binderIndex keys
  refine ⟨index,xs.map (fun x => term names index (localDomain x)),injectiveBinderIndex _,by simp,?_⟩
  intro i x hx
  have hmem := List.mem_of_getElem? hx
  refine ⟨localDepth x,localDomain x,h.locals x hmem,?_,by simp [List.getElem?_map,hx]⟩
  have nodup : keys.Nodup := h.increasing.imp (fun lt => Nat.ne_of_lt lt)
  have hkey : keys[i]? = some (localDepth x) := by simp [keys,List.getElem?_map,hx]
  have hi := (List.getElem?_eq_some_iff.mp hkey)
  simp only [index,binderIndex,ite_eq_left (List.mem_of_getElem? hkey)]
  rw [← hi.2,nodup.idxOf_getElem _ hi.1]

end VLean.AdmissionSoundness
