import Proof.AdmissionSoundness.FieldAnnotations
import Proof.AdmissionSoundness.FormerArity
import Proof.AdmissionSoundness.Formation

set_option autoImplicit false
namespace VLean.AdmissionSoundness
open VLean.Core VLean.CoreSoundness VLean.AdmissionRules

-- Both uses of OpenTele record the actual Pi domain and the annotation on
-- the chosen local variable. Distinct identifiers enable the mode-zero
-- conversion read, even when the opener is a shared constructor parameter.
theorem openedDomainChecks {s : Store} {j : Inputs s} {reserved buses} (v : s.Valid j reserved buses)
    {t block params raw : Cell}
    (rows : ∀ xs ds result rank, j.available (.openTele t block params raw xs ds result rank) →
      InductiveFamily s j [⟨1,.free,.openTele t block params raw xs ds result rank⟩])
    {xs ds result rank : Cell} (fact : j.available (.openTele t block params raw xs ds result rank)) :
    Ranged rank ∧ (s.terms xs).length = (s.terms ds).length ∧
    ∀ (k : Nat) (x : Expr), (s.terms xs)[k]? = some x → ∃ d A X, x = .fvar d (s.term X) ∧
      (s.terms ds)[k]? = some (s.term A) ∧
      (A = X ∨ ∃ q, j.available (.defEq A X 0 q) ∧ (Ranged q → q.val < rank.val)) := by
  generalize he : (s.terms xs).length = count
  induction count using Nat.strongRecOn generalizing xs ds result rank with
  | ind count ih =>
    cases rows _ _ _ _ fact <;> expose_names
    case open_tele_nil =>
      refine ⟨by assumption,?_⟩
      rw [← he,nilArray v (xs := xs) (by apply ‹s.allStored .exprArray _›; simp) (by assumption),
        nilArray v (xs := ds) (by apply ‹s.allStored .exprArray _›; simp) (by assumption)]
      simp
    case open_tele_snoc =>
      have arr (a) (ha : a ∈ [p,xs,nil,args,block,params,ds,previousDomains]) := ‹s.allStored .exprArray _› a ha
      have vars := snocArray v (arr xs (by simp)) ‹(s.exprArray xs).snoc = 1›
      have doms := snocArray v (arr ds (by simp)) ‹(s.exprArray ds).snoc = 1›
      rw [‹(s.exprArray xs).prev = p›,‹(s.exprArray xs).entry = x›] at vars
      rw [‹(s.exprArray ds).prev = previousDomains›,‹(s.exprArray ds).entry = A›] at doms
      rw [vars,List.length_append,List.length_singleton] at he
      obtain ⟨prior,len,prev⟩ := ih _ (by omega : (s.terms p).length < count) ‹j.read (.openTele ..)›.1 rfl
      have before := earlierRank prior ‹Ranged rank› ‹Lt28 premise0Rank rank›
      refine ⟨by assumption,by simp [doms,← len,← he],?_⟩
      intro k e hx
      rw [vars] at hx
      rw [doms]
      by_cases hk : k < (s.terms p).length
      · rw [List.getElem?_append_left hk] at hx
        rw [List.getElem?_append_left (len ▸ hk)]
        obtain ⟨d,a,b,var,dom,check⟩ := prev _ _ hx
        refine ⟨d,a,b,var,dom,check.imp_right ?_⟩
        rintro ⟨q,read,range⟩
        exact ⟨q,read,fun h => Nat.lt_trans (range h) before⟩
      · have idx := (List.getElem?_eq_some_iff.mp hx).1
        simp at idx
        obtain rfl : k = (s.terms p).length := by omega
        have view := (v.expressions x (by apply ‹s.allStored .expr _›; simp)).1
        simp only [Store.exprView,‹(s.expr x).kind = 1›,‹(s.expr x).x = d›,‹(s.expr x).y = X›] at view
        simp at hx
        refine ⟨d.val,A,X,hx ▸ view.2.1,by simp [len],?_⟩
        by_cases same : A = X
        · exact Or.inl same
        · exact Or.inr ⟨_,(‹A ≠ X → j.read _› same).1,fun h => earlierRank h ‹Ranged rank›
            (‹A ≠ X → Lt28 premise2Rank rank› same)⟩

-- Interpret a shared-parameter comparison at its fitting prefix. Formation
-- and well-denotedness are required on both sides by conditional DefEq.
theorem parameterDomainValue {s : Store} {j : Inputs s} {A X : Cell} {cut : Nat}
    (read : A = X ∨ ∃ q, j.available (.defEq A X 0 q) ∧ (Ranged q → q.val < cut))
    {src : Environment} {ds : RecursorRows.Declarations}
    (decode : ∀ a b q, j.available (.defEq a b 0 q) → (Ranged q → q.val < cut) →
      Checked.DefEq src ds (s.term a) (s.term b) false)
    {V : Type _} [ConLeche.SetTheory V] {env : ConLeche.Env} (m : ConLeche.Model.EnvModel V env)
    {n : Names} (ag : CoreSoundness.Recursive.Agreements src ds n env)
    (r : Reindexing) (φ : ConLeche.Name → Nat) (σ : Nat → V)
    (scope : ∀ i ∈ [A,X], Scoped r.available (s.term i))
    (frame : ∀ i ∈ [A,X], ConLeche.Sem.Frame r.depth (term n r.index (s.term i)))
    (placed : ∀ i ∈ [A,X], ConLeche.Sem.FvarsOk m.M φ σ (term n r.index (s.term i)))
    (formed : ∀ i ∈ [A,X], ConLeche.Sem.WellDenotedTy m.M φ σ ConLeche.ρ₀ (term n r.index (s.term i))) :
    ConLeche.Sem.eval m.M φ σ ConLeche.ρ₀ (term n r.index (s.term A)) =
      ConLeche.Sem.eval m.M φ σ ConLeche.ρ₀ (term n r.index (s.term X)) := by
  rcases read with rfl | ⟨q,hq,lt⟩
  · rfl
  · have eq := (soundness V src ds n env m φ ag r).2.1 _ _ _ (decode _ _ _ hq lt)
      (scope _ (by simp)) (scope _ (by simp)) (frame _ (by simp)) (frame _ (by simp))
    exact eq σ (placed _ (by simp)) (placed _ (by simp)) (formed _ (by simp)).1 (formed _ (by simp)).1
      (formed _ (by simp)).2.ne_pt (formed _ (by simp)).2.ne_pt

end VLean.AdmissionSoundness
