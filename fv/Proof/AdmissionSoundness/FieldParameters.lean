import Proof.AdmissionSoundness.FieldUniverses

set_option autoImplicit false
namespace VLean.AdmissionSoundness
open VLean.Core VLean.CoreSoundness VLean.AdmissionRules
variable {tables : RecursorRows.Declarations}
open ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory

private theorem prefixGet {V : Type _} (z : V) (params xs : List V) {k b : Nat}
    (lt : b < params.length + k) :
    (params ++ xs.take k).getD b z = (params ++ xs).getD b z := by
  by_cases hp : b < params.length
  · simp [List.getD_eq_getElem?_getD,List.getElem?_append_left hp]
  · have hb : b - params.length < k := by omega
    simp [List.getD_eq_getElem?_getD,List.getElem?_append_right (Nat.le_of_not_lt hp),
      List.getElem?_take_of_lt hb]

-- A fitting parameter valuation places the free parameters in their
-- annotations. Each later field may also mention any earlier field. Its
-- value and well-denoted annotation come from the fit at that earlier
-- field, transported along the part of the frame its domain can read.
theorem parameterFieldTelescope {s : Store} {j : Inputs s} {reserved buses} (v : s.Valid j reserved buses)
    (providers : FieldRows s j) {block fs ds idx l erasable rank : Cell}
    (read : j.available (.familyFields block fs ds idx l erasable rank))
    (src : Core.Environment)
    (checks : ∀ i t q, j.available (.check i t q) → (Ranged q → q.val < rank.val) → Checked.Check src tables (s.term i) (s.term t))
    (reds : ∀ i t q, j.available (.red i t q) → (Ranged q → q.val < rank.val) → Checked.Red src tables (s.term i) (s.term t))
    {V : Type _} [ConLeche.SetTheory V] {env : ConLeche.Env} (m : EnvModel V env)
    (n : Names) (ag : CoreSoundness.Recursive.Agreements src tables n env) (r : Reindexing) (φ : ConLeche.Name → Nat)
    (nonprop : ∃ ψ, (level n (s.decodeLevel l)).eval ψ ≠ 0) (ps : List V)
    (shape : ∀ i a, (s.terms ds)[i]? = some a → Scoped r.available a ∧
      Frame r.depth (term n r.index a) ∧ (term n r.index a).fvarsBelow (ps.length+i) ∧
      ∀ leaf ∈ (term n r.index a).fvarLeaves,
        (leaf.1 < ps.length ∧ leaf.2.fvarsBelow ps.length ∧
          ps.getD leaf.1 empty ∈ˢ eval m.M φ (fun k => ps.getD k empty) ConLeche.ρ₀ leaf.2 ∧
          WellDenotedTy m.M φ (fun k => ps.getD k empty) ConLeche.ρ₀ leaf.2) ∨
        ∃ k prev, k < i ∧ leaf.1 = ps.length+k ∧ (s.terms ds)[k]? = some prev ∧ term n r.index prev = leaf.2) :
    let dom := fun (i : Nat) (xs _ : List V) => eval m.M φ (fun k => (ps ++ xs).getD k empty) ConLeche.ρ₀
      (term n r.index ((s.terms ds).getD i (.sort .zero)))
    TeleIn ((level n (s.decodeLevel l)).eval φ) (teleOfDom dom [] 0 (s.terms ds).length []) := by
  let domains := s.terms ds
  let exprAt := fun i => term n r.index (domains.getD i (.sort .zero))
  let frame := fun (xs : List V) (k : Nat) => (ps ++ xs).getD k empty
  let valAt := fun (i : Nat) (xs : List V) => eval m.M φ (frame xs) ConLeche.ρ₀ (exprAt i)
  let fit := fun (xs : List V) => ∀ i, i < xs.length → xs.getD i empty ∈ˢ valAt i (xs.take i)
  have key (i : Nat) (hi : i < domains.length) (xs : List V) (len : xs.length = i) (hx : fit xs) :
      WellDenotedTy m.M φ (frame xs) ConLeche.ρ₀ (exprAt i) ∧
        valAt i xs ∈ˢ (univ ((level n (s.decodeLevel l)).eval φ) : V) := by
    induction i using Nat.strongRecOn generalizing xs with
    | ind i ih =>
      let a := domains[i]
      have entry : domains[i]? = some a := List.getElem?_eq_getElem hi
      have atEq : exprAt i = term n r.index a := by
        simp [exprAt,List.getD_eq_getElem?_getD,entry]
      obtain ⟨sc,fr,_,leaves⟩ := shape _ _ entry
      have placed : FvarsOk m.M φ (frame xs) (term n r.index a) := by
        intro leaf mem
        rcases leaves leaf mem with ⟨hp,bounded,hm,hw⟩ | ⟨k,prev,lt,hk,hp,trans⟩
        · have agr (b : Nat) (hb : b < ps.length) : ps.getD b empty = frame xs b := by
            simp [frame,List.getD_eq_getElem?_getD,List.getElem?_append_left hb]
          rw [← agr _ hp,← eval_congr_σ agr _ bounded]
          exact ⟨hm,(WD_congr_σ agr _ bounded).mp hw.1,by rw [← eval_congr_σ agr _ bounded]; exact hw.2⟩
        · have prevEq : exprAt k = leaf.2 := by
            simpa [exprAt,domains,List.getD_eq_getElem?_getD,hp] using trans
          have fitPre : fit (xs.take k) := by
            intro b hb
            have small : b < k := by simpa [List.length_take,len,Nat.min_eq_left (Nat.le_of_lt lt)] using hb
            simp only [List.getD_eq_getElem?_getD,List.getElem?_take_of_lt small,List.take_take,Nat.min_eq_left (Nat.le_of_lt small)]
            simpa only [List.getD_eq_getElem?_getD] using hx b (by omega)
          have earlier := ih k lt (by omega) (xs.take k) (by simp [len,Nat.min_eq_left (Nat.le_of_lt lt)]) fitPre
          have small : (exprAt k).fvarsBelow (ps.length+k) := by
            simpa [exprAt,domains,List.getD_eq_getElem?_getD,hp] using (shape _ _ hp).2.2.1
          have agr (b : Nat) (hb : b < ps.length+k) : frame (xs.take k) b = frame xs b :=
            prefixGet _ _ _ hb
          have fieldVal : frame xs leaf.1 = xs.getD k empty := by
            simp [frame,hk,List.getD_eq_getElem?_getD,List.getElem?_append_right]
          rw [← prevEq,fieldVal]
          refine ⟨?_,(WD_congr_σ agr _ small).mp earlier.1.1,?_⟩
          · rw [← eval_congr_σ agr _ small]; exact hx k (by omega)
          · rw [← eval_congr_σ agr _ small]; exact earlier.1.2
      have den := fieldDenotation (familyFieldChecks v providers read a (List.mem_of_getElem? entry))
        src checks reds m n ag r φ sc fr _ placed nonprop
      simpa only [valAt,atEq] using den
  apply teleIn_teleOfDom
  intro xs hlen fitted
  simp only [Nat.zero_add,List.nil_append]
  exact (key xs.length hlen xs rfl (by simpa [fit,valAt,exprAt,domains,frame] using fitted)).2

-- In a constructor without parameters, reindex the openers from zero. The
-- recorded domain of each leaf must be the domain of that earlier opener.
-- These are syntactic conditions on the opened telescope. Fitting arguments
-- then place every leaf, also when a later field depends on an earlier one.
theorem fieldTelescopeSmall {s : Store} {j : Inputs s} {reserved buses} (v : s.Valid j reserved buses)
    (providers : FieldRows s j) {block fs ds idx l erasable rank : Cell}
    (read : j.available (.familyFields block fs ds idx l erasable rank))
    (src : Core.Environment)
    (checks : ∀ i t q, j.available (.check i t q) → (Ranged q → q.val < rank.val) → Checked.Check src tables (s.term i) (s.term t))
    (reds : ∀ i t q, j.available (.red i t q) → (Ranged q → q.val < rank.val) → Checked.Red src tables (s.term i) (s.term t))
    {V : Type _} [ConLeche.SetTheory V] {env : ConLeche.Env} (m : EnvModel V env)
    (n : Names) (ag : CoreSoundness.Recursive.Agreements src tables n env) (r : Reindexing) (φ : ConLeche.Name → Nat)
    (nonprop : (level n (s.decodeLevel l)).eval φ ≠ 0)
    (shape : ∀ i a, (s.terms ds)[i]? = some a → Scoped r.available a ∧
      Frame r.depth (term n r.index a) ∧ (term n r.index a).fvarsBelow i ∧
      ∀ leaf ∈ (term n r.index a).fvarLeaves, ∃ prev, leaf.1 < i ∧
        (s.terms ds)[leaf.1]? = some prev ∧ term n r.index prev = leaf.2) :
    let dom := fun (i : Nat) (xs _ : List V) => eval m.M φ (fun k => xs.getD k empty) ConLeche.ρ₀
      (term n r.index ((s.terms ds).getD i (.sort .zero)))
    TeleIn ((level n (s.decodeLevel l)).eval φ) (teleOfDom dom [] 0 (s.terms ds).length []) := by
  apply parameterFieldTelescope v providers read src checks reds m n ag r φ ⟨φ,nonprop⟩ []
  intro i a ha
  obtain ⟨sc,fr,bound,leaves⟩ := shape i a ha
  refine ⟨sc,fr,by simpa using bound,?_⟩
  intro leaf mem
  obtain ⟨prev,lt,hp,trans⟩ := leaves leaf mem
  exact Or.inr ⟨leaf.1,prev,lt,by simp,hp,trans⟩

end VLean.AdmissionSoundness
