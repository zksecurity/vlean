import Proof.AdmissionSoundness.FieldUniverses

set_option autoImplicit false
namespace VLean.AdmissionSoundness
open VLean.Core VLean.CoreSoundness VLean.AdmissionRules
variable {tables : RecursorRows.Declarations}
open ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory

private theorem containsHit {xs : List Expr} {x : Expr} {b : Bool} (h : Contains xs x b) :
    b = true → x ∈ xs := by
  induction h with
  | contains_nil => simp
  | contains_snoc p x t inner hit prev same ih =>
    intro h
    rcases Bool.or_eq_true_iff.mp h with yes | yes
    · simp [same yes]
    · exact List.mem_append_left _ (ih yes)

-- The erasability bit at a constructor is a fold over exactly its fields.
-- Occurrence is a positive ID hit, hence also equality of the decoded terms.
theorem erasableFieldChecks {s : Store} {j : Inputs s} {reserved buses} (v : s.Valid j reserved buses)
    (providers : FieldRows s j) {block fs ds idx l erasable rank : Cell}
    (read : j.available (.familyFields block fs ds idx l erasable rank)) :
    (s.terms fs).length = (s.terms ds).length ∧ IsBit erasable ∧
      (erasable = 1 → ∀ pair ∈ (s.terms fs).zip (s.terms ds), pair.1 ∈ s.terms idx ∨
        CheckedFieldSort s j pair.2 (fun u => u.isZero = true) rank.val) := by
  generalize he : (s.terms fs).length = size
  induction size using Nat.strongRecOn generalizing fs ds erasable rank with
  | ind size ih =>
    have row := providers _ _ _ _ _ _ _ read
    cases row <;> expose_names
    case family_fields_nil =>
      have efs := nilArray v (xs := fs) (by apply ‹s.allStored .exprArray _›; simp) (by assumption)
      have eds := nilArray v (xs := ds) (by apply ‹s.allStored .exprArray _›; simp) (by assumption)
      simp [← he,efs,eds,IsBit]
    case family_fields_prop | family_fields_snoc =>
      have eqf := snocArray v (xs := fs) (by apply ‹s.allStored .exprArray _›; simp) (by assumption)
      rw [‹(s.exprArray fs).prev = p›,‹(s.exprArray fs).entry = x›] at eqf
      have eqd := snocArray v (xs := ds) (by apply ‹s.allStored .exprArray _›; simp) (by assumption)
      rw [‹(s.exprArray ds).prev = previousDomains›,‹(s.exprArray ds).entry = A›] at eqd
      rw [eqf,List.length_append,List.length_singleton] at he
      have tail := ‹j.read (.familyFields ..)›.1
      obtain ⟨len,pbit,earlier⟩ := ih _ (by omega : (s.terms p).length < size) tail rfl
      have vis := ‹j.read (.contains idx x visible)›
      have vbit := v.occurrenceBits x idx visible (Or.inr (Or.inr (Or.inr vis.1)))
      have flag := (v.levels fieldLevel (by apply ‹s.allStored .level _›; simp)).2.2.2.1
      have zbit : IsBit (s.level fieldLevel).zero := by rw [flag]; split <;> simp [IsBit]
      have fold := ‹erasable = prefixErasable * bitOr (s.level fieldLevel).zero visible›
      have bits : IsBit erasable ∧ (erasable = 1 →
          prefixErasable = 1 ∧ ((s.level fieldLevel).zero = 1 ∨ visible = 1)) := by
        rcases pbit with h | h <;> rcases zbit with z | z <;> rcases vbit with y | y <;>
          simp +decide [fold,h,z,y,bitOr,IsBit]
      refine ⟨by simp [eqd,← he,len],bits.1,?_⟩
      intro one pair mem
      obtain ⟨prev,last⟩ := bits.2 one
      rw [eqf,eqd,List.zip_append len,List.zip_cons_cons,List.zip_nil_left,List.mem_append,List.mem_singleton] at mem
      rcases mem with mem | rfl
      · rcases earlier prev pair mem with hit | h
        · exact Or.inl hit
        · exact Or.inr (h.weaken (Nat.le_of_lt (earlierRank (fieldRank providers tail)
            ‹Ranged rank› ‹Lt28 premise0Rank rank›)))
      · rcases last with zero | hit
        · right
          have ok : (s.decodeLevel fieldLevel).isZero = true := by
            rw [flag] at zero
            split at zero
            · assumption
            · exact (of_decide_eq_false rfl zero).elim
          refine ⟨A,S,sortId,premise1Rank,s.decodeLevel fieldLevel,rfl,
            ‹j.read (.check A S premise1Rank)›.1,fun rq => earlierRank rq ‹Ranged rank› (by assumption),
            ?_,?_,ok⟩
          · have view := (v.expressions sortId (by apply ‹s.allStored .expr _›; simp)).1
            simp only [Store.exprView,‹(s.expr sortId).kind = 2›] at view
            exact ‹(s.expr sortId).x = fieldLevel› ▸ view.2
          · by_cases eq : S = sortId
            · exact Or.inl eq
            · exact Or.inr ⟨_,(‹S ≠ sortId → j.read _› eq).1,fun rq =>
                earlierRank rq ‹Ranged rank› (‹S ≠ sortId → Lt28 premise2Rank rank› eq)⟩
        · exact Or.inl (containsHit vis.2 (by simp [hit]))

-- At an erasable field the value is determined either by the supplied index
-- tuple or by proof irrelevance. In a non-indexed family only the second
-- alternative can occur. The same point works at every fitting frame.
theorem erasableFieldValues {s : Store} {j : Inputs s} {reserved buses} (v : s.Valid j reserved buses)
    (providers : FieldRows s j) {block fs ds idx l rank : Cell}
    (read : j.available (.familyFields block fs ds idx l 1 rank)) (x a : Expr)
    (entry : (x,a) ∈ (s.terms fs).zip (s.terms ds))
    (src : Core.Environment)
    (checks : ∀ i t q, j.available (.check i t q) → (Ranged q → q.val < rank.val) →
      Checked.Check src tables (s.term i) (s.term t))
    (reds : ∀ i t q, j.available (.red i t q) → (Ranged q → q.val < rank.val) →
      Checked.Red src tables (s.term i) (s.term t))
    {V : Type _} [ConLeche.SetTheory V] {env : ConLeche.Env} (m : EnvModel V env)
    (n : Names) (ag : CoreSoundness.Recursive.Agreements src tables n env) (r : Reindexing)
    (scope : Scoped r.available a) (frame : Frame r.depth (term n r.index a)) :
    x ∈ s.terms idx ∨ ∀ (φ : ConLeche.Name → Nat) (σ : Nat → V),
      FvarsOk m.M φ σ (term n r.index a) → ∀ value,
        value ∈ˢ eval m.M φ σ ConLeche.ρ₀ (term n r.index a) → value = pt := by
  rcases (erasableFieldChecks v providers read).2.2 rfl (x,a) entry with hit | h
  · exact Or.inl hit
  · right
    intro φ σ fits value hv
    obtain ⟨u,hz,_,mem⟩ := checkedFieldDenotation h src checks reds m n ag r φ scope frame σ fits
    rw [zeroLevel n φ u hz,univ_zero] at mem
    exact eq_pt_of_mem_univZero mem hv

-- At any Prop-valued universe instance, large elimination requires one
-- member and at most one minor. In the singleton case the group chain
-- consumed by this very seal must certify all the fields as erasable.
set_option maxHeartbeats 1500000 in
theorem largePropShape {s : Store} {j : Inputs s} {reserved buses} (v : s.Valid j reserved buses)
    {pubs : List Publication} (row : Admission s j pubs) {g : FamilyGroupContext} {recursive : Cell}
    (published : (⟨1,.free,.familyGroup g recursive⟩ : Publication) ∈ pubs)
    (large : g.large = 1) (n : Names) (φ : ConLeche.Name → Nat)
    (prop : (level n (s.decodeLevel g.level)).eval φ = 0) :
    (s.terms g.block).length = 1 ∧ ((s.terms g.minors).length = 0 ∨
      (s.terms g.minors).length = 1 ∧ ∃ ax d,
        j.available (.familyGroupChain g 1 1 ax recursive 1 d)) := by
  cases row <;> simp [MemberPublication.outputs] at published
  case adm_family_block =>
    expose_names
    obtain ⟨rfl,rfl⟩ := published
    subst g
    simp only at large prop ⊢
    have result := (v.levels l (by apply ‹s.allStored .level _›; simp)).2.2.2.2
    have flag : positive (s.decodeLevel l) = false := by
      cases eq : positive (s.decodeLevel l) with
      | false => rfl
      | true =>
        rw [readLevel] at prop
        have := positiveValue (fun i => φ (n.levelParam i)) _ eq
        omega
    rw [flag] at result
    have ec := (v.exprArrays block (by apply ‹s.allStored .exprArray _›; simp)).2.1
    have mc := (v.exprArrays minors (by apply ‹s.allStored .exprArray _›; simp)).2.1
    have chain := ‹j.read (.familyGroupChain _ (s.exprArray block).len (s.exprArray minors).len
      groupAxioms recursive groupErasable groupSpec)›.1
    have h := ‹large_1 = bitOr ..›
    rw [large,result] at h
    by_cases one : (s.exprArray block).len = 1
    · refine ⟨by rw [← ec,one]; rfl,?_⟩
      by_cases empty : (s.exprArray minors).len = 0
      · exact Or.inl (by rw [← mc,empty]; rfl)
      · by_cases single : (s.exprArray minors).len = 1
        · have e : groupErasable = 1 := by
            rcases ‹IsBit groupErasable› with e | e
            · simp +decide [bitOr,bit,one,single,e] at h
            · exact e
          refine Or.inr ⟨by rw [← mc,single]; rfl,groupAxioms,groupSpec,?_⟩
          simpa only [one,single,e] using chain
        · simp +decide [Fin.one_mul,Fin.zero_mul,bitOr,bit,one,empty,single] at h
    · simp +decide [Fin.zero_mul,bitOr,bit,one] at h

end VLean.AdmissionSoundness
