import Proof.CoreSoundness.BaseInduction
import Proof.CoreSoundness.Agreements.Environment
import Proof.CoreSoundness.Binders

set_option autoImplicit false

namespace VLean.CoreSoundness

open VLean.Core

theorem lookupExpr {xs : List Expr} {i : Nat} {e : Expr} (h : Get xs i e) :
    xs[i]? = some e := by
  induction h with
  | get_last p x i len => simp at len; subst i; simp
  | get_prev p x tail i before entry ih =>
    simp at before; rw [List.getElem?_append, ite_eq_left before, ih]

theorem getOfLookup {xs : List Expr} {i : Nat} {e : Expr} (h : xs[i]? = some e) : Get xs i e := by
  rw [← List.reverse_reverse xs] at h ⊢
  generalize xs.reverse = rev at h ⊢
  induction rev with
  | nil => simp at h
  | cons x rev ih =>
    let xs := rev.reverse
    rw [List.reverse_cons] at h ⊢
    change (xs ++ [x])[i]? = some e at h
    change Get (xs ++ [x]) i e
    have bound := (List.getElem?_eq_some_iff.mp h).1
    simp at bound
    by_cases lt : i < xs.length
    · exact .get_prev xs _ _ _ (by simp; omega) (ih (by simpa only [List.getElem?_append,ite_eq_left lt] using h))
    · obtain rfl : i = xs.length := by omega
      obtain rfl : x = e := by simpa using h
      exact .get_last xs _ _ (by simp)

theorem boundedTerm (names : Names) (r : Nat → Nat) (e : Expr) :
    (term names r e).bvarBound = e.lbr := by
  induction e <;> simp_all [term, ConLeche.Expr.bvarBound, Expr.lbr, Nat.max_assoc]

theorem substClosed (xs : List Expr) (e : Expr) (mem : e ∈ xs) :
    e.lbr ≤ arrayLbr xs := by
  induction xs with
  | nil => cases mem
  | cons a xs ih =>
    rcases List.mem_cons.mp mem with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

theorem substitutionAgreement (names : Names) (index : Nat → Nat) (e out : Expr) (xs : List Expr)
    (k : Nat) (h : Inst e xs k out) : term names index out =
      (term names index e).instantiateList (xs.map (term names index)) k := by
  have skip (e : Expr) (k : Nat) (b : e.lbr ≤ k) :
      (term names index e).instantiateList (xs.map (term names index)) k = term names index e :=
    ConLeche.Expr.instantiateList_eq_self
      (ConLeche.Expr.looseBVarsBounded_iff.mpr ((boundedTerm names index e).symm ▸ b))
  induction h with
  | inst_skip e xs k _ b =>
    exact (ConLeche.Expr.instantiateList_eq_self
      (ConLeche.Expr.looseBVarsBounded_iff.mpr ((boundedTerm names index e).symm ▸ b))).symm
  | inst_var i x xs k closed cutoff inside entry =>
    have eq := List.getElem?_eq_some_iff.mp (lookupExpr entry)
    have mem : x ∈ xs := eq.2 ▸ List.getElem_mem eq.1
    have le := substClosed xs x mem
    simp only [term, ConLeche.Expr.instantiateList, Nat.not_lt_of_ge cutoff, ite_false,
      List.length_map, inside, dite_true, List.getElem_map, eq.2]
    symm
    apply ConLeche.Expr.instantiateList_eq_self
    rw [ConLeche.Expr.looseBVarsBounded_iff, boundedTerm]
    omega
  | _ => simp_all [term, ConLeche.Expr.instantiateList]

theorem instOne {e x o : Expr} {k : Nat} (h : Inst e [x] k o) (n : Names) (r : Nat → Nat) :
    term n r o = (term n r e).instantiate1 (term n r x) k := by
  simpa [ConLeche.Expr.instantiateList_cons, ConLeche.Expr.instantiateList_nil] using
    substitutionAgreement n r e o [x] k h

theorem substScope {e out : Expr} {xs : List Expr} {k : Nat} (h : Inst e xs k out)
    (P : Nat → Prop) (se : Scoped P e) (ss : ∀ x ∈ xs, Scoped P x) : Scoped P out := by
  induction h <;> simp_all [Scoped]
  case inst_var x _ _ _ _ _ entry =>
    exact ss x (List.mem_of_getElem? (lookupExpr entry))

theorem openAt (w : World) (n : Names) {b a o : Expr} {d : Nat} (h : Inst b [.fvar d a] 0 o)
    (sb : Scoped w.available b) (sa : Scoped w.available a) (fb : b.fvb ≤ d) (fa : a.fvb ≤ d) :
    term n (w.bind d).index o = (term n w.index b).instantiate1 (.fvar w.depth (term n w.index a)) ∧
    Scoped (w.bind d).available o := by
  constructor
  · rw [instOne h]; simp [World.bind, term, termExtend b sb fb, termExtend a sa fa, extend]
  · apply substScope h _ (scopedBind w b sb fb)
    simpa using (show Scoped (w.bind d).available (.fvar d a) from
      ⟨Or.inr rfl, fa, scopedBind w a sa fa⟩)

private theorem absSkip (names : Names) (r : Nat → Nat) (depth target k : Nat) (e : Expr)
    (b : e.fvb ≤ depth) (below : ∀ i < depth, r i ≠ target) :
    (term names r e).abstract1 target k = term names r e := by
  induction e generalizing k <;> simp_all [term, ConLeche.Expr.abstract1, Expr.fvb, Nat.max_le]
  case fvar i _ _ => exact below i (by omega)

theorem abstractMapped (n : Names) {d k : Nat} {e a out : Expr} (h : Abs e [.fvar d a] d k out)
    (r : Nat → Nat) (bound : out.fvb ≤ d) (unique : ∀ i < d, r i ≠ r d) :
    term n r out = (term n r e).abstract1 (r d) k := by
  generalize hs : [Expr.fvar d a] = xs at h
  induction h generalizing a with
  | abs_skip e _ _ k _ b => exact (absSkip n r _ _ k e b unique).symm
  | abs_hit i j t xs d k _ lookup =>
    rw [← hs] at lookup
    have eq := lookupExpr lookup
    cases j with
    | zero => simp at eq; obtain ⟨rfl,rfl⟩ := eq; simp [term, ConLeche.Expr.abstract1]
    | succ j => simp at eq
  | abs_keep i t xs d k _ =>
    have lt : i < d := bound
    simp [term, ConLeche.Expr.abstract1, unique i lt]
  | _ => simp_all [term, ConLeche.Expr.abstract1, Expr.fvb, Nat.max_le] <;> grind

theorem singletonAbstraction (names : Names) (d k : Nat) (e a out : Expr)
    (h : Abs e [.fvar d a] d k out) (bound : out.fvb ≤ d) :
    term names id out = (term names id e).abstract1 d k :=
  abstractMapped names h id bound (fun _ lt => Nat.ne_of_lt lt)

private theorem scopeEntry {xs : List Expr} {d j i : Nat} {t : Expr} (sc : AbstractionScope xs d)
    (entry : xs[j]? = some (.fvar i t)) : d ≤ i ∧ i + j + 1 = d + xs.length := by
  induction sc generalizing j with
  | nil => simp at entry
  | snoc p base a _ ih =>
    rw [List.getElem?_append] at entry
    split at entry
    · have h := ih entry
      simp only [List.length_append, List.length_cons, List.length_nil] <;> omega
    · obtain ⟨inRange,_⟩ := List.getElem?_eq_some_iff.mp entry
      simp only [List.length_cons, List.length_nil] at inRange
      have off : j - p.length = 0 := by omega
      simp [off] at entry
      obtain ⟨rfl,rfl⟩ := entry
      simp; omega

private theorem rangeSkip (names : Names) (d k cursor : Nat) (e : Expr) (b : e.fvb ≤ d) :
    (term names id e).abstractRange d k cursor = term names id e := by
  induction e generalizing cursor <;> simp_all [term, ConLeche.Expr.abstractRange, Expr.fvb, Nat.max_le]
  case fvar i _ _ => omega

theorem rangeAbstraction (names : Names) (d k : Nat) (e out : Expr) (xs : List Expr)
    (h : Abs e xs d k out) (bound : out.fvb ≤ d) :
    term names id out = (term names id e).abstractRange d xs.length k := by
  induction h with
  | abs_skip e xs d k _ b => exact (rangeSkip _ _ _ _ e b).symm
  | abs_hit i j t xs d k sc ent =>
    have ⟨lo, idx⟩ := scopeEntry sc (lookupExpr ent)
    have hi : i < d + xs.length := by omega
    simp [term,ConLeche.Expr.abstractRange,lo,hi]
    omega
  | abs_keep i t xs d k _ =>
    have lt : i < d := bound
    simp [term,ConLeche.Expr.abstractRange,Nat.not_le_of_lt lt]
  | _ => simp_all [term,ConLeche.Expr.abstractRange,Expr.fvb,Nat.max_le]

theorem spineAgreement (names : Names) (index : Nat → Nat) (e head : Expr) (xs : List Expr)
    (h : Spine e head xs) : (term names index e).getAppFn = term names index head ∧
      (term names index e).getAppArgs = xs.map (term names index) := by
  induction h with
  | spine_head e head => cases e <;> simp_all [term, ConLeche.Expr.getAppFn, ConLeche.Expr.getAppArgs]
  | spine_app _ _ _ _ _ ih => simp [term, ConLeche.Expr.getAppFn, ConLeche.Expr.getAppArgs, ih]

end VLean.CoreSoundness
