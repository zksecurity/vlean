import ConLeche.Model.Env.Lfp

set_option autoImplicit false
namespace VLean.Core.Families
open ConLeche.Model ConLeche.SetModel ConLeche.SetTheory ConLeche.SetTheory.Tower

/-- After fixing the parameters, an ordinary field reads its type from
the prefix of fields, and a first-order recursive field reads a named
component and index of the candidate. -/
inductive FibreTele (V : Type _) : Nat → Type _ where
  | nil : FibreTele V 0
  | ordinary {n : Nat} (type : V) (tail : V → FibreTele V n) : FibreTele V (n+1)
  | recursive {n : Nat} (member : Nat) (index : V) (tail : V → FibreTele V n) : FibreTele V (n+1)

variable {V : Type _} [ConLeche.SetTheory V]

noncomputable def FibreTele.realize (Y : Nat → V) : ∀ {n : Nat}, FibreTele V n → TeleS V n
  | _, .nil => .nil
  | _, .ordinary A tail => .cons A fun x => (tail x).realize Y
  | _, .recursive c i tail => .cons (app (Y c) i) fun x => (tail x).realize Y

def FibreTele.valid (k : Nat) (I X : Nat → V) : ∀ {n : Nat}, FibreTele V n → Prop
  | _, .nil => True
  | _, .ordinary A tail => ∀ x, x ∈ˢ A → (tail x).valid k I X
  | _, .recursive c i tail => c < k ∧ i ∈ˢ I c ∧
      ∀ x, x ∈ˢ app (X c) i → (tail x).valid k I X

def FibreTele.edges : ∀ {n : Nat}, FibreTele V n → List V → List (Nat × V × V)
  | _, .nil, _ | _, _, [] => []
  | _, .ordinary _ rest, x :: xs => (rest x).edges xs
  | _, .recursive c i rest, x :: xs => (c,i,x) :: (rest x).edges xs

abbrev RestsIn (k : Nat) (I Y : Nat → V) (edge : Nat × V × V) : Prop :=
  edge.1 < k ∧ edge.2.1 ∈ˢ I edge.1 ∧ edge.2.2 ∈ˢ app (Y edge.1) edge.2.1

theorem FibreTele.edgesValid {k : Nat} {I X : Nat → V} {n : Nat} (shape : FibreTele V n)
    (valid : shape.valid k I X) {xs : List V} (fit : FitsS (shape.realize X) xs) :
    ∀ edge ∈ shape.edges xs, RestsIn k I X edge := by
  induction shape generalizing xs with
  | nil => simp [FibreTele.edges]
  | ordinary A next ih =>
    cases xs with
    | nil => simp [FibreTele.edges]
    | cons a xs =>
      exact ih a (valid a (FitsS_cons.mp fit).1) (FitsS_cons.mp fit).2
  | recursive c i next ih =>
    cases xs with
    | nil => simp [FibreTele.edges]
    | cons a xs =>
      intro edge mem
      rcases List.mem_cons.mp mem with rfl | rest
      · exact ⟨valid.1,valid.2.1,(FitsS_cons.mp fit).1⟩
      · exact ih a (valid.2.2 a (FitsS_cons.mp fit).1) (FitsS_cons.mp fit).2 _ rest

theorem FibreTele.fitsOfEdges {X Y : Nat → V} {n : Nat} (shape : FibreTele V n)
    {xs : List V} (fit : FitsS (shape.realize X) xs)
    (keep : ∀ edge ∈ shape.edges xs, edge.2.2 ∈ˢ app (Y edge.1) edge.2.1) :
    FitsS (shape.realize Y) xs := by
  induction shape generalizing xs with
  | nil => exact fit
  | ordinary A next ih =>
    cases xs with
    | nil => exact False.elim (Nat.noConfusion fit.length_eq)
    | cons a xs =>
      exact FitsS_cons.mpr ⟨(FitsS_cons.mp fit).1,ih a (FitsS_cons.mp fit).2 keep⟩
  | recursive c i next ih =>
    cases xs with
    | nil => exact False.elim (Nat.noConfusion fit.length_eq)
    | cons a xs =>
      exact FitsS_cons.mpr ⟨keep (c,i,a) List.mem_cons_self,
        ih a (FitsS_cons.mp fit).2 (fun z hz => keep z (List.mem_cons_of_mem _ hz))⟩

private noncomputable def edgeIndex (a : V) : Nat :=
  open Classical in
  if h : ∃ n, (vnat n : V) = a then Classical.choose h else 0

private theorem edgeIndex_at (n : Nat) : edgeIndex (vnat n : V) = n := by
  let h : ∃ j, (vnat j : V) = vnat n := ⟨n,rfl⟩
  unfold edgeIndex
  rw [dif_pos h]
  exact vnat_inj (Classical.choose_spec h)

/-- Finite first-order field dependencies give accessibility, even for
dependent fields and multiple target classes. -/
theorem firstOrderFitAcc (D : LfpDatum V) (φ : ConLeche.Name → Nat) (ps : List V)
    (views : ∀ c j, FibreTele V (D.nF c j))
    (valid : ∀ X, InTupleSpace (D.w φ) D.N (D.idx φ ps) X →
      ∀ c, c < D.N → ∀ j, j < D.nctors c → (views c j).valid D.N (D.idx φ ps) X)
    (read : ∀ X, InTupleSpace (D.w φ) D.N (D.idx φ ps) X → ∀ c, c < D.N →
      ∀ j, j < D.nctors c → ∀ xs, FitsS (D.fields φ c j ps (D.holes φ ps X)) xs ↔
        FitsS ((views c j).realize X) xs)
    (result : ∀ X Y, InTupleSpace (D.w φ) D.N (D.idx φ ps) X → InTupleSpace (D.w φ) D.N (D.idx φ ps) Y →
      ∀ c, c < D.N → ∀ j, j < D.nctors c → ∀ xs,
        D.resIdx φ c j ps (D.holes φ ps X) xs = D.resIdx φ c j ps (D.holes φ ps Y) xs) :
    ∃ A, (D.w φ ≠ 0 → A ∈ˢ (tg (D.w φ) : V)) ∧ D.FitAcc φ ps A := by
  refine ⟨omega,fun h => ?_,?_⟩
  · have eq : D.w φ = (D.w φ - 1) + 1 := by omega
    rw [eq]
    exact omega_mem_tg_succ _
  · intro X hX c hc t j xs fit
    let es := (views c j).edges xs
    let labels : V := sep omega (fun a => ∃ i : Fin es.length, (vnat i.val : V) = a)
    let dep (a : V) := es.getD (edgeIndex a) (0,empty,empty)
    have actual := (read X hX c hc j fit.1 xs).mp fit.2.1
    have lookup (i : Fin es.length) : dep (vnat i.val) = es[i.val] := by
      simp only [dep,edgeIndex_at,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem i.isLt,Option.getD_some]
    have label (i : Fin es.length) : (vnat i.val : V) ∈ˢ labels :=
      mem_sep.mpr ⟨vnat_mem_omega _,i,rfl⟩
    refine ⟨labels,dep,fun _ a => (mem_sep.mp a).1,?_,?_⟩
    · intro a ha
      obtain ⟨_,i,rfl⟩ := mem_sep.mp ha
      rw [lookup]
      exact (views c j).edgesValid (valid X hX c hc j fit.1) actual _ (List.getElem_mem i.isLt)
    · intro Y hY keeps
      refine ⟨fit.1,(read Y hY c hc j fit.1 xs).mpr ((views c j).fitsOfEdges actual ?_),?_,?_⟩
      · intro edge mem
        obtain ⟨i,hi,eq⟩ := List.getElem_of_mem mem
        have h := (keeps (vnat i) (label ⟨i,hi⟩)).2.2
        rw [lookup ⟨i,hi⟩,eq] at h
        exact h
      · rw [← result X Y hX hY c hc j fit.1]
        exact fit.2.2.1
      · intro k hk
        rw [← result X Y hX hY c hc j fit.1]
        exact fit.2.2.2 k hk

end VLean.Core.Families
