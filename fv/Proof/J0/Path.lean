import Proof.J0.Ports
import Proof.J0.Join
import Proof.Swirl.BabyBear
import Proof.Swirl.Row
import Proof.J0.Reference.Generated

set_option autoImplicit false
namespace VLean.J0
open Swirl

/-! ## One row of AIR 43

Columns: `step`, `done`, `i`, `r`, `dir`, then `context`, `current`, `sibling`,
`inner` and `out` of eight limbs each, from column 5. -/

/-- Eight consecutive cells starting at column `lo`. -/
private def cells (a : Array F) (lo : Nat) : Digest :=
  [cell a lo, cell a (lo + 1), cell a (lo + 2), cell a (lo + 3),
   cell a (lo + 4), cell a (lo + 5), cell a (lo + 6), cell a (lo + 7)]

/-- The digest `current + dir * (sibling - current)` limb by limb, the left child. -/
private def left (dir : F) (current sibling : Digest) : Digest :=
  List.zipWith (fun x y => x + dir * (y - x)) current sibling

/-- The events of a row, as `Generated.air43.interactions` produce them. -/
private def events (params : Array F) (r : Frame) : List Event :=
  let c := r.cur
  let l := left (cell c 4) (cells c 13) (cells c 21)
  [((82, [cell c 2, cell c 3] ++ cells c 13 ++ cells c 5), -(cell c 0 + cell c 1)),
   ((17, [cell c 3 - 1, 8]), cell c 0),
   ((2, cells params 0 ++ l ++ raw (cells params 0) (cells c 29)), cell c 0),
   ((2, cells c 29 ++ List.zipWith (· - ·) (List.zipWith (· + ·) (cells c 13) (cells c 21)) l ++
      raw (cells c 29) (cells c 37)), cell c 0),
   ((82, [cell c 2, cell c 3 - 1] ++ cells c 37 ++ cells c 5), cell c 0)]

private theorem air43_events (params : Array F) (r : Frame) :
    Generated.air43.interactions.map (emit params r) = events params r := rfl

private theorem air43_zeros (params : Array F) (r : Frame) :
    Generated.air43.zeros.map (total params r) =
      [cell r.cur 0 * (cell r.cur 0 - 1), cell r.cur 1 * (cell r.cur 1 - 1),
       (cell r.cur 0 + cell r.cur 1) * (cell r.cur 0 + cell r.cur 1 - 1),
       cell r.cur 0 * (cell r.cur 4 * (cell r.cur 4 - 1)),
       cell r.cur 1 * cell r.cur 4, cell r.cur 1 * cell r.cur 3] ++
      (List.range 8).flatMap fun j =>
        [cell r.cur 1 * (cell r.cur (13 + j) - cell r.cur (5 + j)),
         cell r.cur 1 * cell r.cur (21 + j), cell r.cur 1 * cell r.cur (29 + j),
         cell r.cur 1 * cell r.cur (37 + j)] := rfl

/-- A row is idle, a step with a direction bit, or the terminal row with
`r = 0` and `current = context`. -/
private theorem air43_row {params : Array F} {r : Frame} {out : List Event}
    (h : row Generated.air43 params r = some out) :
    out = events params r ∧
    ((cell r.cur 0 = 0 ∧ cell r.cur 1 = 0) ∨
     (cell r.cur 0 = 1 ∧ cell r.cur 1 = 0 ∧ (cell r.cur 4 = 0 ∨ cell r.cur 4 = 1)) ∨
     (cell r.cur 0 = 0 ∧ cell r.cur 1 = 1 ∧ cell r.cur 3 = 0 ∧ cells r.cur 13 = cells r.cur 5)) := by
  obtain ⟨hz, he⟩ := row_total h
  refine ⟨by rw [he, air43_events], ?_⟩
  have hz' : ∀ v ∈ Generated.air43.zeros.map (total params r), v = 0 := by
    simpa using hz
  rw [air43_zeros] at hz'
  have r8 : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := rfl
  simp only [r8, List.forall_mem_append, List.forall_mem_cons, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.mem_nil_iff, false_imp_iff, implies_true, and_true,
    Nat.reduceAdd] at hz'
  obtain ⟨⟨z0, z1, z2, z3, -, z5⟩, ⟨e0, -, -, -⟩, ⟨e1, -, -, -⟩, ⟨e2, -, -, -⟩, ⟨e3, -, -, -⟩,
    ⟨e4, -, -, -⟩, ⟨e5, -, -, -⟩, ⟨e6, -, -, -⟩, e7, -, -, -⟩ := hz'
  rcases babyBear_bit _ z0 with h0 | h0 <;> rcases babyBear_bit _ z1 with h1 | h1
  · exact .inl ⟨h0, h1⟩
  · refine .inr (.inr ⟨h0, h1, by grind, ?_⟩)
    simp only [cells, Nat.reduceAdd, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind
  · exact .inr (.inl ⟨h0, h1, babyBear_bit _ (by grind)⟩)
  · exfalso
    rw [h0, h1] at z2
    revert z2
    decide

theorem path_signed {params : Array F} {r : Frame} {out : List Event}
    (h : row Generated.air43 params r = some out) : Signed out [17, 2, 82] [82] := by
  obtain ⟨rfl, cases⟩ := air43_row h
  intro e he
  simp only [events, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases cases with ⟨h0, h1⟩ | ⟨h0, h1, -⟩ | ⟨h0, h1, -⟩ <;>
    rcases he with rfl | rfl | rfl | rfl | rfl <;> simp [h0, h1] <;> decide

/-! ## What a live row says about its request -/

/-- What a row that receives a request for `msg` on the path bus does: it ends
the walk on a digest equal to the root, or it takes one step with its two
compressions and sends the request for the next rank. -/
private inductive Moves (s : Setup) (out : List Event) (msg : List F) : Prop
  | stop (i : F) (x : Digest) : x.length = 8 → msg = [i, 0] ++ x ++ x → Moves s out msg
  | down (i k : F) (x t sib mid o : Digest) (dir : Bool) :
      x.length = 8 → t.length = 8 → sib.length = 8 → mid.length = 8 → o.length = 8 →
      msg = [i, k] ++ x ++ t →
      Sent out 17 [k - 1, 8] →
      Sent out 2 (s.node ++ (if dir then sib else x) ++ raw s.node mid) →
      Sent out 2 (mid ++ (if dir then x else sib) ++ raw mid o) →
      Sent out 82 ([i, k - 1] ++ o ++ t) → Moves s out msg

private theorem cells_node {s : Setup} (size : s.Sized) : cells s.params 0 = s.node := by
  obtain ⟨n, e⟩ := s
  obtain ⟨hn, -⟩ := size
  match n, hn with
  | [_, _, _, _, _, _, _, _], _ => rfl

private theorem left_zero {d : F} (hd : d = 0) :
    ∀ xs ys : Digest, xs.length = ys.length → left d xs ys = xs
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    have ih := left_zero hd xs ys (by simpa using h)
    simp only [left, List.zipWith_cons_cons, List.cons.injEq] at ih ⊢
    exact ⟨by grind, ih⟩

private theorem left_one {d : F} (hd : d = 1) :
    ∀ xs ys : Digest, xs.length = ys.length → left d xs ys = ys
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    have ih := left_one hd xs ys (by simpa using h)
    simp only [left, List.zipWith_cons_cons, List.cons.injEq] at ih ⊢
    exact ⟨by grind, ih⟩

private theorem add_sub_left :
    ∀ xs ys : Digest, xs.length = ys.length →
      List.zipWith (· - ·) (List.zipWith (· + ·) xs ys) xs = ys
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    have ih := add_sub_left xs ys (by simpa using h)
    simp only [List.zipWith_cons_cons, List.cons.injEq] at ih ⊢
    exact ⟨by grind, ih⟩

private theorem add_sub_right :
    ∀ xs ys : Digest, xs.length = ys.length →
      List.zipWith (· - ·) (List.zipWith (· + ·) xs ys) ys = xs
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    have ih := add_sub_right xs ys (by simpa using h)
    simp only [List.zipWith_cons_cons, List.cons.injEq] at ih ⊢
    exact ⟨by grind, ih⟩

private theorem air43_moves {s : Setup} (size : s.Sized) {r : Frame} {out : List Event}
    (h : row Generated.air43 s.params r = some out) {msg : List F} (rcv : Received out 82 msg) :
    Moves s out msg := by
  obtain ⟨rfl, cases⟩ := air43_row h
  simp only [events, Received, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false,
    cells_node size] at rcv
  have n1 : (-1 : F) ≠ 1 := by decide
  have n0 : (-1 : F) ≠ 0 := by decide
  have nz : (-1 : F) ≠ -0 := by decide
  have lens : (cells r.cur 13).length = (cells r.cur 21).length := rfl
  rcases cases with ⟨h0, h1⟩ | ⟨h0, h1, hd⟩ | ⟨h0, h1, h3, hD⟩
  · simp [h0, h1, n0, nz] at rcv
  · simp [h0, h1, n1] at rcv
    rcases hd with hd | hd
    · refine .down (cell r.cur 2) (cell r.cur 3) (cells r.cur 13) (cells r.cur 5)
        (cells r.cur 21) (cells r.cur 29) (cells r.cur 37) false
        rfl rfl rfl rfl rfl (by simp [rcv]) ?_ ?_ ?_ ?_
      · simp [Sent, events, h0]
      · simp [Sent, events, h0, cells_node size, left_zero hd _ _ lens]
      · simp [Sent, events, h0, left_zero hd _ _ lens, add_sub_left _ _ lens]
      · simp [Sent, events, h0]
    · refine .down (cell r.cur 2) (cell r.cur 3) (cells r.cur 13) (cells r.cur 5)
        (cells r.cur 21) (cells r.cur 29) (cells r.cur 37) true
        rfl rfl rfl rfl rfl (by simp [rcv]) ?_ ?_ ?_ ?_
      · simp [Sent, events, h0]
      · simp [Sent, events, h0, cells_node size, left_one hd _ _ lens]
      · simp [Sent, events, h0, left_one hd _ _ lens, add_sub_right _ _ lens]
      · simp [Sent, events, h0]
  · simp [h0, h1, n0] at rcv
    exact .stop (cell r.cur 2) (cells r.cur 13) rfl (by simp [rcv, h3, hD])

/-! ## Induction on the rank -/

private theorem rank_step (k : F) (h : (k - 1).val < 256) : k.val = (k - 1).val + 1 := by
  have := k.isLt
  simp [Fin.sub_def] at h ⊢
  omega

private theorem path_induction {log : Log} {s : Setup} {es : List Event}
    (size : s.Sized) (logged : s.Logged log) (bytes : ByteOK es) (hash : HashOK log es)
    (src : ∀ msg, Sent es 82 msg → ∃ out : List Event, (∀ e ∈ out, e ∈ es) ∧ Moves s out msg) :
    PathOK log es := by
  have key : ∀ n : Nat, ∀ (i k : F) (x t : Digest), k.val = n → x.length = 8 → t.length = 8 →
      Sent es 82 ([i, k] ++ x ++ t) →
      ∃ p : Path, p.length = k.val ∧ k.val ≤ 256 ∧ Fold log x p t := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro i k x t hk hx ht sent
      obtain ⟨out, sub, mv⟩ := src _ sent
      cases mv with
      | stop i' x' hx' eq =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at eq
        obtain ⟨rfl, hk0, e⟩ := eq
        obtain ⟨rfl, rfl⟩ := List.append_inj e (by omega)
        subst hk0
        exact ⟨[], by simp, by simp, .done⟩
      | down i' k' x' t' sib mid o dir hx' ht' hs hm ho eq b h1 h2 h3 =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at eq
        obtain ⟨rfl, rfl, e⟩ := eq
        obtain ⟨rfl, rfl⟩ := List.append_inj e (by omega)
        have byte := bytes _ (sub _ b)
        have rank := rank_step k byte
        have c1 := hash _ _ _ (by simp [size.1]) (by split <;> assumption) hm (sub _ h1)
        have c2 := hash _ _ _ hm (by split <;> assumption) ho (sub _ h2)
        obtain ⟨p, len, -, f⟩ := ih (k - 1).val (by omega) i (k - 1) o t rfl ho ht (sub _ h3)
        exact ⟨⟨dir, sib⟩ :: p, by simp [len]; omega, by omega, logged.fold_cons ⟨mid, c1, c2⟩ f⟩
  intro i k x t hx ht sent
  exact key _ i k x t rfl hx ht sent

theorem path_sound {s : Setup} {log : Log} {es : List Event} (size : s.Sized)
    (logged : s.Logged log) (bytes : ByteOK es) (hash : HashOK log es)
    (src : Source Generated.air43 45 82 s es) : PathOK log es :=
  path_induction size logged bytes hash fun msg sent =>
    let ⟨_, out, _, h, rcv, sub⟩ := src msg sent
    ⟨out, sub, air43_moves size h rcv⟩

end VLean.J0
