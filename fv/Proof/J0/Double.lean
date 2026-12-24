/-
The Double rows of AIR 42 (`DoubleAir`, crates/vlean-link/src/air.rs) and the
induction over their rank.

The statements concern only the generated AIR. Column layout of the row:
`step, done, r, dir`, then `before`, `after`, `a`, `b`, `sibling`, `m0`, `m1`,
`o0`, `o1` with eight limbs each. A live row receives
`(r, a, b, before, after)`. A step row looks up the byte `r - 1` and both
levels of the shared path node, and sends `(r - 1, o0, o1, before, after)`.
-/
import Proof.J0.Ports
import Proof.J0.Join
import Proof.Swirl.BabyBear
import Proof.Swirl.Row
import Proof.J0.Reference.Generated

set_option autoImplicit false
namespace VLean.J0
open Swirl

/-! ## Reading a row -/

/-- The eight limbs starting at column `o`. -/
private def limbs (c : Array F) (o : Nat) : Digest := (List.range 8).map fun j => cell c (o + j)

private theorem limbs_length (c : Array F) (o : Nat) : (limbs c o).length = 8 := by
  simp [limbs]

private theorem limbs_node {s : Setup} (size : s.Sized) : limbs s.params 0 = s.node := by
  obtain ⟨hn, he⟩ := size
  apply List.ext_getElem?
  intro i
  by_cases hi : i < 8
  · simp [limbs, cell, Setup.params, hi, List.getElem?_append_left, hn]
  · have : s.node[i]? = none := by simp; omega
    simp [limbs, cell, Setup.params, hi, this]

/-- The ordered children of a path node: `left = a + dir * (sibling - a)`. -/
private def mixL (d : F) (a s : Digest) : Digest :=
  List.zipWith (fun a s => a + d * (s - a)) a s

/-- `right = a + sibling - left`. -/
private def mixR (d : F) (a s : Digest) : Digest :=
  List.zipWith (fun a s => (a + s) - (a + d * (s - a))) a s

/-- The row's registers, in the order of the generated AIR. -/
private theorem events (params : Array F) (r : Frame) :
    Generated.air42.interactions.map (emit params r) =
    [ ((84, cell r.cur 2 :: (limbs r.cur 20 ++ limbs r.cur 28 ++ limbs r.cur 4 ++ limbs r.cur 12)),
        -(cell r.cur 0 + cell r.cur 1)),
      ((17, [cell r.cur 2 - 1, 8]), cell r.cur 0),
      ((2, limbs params 0 ++ mixL (cell r.cur 3) (limbs r.cur 20) (limbs r.cur 36) ++
          raw (limbs params 0) (limbs r.cur 44)), cell r.cur 0),
      ((2, limbs r.cur 44 ++ mixR (cell r.cur 3) (limbs r.cur 20) (limbs r.cur 36) ++
          raw (limbs r.cur 44) (limbs r.cur 60)), cell r.cur 0),
      ((2, limbs params 0 ++ mixL (cell r.cur 3) (limbs r.cur 28) (limbs r.cur 36) ++
          raw (limbs params 0) (limbs r.cur 52)), cell r.cur 0),
      ((2, limbs r.cur 52 ++ mixR (cell r.cur 3) (limbs r.cur 28) (limbs r.cur 36) ++
          raw (limbs r.cur 52) (limbs r.cur 68)), cell r.cur 0),
      ((84, (cell r.cur 2 - 1) ::
          (limbs r.cur 60 ++ limbs r.cur 68 ++ limbs r.cur 4 ++ limbs r.cur 12)), cell r.cur 0)] :=
  rfl

private theorem row_events {params : Array F} {r : Frame} {out : List Event}
    (h : row Generated.air42 params r = some out) :
    out = [ ((84, cell r.cur 2 :: (limbs r.cur 20 ++ limbs r.cur 28 ++ limbs r.cur 4 ++ limbs r.cur 12)),
        -(cell r.cur 0 + cell r.cur 1)),
      ((17, [cell r.cur 2 - 1, 8]), cell r.cur 0),
      ((2, limbs params 0 ++ mixL (cell r.cur 3) (limbs r.cur 20) (limbs r.cur 36) ++
          raw (limbs params 0) (limbs r.cur 44)), cell r.cur 0),
      ((2, limbs r.cur 44 ++ mixR (cell r.cur 3) (limbs r.cur 20) (limbs r.cur 36) ++
          raw (limbs r.cur 44) (limbs r.cur 60)), cell r.cur 0),
      ((2, limbs params 0 ++ mixL (cell r.cur 3) (limbs r.cur 28) (limbs r.cur 36) ++
          raw (limbs params 0) (limbs r.cur 52)), cell r.cur 0),
      ((2, limbs r.cur 52 ++ mixR (cell r.cur 3) (limbs r.cur 28) (limbs r.cur 36) ++
          raw (limbs r.cur 52) (limbs r.cur 68)), cell r.cur 0),
      ((84, (cell r.cur 2 - 1) ::
          (limbs r.cur 60 ++ limbs r.cur 68 ++ limbs r.cur 4 ++ limbs r.cur 12)), cell r.cur 0)] :=
  (row_total h).2.trans (events params r)

/-! ## What the constraints give -/

private theorem fin_sub_eq_zero (a b : F) (h : a - b = 0) : a = b := by grind

private theorem row_bits {params : Array F} {r : Frame} {out : List Event}
    (h : row Generated.air42 params r = some out) :
    (cell r.cur 0 = 0 ∨ cell r.cur 0 = 1) ∧ (cell r.cur 1 = 0 ∨ cell r.cur 1 = 1) ∧
    (cell r.cur 0 + cell r.cur 1 = 0 ∨ cell r.cur 0 + cell r.cur 1 = 1) ∧
    (cell r.cur 0 = 1 → cell r.cur 3 = 0 ∨ cell r.cur 3 = 1) ∧
    (cell r.cur 1 = 1 → cell r.cur 2 = 0 ∧ limbs r.cur 20 = limbs r.cur 4 ∧
      limbs r.cur 28 = limbs r.cur 12) := by
  obtain ⟨hz, -⟩ := row_total h
  have z0 : cell r.cur 0 * (cell r.cur 0 - 1) = 0 :=
    hz (.mul (.cur 0) (.sub (.cur 0) (.lit 1))) (by decide)
  have z1 : cell r.cur 1 * (cell r.cur 1 - 1) = 0 :=
    hz (.mul (.cur 1) (.sub (.cur 1) (.lit 1))) (by decide)
  have z2 : (cell r.cur 0 + cell r.cur 1) * (cell r.cur 0 + cell r.cur 1 - 1) = 0 :=
    hz (.mul (.add (.cur 0) (.cur 1)) (.sub (.add (.cur 0) (.cur 1)) (.lit 1))) (by decide)
  have z3 : cell r.cur 0 * (cell r.cur 3 * (cell r.cur 3 - 1)) = 0 :=
    hz (.mul (.cur 0) (.mul (.cur 3) (.sub (.cur 3) (.lit 1)))) (by decide)
  have z5 : cell r.cur 1 * cell r.cur 2 = 0 := hz (.mul (.cur 1) (.cur 2)) (by decide)
  have za : ∀ j, j < 8 → cell r.cur 1 * (cell r.cur (20 + j) - cell r.cur (4 + j)) = 0 :=
    fun j hj => hz (.mul (.cur 1) (.sub (.cur (20 + j)) (.cur (4 + j))))
      (by have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
          rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
  have zb : ∀ j, j < 8 → cell r.cur 1 * (cell r.cur (28 + j) - cell r.cur (12 + j)) = 0 :=
    fun j hj => hz (.mul (.cur 1) (.sub (.cur (28 + j)) (.cur (12 + j))))
      (by have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
          rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
  refine ⟨babyBear_bit _ z0, babyBear_bit _ z1, babyBear_bit _ z2, ?_, ?_⟩
  · intro h0
    rw [h0] at z3
    rcases (babyBear_mul_eq_zero _ _).mp z3 with h | h
    · exact absurd h (by decide)
    · exact babyBear_bit _ h
  · intro h1
    rw [h1] at z5 za zb
    refine ⟨?_, ?_, ?_⟩
    · rcases (babyBear_mul_eq_zero _ _).mp z5 with h | h
      · exact absurd h (by decide)
      · exact h
    · apply List.map_congr_left
      intro j hj
      have := za j (List.mem_range.mp hj)
      rcases (babyBear_mul_eq_zero _ _).mp this with h | h
      · exact absurd h (by decide)
      · exact fin_sub_eq_zero _ _ h
    · apply List.map_congr_left
      intro j hj
      have := zb j (List.mem_range.mp hj)
      rcases (babyBear_mul_eq_zero _ _).mp this with h | h
      · exact absurd h (by decide)
      · exact fin_sub_eq_zero _ _ h

private theorem neg_one_ne_zero : (-1 : F) ≠ 0 := by decide
private theorem neg_one_ne_one : (-1 : F) ≠ 1 := by decide

theorem double_signed {params : Array F} {r : Frame} {out : List Event}
    (h : row Generated.air42 params r = some out) : Signed out [17, 2, 84] [84] := by
  obtain ⟨b0, b1, b2, -⟩ := row_bits h
  rw [row_events h]
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases b2 with h | h
    · simp [h]
      decide
    · simp [h]
  all_goals rcases b0 with h | h <;> simp [h]

/-! ## The rank induction -/

private theorem rank_step (r : F) (h : (r - 1).val < 256) : r.val = (r - 1).val + 1 := by
  have e := congrArg Fin.val (Fin.sub_def r 1)
  simp at e
  omega

private theorem split_msg {k k' : F} {a b t u a' b' t' u' : Digest}
    (ha : a.length = 8) (hb : b.length = 8) (ht : t.length = 8) (hu : u.length = 8)
    (ha' : a'.length = 8) (hb' : b'.length = 8) (ht' : t'.length = 8) (hu' : u'.length = 8)
    (h : [k] ++ a ++ b ++ t ++ u = k' :: (a' ++ b' ++ t' ++ u')) :
    k = k' ∧ a = a' ∧ b = b' ∧ t = t' ∧ u = u' := by
  have h0 : [k] ++ a ++ b ++ t ++ u = [k'] ++ a' ++ b' ++ t' ++ u' := by simpa using h
  have h1 := List.append_inj' h0 (by rw [hu, hu'])
  have h2 := List.append_inj' h1.1 (by rw [ht, ht'])
  have h3 := List.append_inj' h2.1 (by rw [hb, hb'])
  have h4 := List.append_inj' h3.1 (by rw [ha, ha'])
  exact ⟨by simpa using h4.1, h4.2, h3.2, h2.2, h1.2⟩

private theorem received {params : Array F} {r : Frame} {out : List Event} {msg : List F}
    (h : row Generated.air42 params r = some out) (rec : Received out 84 msg) :
    msg = cell r.cur 2 :: (limbs r.cur 20 ++ limbs r.cur 28 ++ limbs r.cur 4 ++ limbs r.cur 12) ∧
    cell r.cur 0 + cell r.cur 1 = 1 := by
  obtain ⟨b0, -⟩ := row_bits h
  rw [Received, row_events h] at rec
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at rec
  rcases rec with ⟨⟨-, hm⟩, hc⟩ | ⟨⟨hb, -⟩, -⟩ | ⟨⟨hb, -⟩, -⟩ | ⟨⟨hb, -⟩, -⟩ | ⟨⟨hb, -⟩, -⟩ |
    ⟨⟨hb, -⟩, -⟩ | ⟨⟨-, hm⟩, hc⟩
  · exact ⟨hm, by grind⟩
  all_goals try exact absurd hb (by decide)
  rcases b0 with h0 | h0 <;> rw [h0] at hc
  · exact absurd hc neg_one_ne_zero
  · exact absurd hc neg_one_ne_one

/-! ## Path levels -/

private theorem zipWith_fst (f : F → F → F) (hf : ∀ x y, f x y = x) :
    ∀ (a s : Digest), a.length = s.length → List.zipWith f a s = a
  | [], [], _ => rfl
  | x :: a, y :: s, h => by
    simp only [List.zipWith_cons_cons, hf, List.cons.injEq, true_and]
    exact zipWith_fst f hf a s (by simpa using h)

private theorem zipWith_snd (f : F → F → F) (hf : ∀ x y, f x y = y) :
    ∀ (a s : Digest), a.length = s.length → List.zipWith f a s = s
  | [], [], _ => rfl
  | x :: a, y :: s, h => by
    simp only [List.zipWith_cons_cons, hf, List.cons.injEq, true_and]
    exact zipWith_snd f hf a s (by simpa using h)

private theorem mixL_zero (a s : Digest) (h : a.length = s.length) : mixL 0 a s = a :=
  zipWith_fst _ (fun x y => by grind) a s h

private theorem mixL_one (a s : Digest) (h : a.length = s.length) : mixL 1 a s = s :=
  zipWith_snd _ (fun x y => by grind) a s h

private theorem mixR_zero (a s : Digest) (h : a.length = s.length) : mixR 0 a s = s :=
  zipWith_snd _ (fun x y => by grind) a s h

private theorem mixR_one (a s : Digest) (h : a.length = s.length) : mixR 1 a s = a :=
  zipWith_fst _ (fun x y => by grind) a s h

/-- The two compression lookups of one level are a `Level` of the path. -/
private theorem level {s : Setup} {log : Log} {es : List Event} (size : s.Sized)
    (hash : HashOK log es) {d : F} (hd : d = 0 ∨ d = 1) {a sib m o : Digest}
    (ha : a.length = 8) (hs : sib.length = 8) (hm : m.length = 8) (ho : o.length = 8)
    (h1 : Sent es 2 (s.node ++ mixL d a sib ++ raw s.node m))
    (h2 : Sent es 2 (m ++ mixR d a sib ++ raw m o)) :
    Level s log a ⟨decide (d = 1), sib⟩ o := by
  have hl : (mixL d a sib).length = 8 := by simp [mixL, ha, hs]
  have hr : (mixR d a sib).length = 8 := by simp [mixR, ha, hs]
  have c1 := hash _ _ _ size.1 hl hm h1
  have c2 := hash _ _ _ hm hr ho h2
  have hab : a.length = sib.length := by rw [ha, hs]
  refine ⟨m, ?_, ?_⟩
  · rcases hd with rfl | rfl
    · rw [mixL_zero _ _ hab] at c1
      simpa using c1
    · rw [mixL_one _ _ hab] at c1
      simpa using c1
  · rcases hd with rfl | rfl
    · rw [mixR_zero _ _ hab] at c2
      simpa using c2
    · rw [mixR_one _ _ hab] at c2
      simpa using c2

/-- One row of a received double request: either it is final, or a path node
below it answers a smaller request. -/
private theorem local_step {s : Setup} {log : Log} {es : List Event} (size : s.Sized)
    (bytes : ByteOK es) (hash : HashOK log es) (src : Source Generated.air42 76 84 s es)
    {k : F} {a b t u : Digest} (ha : a.length = 8) (hb : b.length = 8) (ht : t.length = 8)
    (hu : u.length = 8) (sent : Sent es 84 ([k] ++ a ++ b ++ t ++ u)) :
    (k = 0 ∧ a = t ∧ b = u) ∨
    ((k - 1).val < 256 ∧ ∃ (st : Step) (a' b' : Digest), a'.length = 8 ∧ b'.length = 8 ∧
      Sent es 84 ([k - 1] ++ a' ++ b' ++ t ++ u) ∧ Level s log a st a' ∧ Level s log b st b') := by
  obtain ⟨r, out, -, hrow, hrec, hsub⟩ := src _ sent
  obtain ⟨hmsg, hlive⟩ := received hrow hrec
  obtain ⟨b0, b1, -, b3, bdone⟩ := row_bits hrow
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ :=
    split_msg ha hb ht hu (limbs_length _ _) (limbs_length _ _) (limbs_length _ _)
      (limbs_length _ _) hmsg
  have live : (cell r.cur 0 = 1 ∧ cell r.cur 1 = 0) ∨ (cell r.cur 0 = 0 ∧ cell r.cur 1 = 1) := by
    rcases b0 with h0 | h0 <;> rcases b1 with h1 | h1 <;> rw [h0, h1] at hlive
    · exact absurd hlive (by decide)
    · exact .inr ⟨h0, h1⟩
    · exact .inl ⟨h0, h1⟩
    · exact absurd hlive (by decide)
  rcases live with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · right
    obtain rfl := row_events hrow
    have bit := b3 h0
    have s17 := hsub ((17, [cell r.cur 2 - 1, 8]), cell r.cur 0) (by simp)
    have s1 := hsub ((2, limbs s.params 0 ++ mixL (cell r.cur 3) (limbs r.cur 20) (limbs r.cur 36) ++
          raw (limbs s.params 0) (limbs r.cur 44)), cell r.cur 0) (by simp)
    have s2 := hsub ((2, limbs r.cur 44 ++ mixR (cell r.cur 3) (limbs r.cur 20) (limbs r.cur 36) ++
          raw (limbs r.cur 44) (limbs r.cur 60)), cell r.cur 0) (by simp)
    have s3 := hsub ((2, limbs s.params 0 ++ mixL (cell r.cur 3) (limbs r.cur 28) (limbs r.cur 36) ++
          raw (limbs s.params 0) (limbs r.cur 52)), cell r.cur 0) (by simp)
    have s4 := hsub ((2, limbs r.cur 52 ++ mixR (cell r.cur 3) (limbs r.cur 28) (limbs r.cur 36) ++
          raw (limbs r.cur 52) (limbs r.cur 68)), cell r.cur 0) (by simp)
    have s5 := hsub ((84, (cell r.cur 2 - 1) ::
          (limbs r.cur 60 ++ limbs r.cur 68 ++ limbs r.cur 4 ++ limbs r.cur 12)), cell r.cur 0)
          (by simp)
    rw [h0] at s17 s1 s2 s3 s4 s5
    rw [limbs_node size] at s1 s3
    refine ⟨bytes _ s17, ⟨decide (cell r.cur 3 = 1), limbs r.cur 36⟩, limbs r.cur 60,
      limbs r.cur 68, limbs_length _ _, limbs_length _ _, ?_,
      level size hash bit (limbs_length _ _) (limbs_length _ _) (limbs_length _ _)
        (limbs_length _ _) s1 s2,
      level size hash bit (limbs_length _ _) (limbs_length _ _) (limbs_length _ _)
        (limbs_length _ _) s3 s4⟩
    simpa [Sent] using s5
  · left
    obtain ⟨z, e1, e2⟩ := bdone h1
    exact ⟨z, e1, e2⟩

/-! ## Soundness -/

theorem double_sound {s : Setup} {log : Log} {es : List Event} (size : s.Sized)
    (logged : s.Logged log) (bytes : ByteOK es) (hash : HashOK log es)
    (src : Source Generated.air42 76 84 s es) : DoubleOK log es := by
  have main : ∀ n : Nat, ∀ (k : F) (a b t u : Digest), a.length = 8 → b.length = 8 →
      t.length = 8 → u.length = 8 → k.val = n → Sent es 84 ([k] ++ a ++ b ++ t ++ u) →
      ∃ p : Path, p.length = n ∧ n ≤ 256 ∧ Fold log a p t ∧ Fold log b p u := by
    intro n
    induction n with
    | zero =>
      intro k a b t u ha hb ht hu hk sent
      rcases local_step size bytes hash src ha hb ht hu sent with
        ⟨-, rfl, rfl⟩ | ⟨byte, -⟩
      · exact ⟨[], rfl, by omega, .done, .done⟩
      · have := rank_step k byte
        omega
    | succ n ih =>
      intro k a b t u ha hb ht hu hk sent
      rcases local_step size bytes hash src ha hb ht hu sent with
        ⟨hk0, -⟩ | ⟨byte, st, a', b', ha', hb', sent', la, lb⟩
      · subst hk0
        simp at hk
      · have := rank_step k byte
        obtain ⟨p, hp, -, fa, fb⟩ := ih (k - 1) a' b' t u ha' hb' ht hu (by omega) sent'
        exact ⟨st :: p, by simp [hp], by omega, logged.fold_cons la fa, logged.fold_cons lb fb⟩
  intro k a b t u ha hb ht hu sent
  exact main k.val k a b t u ha hb ht hu rfl sent

end VLean.J0
