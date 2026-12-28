/-
Soundness of the item table of J0 (AIR 44, `ItemAir` in
crates/vlean-join/src/air.rs). A live row receives `[i, n] ++ x ++ t` on the
item bus and is one of three kinds: `E`, an opened leaf, or a branch that sends
the two halves and logs the two compressions of `node`. The sizes in the
branch come from six byte lookups and shrink strictly, so the induction is on
the decoded count.
-/
import Proof.J0.Ports
import Proof.Swirl.BabyBear
import Proof.Swirl.Row
import Proof.J0.Reference.Generated

set_option autoImplicit false
namespace VLean.J0
open Swirl

/-- Cells `s, …, s + n - 1` of an array, as a digest or a message segment. -/
private def cols (a : Array F) (s n : Nat) : List F := (List.range' s n).map (cell a)

private theorem cols_length (a : Array F) (s n : Nat) : (cols a s n).length = n := by
  simp [cols]

/-- Three bytes read as a 24-bit number plus one. -/
private def unpack (a b c : F) : F := 1 + (a + b * 256 + c * 65536)

private theorem unpack_val {a b c : F} (ha : a.val < 256) (hb : b.val < 256) (hc : c.val < 256) :
    (unpack a b c).val = 1 + (a.val + b.val * 256 + c.val * 65536) := by
  have h1 : (1 : F).val = 1 := rfl
  have h256 : (256 : F).val = 256 := rfl
  have h65536 : (65536 : F).val = 65536 := rfl
  simp only [unpack, Fin.val_add, Fin.val_mul, h1, h256, h65536]
  omega

private theorem params_cols {s : Setup} (size : s.Sized) :
    cols s.params 0 8 = s.node ∧ cols s.params 8 8 = s.empty := by
  obtain ⟨hn, he⟩ := size
  constructor
  · apply List.ext_getElem (by simp [cols, hn])
    intro j hj hj'
    simp only [cols, cell, Setup.params, List.getElem_map, List.getElem_range', Nat.zero_add,
      Nat.one_mul, List.getElem?_toArray]
    rw [List.getElem?_append_left hj']
    simp [List.getElem?_eq_getElem hj']
  · apply List.ext_getElem (by simp [cols, he])
    intro j hj hj'
    simp only [cols, cell, Setup.params, List.getElem_map, List.getElem_range',
      List.getElem?_toArray]
    rw [List.getElem?_append_right (by omega)]
    simp [hn, List.getElem?_eq_getElem hj']

/-- The events of a row of AIR 44, in the order of its interactions. -/
private def events (p : Array F) (r : Frame) : List Event :=
  let c := r.cur
  let m := unpack (cell c 5) (cell c 6) (cell c 7)
  let q := unpack (cell c 8) (cell c 9) (cell c 10)
  [((17, [cell c 5, 8]), cell c 2), ((17, [cell c 6, 8]), cell c 2),
   ((17, [cell c 7, 8]), cell c 2), ((17, [cell c 8, 8]), cell c 2),
   ((17, [cell c 9, 8]), cell c 2), ((17, [cell c 10, 8]), cell c 2),
   ((85, [cell c 3, m + q - 1 + cell c 2] ++ cols c 11 8 ++ cols c 19 8),
     -(cell c 0 + cell c 1 + cell c 2)),
   ((85, [cell c 3, m] ++ cols c 27 8 ++ cols c 19 8), cell c 2),
   ((85, [m + cell c 3, q] ++ cols c 35 8 ++ cols c 19 8), cell c 2),
   ((82, [cell c 3, cell c 4] ++ cols c 11 8 ++ cols c 19 8), cell c 1),
   ((2, cols p 0 8 ++ cols c 27 8 ++ raw (cols p 0 8) (cols c 43 8)), cell c 2),
   ((2, cols c 43 8 ++ cols c 35 8 ++ raw (cols c 43 8) (cols c 11 8)), cell c 2)]

private theorem row_events {params : Array F} {r : Frame} {out : List Event}
    (h : row Generated.air44 params r = some out) :
    (∀ e ∈ Generated.air44.zeros, total params r e = 0) ∧ out = events params r := by
  obtain ⟨hz, ho⟩ := row_total h
  exact ⟨hz, ho.trans rfl⟩

/-- The bit constraints on the flags and the empty-hash constraints. -/
private theorem zero_facts {params : Array F} {r : Frame}
    (hz : ∀ e ∈ Generated.air44.zeros, total params r e = 0) :
    cell r.cur 0 * (cell r.cur 0 - 1) = 0 ∧ cell r.cur 1 * (cell r.cur 1 - 1) = 0 ∧
    cell r.cur 2 * (cell r.cur 2 - 1) = 0 ∧
    (cell r.cur 0 + cell r.cur 1 + cell r.cur 2) *
      (cell r.cur 0 + cell r.cur 1 + cell r.cur 2 - 1) = 0 ∧
    (cell r.cur 0 = 1 → cols r.cur 11 8 = cols params 8 8) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa [total] using hz (.mul (.cur 0) (.sub (.cur 0) (.lit 1))) (by decide)
  · simpa [total] using hz (.mul (.cur 1) (.sub (.cur 1) (.lit 1))) (by decide)
  · simpa [total] using hz (.mul (.cur 2) (.sub (.cur 2) (.lit 1))) (by decide)
  · simpa [total] using hz (.mul (.add (.add (.cur 0) (.cur 1)) (.cur 2))
      (.sub (.add (.add (.cur 0) (.cur 1)) (.cur 2)) (.lit 1))) (by decide)
  · intro h0
    have key : ∀ j < 8, Expr.mul (.cur 0) (.sub (.cur (11 + j)) (.param (8 + j))) ∈
        Generated.air44.zeros := by decide
    apply List.ext_getElem (by simp [cols])
    intro j hj _
    have := hz _ (key j (by simpa [cols] using hj))
    simp [total, h0] at this
    simp [cols]
    grind

theorem item_signed {params : Array F} {r : Frame} {out : List Event}
    (h : row Generated.air44 params r = some out) : Signed out [17, 85, 82, 2] [85] := by
  obtain ⟨hz, rfl⟩ := row_events h
  obtain ⟨_, b1, b2, bl, -⟩ := zero_facts hz
  have b1 := babyBear_bit _ b1
  have b2 := babyBear_bit _ b2
  have bl := babyBear_bit _ bl
  have send : ∀ (b : Nat) (c : F), (c = 0 ∨ c = 1) → b ∈ [17, 85, 82, 2] →
      c = 0 ∨ (c = 1 ∧ b ∈ [17, 85, 82, 2]) ∨ (c = -1 ∧ b ∈ [85]) := by
    intro b c hc hb
    rcases hc with rfl | rfl <;> simp [hb]
  intro e he
  simp only [events, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact send _ _ b2 (by simp)
  · exact send _ _ b2 (by simp)
  · exact send _ _ b2 (by simp)
  · exact send _ _ b2 (by simp)
  · exact send _ _ b2 (by simp)
  · exact send _ _ b2 (by simp)
  · rcases bl with h | h <;> simp [h]
    decide
  · exact send _ _ b2 (by simp)
  · exact send _ _ b2 (by simp)
  · exact send _ _ b1 (by simp)
  · exact send _ _ b2 (by simp)
  · exact send _ _ b2 (by simp)

private theorem msg_inj {i n a b : F} {x X t T : Digest} (hx : x.length = X.length)
    (h : [i, n] ++ x ++ t = [a, b] ++ X ++ T) : i = a ∧ n = b ∧ x = X ∧ t = T := by
  obtain ⟨h1, h2⟩ := List.append_inj h (by simp [hx])
  obtain ⟨h3, h4⟩ := List.append_inj h1 (by simp)
  simp only [List.cons.injEq, and_true] at h3
  exact ⟨h3.1, h3.2, h4, h2⟩

private theorem neg_one_ne {c : F} (h : c = 0 ∨ c = 1) : c ≠ -1 := by
  rcases h with rfl | rfl <;> decide

/-- Only the item receive of a row has multiplicity `-1`. -/
private theorem recv_unique {p : Array F} {r : Frame} {e : Event}
    (b1 : cell r.cur 1 = 0 ∨ cell r.cur 1 = 1) (b2 : cell r.cur 2 = 0 ∨ cell r.cur 2 = 1)
    (he : e ∈ events p r) (hc : e.2 = -1) :
    e = ((85, [cell r.cur 3, unpack (cell r.cur 5) (cell r.cur 6) (cell r.cur 7) +
        unpack (cell r.cur 8) (cell r.cur 9) (cell r.cur 10) - 1 + cell r.cur 2] ++
        cols r.cur 11 8 ++ cols r.cur 19 8), -(cell r.cur 0 + cell r.cur 1 + cell r.cur 2)) := by
  simp only [events, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd hc (neg_one_ne b2)
  · exact absurd hc (neg_one_ne b2)
  · exact absurd hc (neg_one_ne b2)
  · exact absurd hc (neg_one_ne b2)
  · exact absurd hc (neg_one_ne b2)
  · exact absurd hc (neg_one_ne b2)
  · rfl
  · exact absurd hc (neg_one_ne b2)
  · exact absurd hc (neg_one_ne b2)
  · exact absurd hc (neg_one_ne b1)
  · exact absurd hc (neg_one_ne b2)
  · exact absurd hc (neg_one_ne b2)

private theorem live_cases {a b c : F} (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1)
    (hc : c = 0 ∨ c = 1) (h : a + b + c = 1) :
    (a = 1 ∧ b = 0 ∧ c = 0) ∨ (a = 0 ∧ b = 1 ∧ c = 0) ∨ (a = 0 ∧ b = 0 ∧ c = 1) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
    first | (revert h; decide) | simp

/-- What a row that receives `[i, n] ++ x ++ t` on the item bus sends and asserts. -/
private theorem decode {s : Setup} (size : s.Sized) {r : Frame} {out : List Event}
    (h : row Generated.air44 s.params r = some out) {i n : F} {x t : Digest}
    (hx : x.length = 8) (rec : Received out 85 ([i, n] ++ x ++ t)) :
    x = s.empty ∨ (∃ k, Sent out 82 ([i, k] ++ x ++ t)) ∨
    ∃ (b5 b6 b7 b8 b9 b10 : F) (left right mid : Digest),
      left.length = 8 ∧ right.length = 8 ∧ mid.length = 8 ∧
      Sent out 17 [b5, 8] ∧ Sent out 17 [b6, 8] ∧ Sent out 17 [b7, 8] ∧
      Sent out 17 [b8, 8] ∧ Sent out 17 [b9, 8] ∧ Sent out 17 [b10, 8] ∧
      n = unpack b5 b6 b7 + unpack b8 b9 b10 ∧
      Sent out 85 ([i, unpack b5 b6 b7] ++ left ++ t) ∧
      Sent out 85 ([unpack b5 b6 b7 + i, unpack b8 b9 b10] ++ right ++ t) ∧
      Sent out 2 (s.node ++ left ++ raw s.node mid) ∧
      Sent out 2 (mid ++ right ++ raw mid x) := by
  obtain ⟨hz, rfl⟩ := row_events h
  obtain ⟨b0, b1, b2, -, hempty⟩ := zero_facts hz
  have b0 := babyBear_bit _ b0
  have b1 := babyBear_bit _ b1
  have b2 := babyBear_bit _ b2
  have hr := recv_unique b1 b2 rec rfl
  simp only [Prod.mk.injEq] at hr
  obtain ⟨⟨-, hmsg⟩, hlive⟩ := hr
  obtain ⟨hi, hn, hx', ht'⟩ := msg_inj (by simp [hx, cols_length]) hmsg
  have hlive : cell r.cur 0 + cell r.cur 1 + cell r.cur 2 = 1 := by grind
  rcases live_cases b0 b1 b2 hlive with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
  · exact .inl (hx'.trans ((hempty h0).trans (params_cols size).2))
  · subst hi hx' ht'
    exact .inr (.inl ⟨cell r.cur 4, by simp [events, Sent, h1]⟩)
  · subst hi hn hx' ht'
    refine .inr (.inr ⟨cell r.cur 5, cell r.cur 6, cell r.cur 7, cell r.cur 8, cell r.cur 9,
      cell r.cur 10, cols r.cur 27 8, cols r.cur 35 8, cols r.cur 43 8,
      cols_length .., cols_length .., cols_length .., ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩)
    · simp [events, Sent, h2]
    · simp [events, Sent, h2]
    · simp [events, Sent, h2]
    · simp [events, Sent, h2]
    · simp [events, Sent, h2]
    · simp [events, Sent, h2]
    · rw [h2]; grind
    · simp [events, Sent, h2]
    · simp [events, Sent, h2]
    · rw [← (params_cols size).1]
      simp [events, Sent, h2]
    · simp [events, Sent, h2]

private theorem sound_aux {s : Setup} {log : Log} {es : List Event} (size : s.Sized)
    (logged : s.Logged log) (bytes : ByteOK es) (hash : HashOK log es) (paths : PathOK log es)
    (src : Source Generated.air44 51 85 s es) :
    ∀ (N : Nat) (i n : F) (x t : Digest), n.val = N → x.length = 8 → t.length = 8 →
      Sent es 85 ([i, n] ++ x ++ t) → Rearrange log t x := by
  intro N
  induction N using Nat.strongRecOn with
  | _ N ih =>
    intro i n x t hN hx ht sent
    obtain ⟨r, out, -, hrow, rec, sub⟩ := src _ sent
    rcases decode size hrow hx rec with hx' | ⟨k, hk⟩ |
      ⟨b5, b6, b7, b8, b9, b10, left, right, mid, hl, hr, hm, r5, r6, r7, r8, r9, r10, hn,
        sl, sr, c1, c2⟩
    · subst hx'
      exact .empty (.step logged.2 .done)
    · obtain ⟨p, -, -, f⟩ := paths i k x t hx ht (sub _ hk)
      exact .opened f
    · have v5 := bytes _ (sub _ r5)
      have v6 := bytes _ (sub _ r6)
      have v7 := bytes _ (sub _ r7)
      have v8 := bytes _ (sub _ r8)
      have v9 := bytes _ (sub _ r9)
      have v10 := bytes _ (sub _ r10)
      have vm := unpack_val v5 v6 v7
      have vq := unpack_val v8 v9 v10
      have vn : n.val = (unpack b5 b6 b7).val + (unpack b8 b9 b10).val := by
        rw [hn, Fin.val_add]
        omega
      have left_ok := ih (unpack b5 b6 b7).val (by omega) i _ left t rfl hl ht (sub _ sl)
      have right_ok := ih (unpack b8 b9 b10).val (by omega) _ _ right t rfl hr ht (sub _ sr)
      exact .node left_ok right_ok
        (.step logged.1 (.step (hash _ _ _ size.1 hl hm (sub _ c1))
          (.step (hash _ _ _ hm hr hx (sub _ c2)) .done)))

theorem item_sound {s : Setup} {log : Log} {es : List Event} (size : s.Sized)
    (logged : s.Logged log) (bytes : ByteOK es) (hash : HashOK log es) (paths : PathOK log es)
    (src : Source Generated.air44 51 85 s es) : ItemOK log es :=
  fun i n x t hx ht sent => sound_aux size logged bytes hash paths src n.val i n x t rfl hx ht sent

end VLean.J0
