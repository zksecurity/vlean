/-
Row facts of the statement AIR (`Generated.air1`): its events are signed as the join
layer expects, and a live row whose reads and sends are authenticated yields a `ValidJoin`.
Nothing is assumed about ranges or hashes beyond the bus predicates in `Ports`.
-/
import Proof.J0.Ports
import Proof.Swirl.BabyBear
import Proof.Swirl.Row
import Proof.J0.Reference.Generated

set_option autoImplicit false
namespace VLean.J0
open Swirl

private def cur8 (s : Nat) : List Expr := (List.range 8).map fun j => .cur (s + j)
private def pv8 (s : Nat) : List Expr := (List.range 8).map fun j => .pv (s + j)
private abbrev liveE : Expr := .add (.add (.cur 0) (.cur 1)) (.cur 2)

private theorem slot0_get : ∀ i, i < 16 → Generated.air1.interactions[i]? =
    some ⟨15, [.lit 0, .lit 1, .lit (ofNat i), .cur (7 + i)], .neg liveE, 1⟩ := by decide

private theorem slot1_get : ∀ i, i < 16 → Generated.air1.interactions[17 + i]? =
    some ⟨15, [.lit 1, .lit 1, .lit (ofNat i), .cur (23 + i)], .neg (.cur 0), 1⟩ := by decide

private theorem dbl1_get : Generated.air1.interactions[37]? =
    some ⟨84, [.cur 3] ++ cur8 23 ++ cur8 31 ++ cur8 15 ++ pv8 8, .cur 0, 1⟩ := by decide

private theorem dbl2_get : Generated.air1.interactions[38]? =
    some ⟨84, [.cur 3] ++ cur8 7 ++ cur8 15 ++ pv8 0 ++ pv8 8, .cur 1, 1⟩ := by decide

private theorem item_get : Generated.air1.interactions[39]? =
    some ⟨85, [.lit 0, .add (.add (.cur 4) (.mul (.cur 5) (.lit 256))) (.mul (.cur 6) (.lit 65536))]
      ++ pv8 8 ++ cur8 15, .cur 2, 1⟩ := by decide


private abbrev Kind (it : Interaction) : Prop :=
  (it.bus = 15 ∧ (it.count = .neg liveE ∨ it.count = .neg (.cur 0))) ∨
  ((it.bus = 80 ∨ it.bus = 17 ∨ it.bus = 84 ∨ it.bus = 85) ∧
    (it.count = liveE ∨ it.count = .cur 0 ∨ it.count = .cur 1 ∨ it.count = .cur 2))

private theorem kinds : ∀ it ∈ Generated.air1.interactions, Kind it := by decide

private def pvKey (it : Interaction) : Option (F × F × F) :=
  match it.message with
  | [.lit a, .lit b, .lit c, _] => some (a, b, c)
  | _ => none

private theorem pv_keys : ∀ it ∈ Generated.air1.interactions, it.bus = 15 →
    (pvKey it).isSome = true ∧ (pvKey it = some (1, 1, 0) → it.count = .neg (.cur 0)) := by
  decide

private theorem zero_bit0 :
    (.mul (.cur 0) (.sub (.cur 0) (.lit 1)) : Expr) ∈ Generated.air1.zeros := by decide
private theorem zero_bit1 :
    (.mul (.cur 1) (.sub (.cur 1) (.lit 1)) : Expr) ∈ Generated.air1.zeros := by decide
private theorem zero_bit2 :
    (.mul (.cur 2) (.sub (.cur 2) (.lit 1)) : Expr) ∈ Generated.air1.zeros := by decide
private theorem zero_live :
    (.mul liveE (.sub liveE (.lit 1)) : Expr) ∈ Generated.air1.zeros := by decide
private theorem zero_first :
    (.mul .first (.sub liveE (.lit 1)) : Expr) ∈ Generated.air1.zeros := by decide
private theorem zero_agree : ∀ j, j < 8 →
    (.mul (.add (.cur 0) (.cur 2)) (.sub (.cur (7 + j)) (.pv j)) : Expr) ∈
      Generated.air1.zeros := by decide

private theorem neg_zero' : -(0 : F) = 0 := by decide

private theorem facts {params : Array F} {r : Frame} {out : List Event}
    (h : row Generated.air1 params r = some out) :
    out = Generated.air1.interactions.map (emit params r) ∧
    (cell r.cur 0 = 0 ∨ cell r.cur 0 = 1) ∧
    (cell r.cur 1 = 0 ∨ cell r.cur 1 = 1) ∧
    (cell r.cur 2 = 0 ∨ cell r.cur 2 = 1) ∧
    (cell r.cur 0 + cell r.cur 1 + cell r.cur 2 = 0 ∨
      cell r.cur 0 + cell r.cur 1 + cell r.cur 2 = 1) ∧
    (r.first = true → cell r.cur 0 + cell r.cur 1 + cell r.cur 2 = 1) ∧
    (∀ j, j < 8 → (cell r.cur 0 + cell r.cur 2) * (cell r.cur (7 + j) - cell r.pv j) = 0) := by
  obtain ⟨hz, ho⟩ := row_total h
  refine ⟨ho, babyBear_bit _ (hz _ zero_bit0), babyBear_bit _ (hz _ zero_bit1),
    babyBear_bit _ (hz _ zero_bit2), babyBear_bit _ (hz _ zero_live), fun hf => ?_,
    fun j hj => hz _ (zero_agree j hj)⟩
  have := hz _ zero_first
  simp only [total, hf] at this
  grind

theorem statement_signed {params : Array F} {r : Frame} {out : List Event}
    (h : row Generated.air1 params r = some out) : Signed out [80, 17, 84, 85] [15] := by
  obtain ⟨ho, ht, hu, ha, hl, -⟩ := facts h
  intro e he
  rw [ho] at he
  obtain ⟨it, hit, rfl⟩ := List.mem_map.mp he
  show total params r it.count = 0 ∨ (total params r it.count = 1 ∧ it.bus ∈ [80, 17, 84, 85]) ∨
    (total params r it.count = -1 ∧ it.bus ∈ [15])
  rcases kinds it hit with ⟨hb, hc | hc⟩ | ⟨hb, hc⟩
  · rw [hb, hc]
    rcases hl with hl | hl <;> simp [total, hl, neg_zero']
  · rw [hb, hc]
    rcases ht with ht | ht <;> simp [total, ht, neg_zero']
  · have hb' : it.bus ∈ [80, 17, 84, 85] := by rcases hb with h | h | h | h <;> simp [h]
    rcases hc with hc | hc | hc | hc <;> rw [hc]
    · rcases hl with hl | hl <;> simp [total, hl, hb']
    · rcases ht with ht | ht <;> simp [total, ht, hb']
    · rcases hu with hu | hu <;> simp [total, hu, hb']
    · rcases ha with ha | ha <;> simp [total, ha, hb']

/-! ## Blocks of eight cells -/

private def blk (a : Array F) (s : Nat) : List F := (List.range 8).map fun j => cell a (s + j)

private theorem blk_length (a : Array F) (s : Nat) : (blk a s).length = 8 := by simp [blk]

private theorem map_cur8 (params : Array F) (r : Frame) (s : Nat) :
    (cur8 s).map (total params r) = blk r.cur s := by
  simp [cur8, blk, List.map_map, Function.comp_def, total]

private theorem map_pv8 (params : Array F) (r : Frame) (s : Nat) :
    (pv8 s).map (total params r) = blk r.pv s := by
  simp [pv8, blk, List.map_map, Function.comp_def, total]

private theorem blk_get (a : Array F) (s i : Nat) (v : F) (h : (blk a s)[i]? = some v) :
    i < 8 ∧ v = cell a (s + i) := by
  by_cases hi : i < 8
  · simp only [blk, List.getElem?_map, List.getElem?_range hi] at h
    exact ⟨hi, (Option.some.inj h).symm⟩
  · rw [List.getElem?_eq_none (by simp [blk_length]; omega)] at h
    cases h

private theorem blk_two (a : Array F) (s i : Nat) (v : F)
    (h : (blk a s ++ blk a (s + 8))[i]? = some v) : i < 16 ∧ v = cell a (s + i) := by
  by_cases hi : i < 8
  · rw [List.getElem?_append_left (by simpa [blk_length] using hi)] at h
    obtain ⟨_, hv⟩ := blk_get a s i v h
    exact ⟨by omega, hv⟩
  · rw [List.getElem?_append_right (by simp [blk_length]; omega), blk_length] at h
    obtain ⟨h1, hv⟩ := blk_get a (s + 8) (i - 8) v h
    refine ⟨by omega, ?_⟩
    rw [hv]
    congr 1
    omega

private theorem reads_blocks {es : List Event} {slot air : F} {a : Array F} {s : Nat}
    (h : ∀ i, i < 16 → Received es 15 [slot, air, ofNat i, cell a (s + i)]) :
    Reads es slot air (blk a s ++ blk a (s + 8)) := by
  intro i v hv
  obtain ⟨hi, rfl⟩ := blk_two a s i v hv
  exact h i hi

/-- The values of a statement are two blocks of the public values. -/
private theorem blk_roots (x : Roots) (hx : x.Sized) :
    blk x.values.toArray 0 = x.before ∧ blk x.values.toArray 8 = x.after := by
  obtain ⟨h1, h2⟩ := hx
  have key : ∀ (m : List F) (s : Nat), m.length = 8 →
      (∀ j, j < 8 → x.values[s + j]? = m[j]?) → blk x.values.toArray s = m := by
    intro m s hm hj
    apply List.ext_getElem (by simp [blk_length, hm])
    intro j hj1 hj2
    have hj8 : j < 8 := by simpa [blk_length] using hj1
    have := hj j hj8
    simp [blk, cell, this, hj2]
  refine ⟨key _ 0 h1 fun j hj => ?_, key _ 8 h2 fun j hj => ?_⟩
  · simp only [Roots.values, Nat.zero_add]
    exact List.getElem?_append_left (by omega)
  · simp only [Roots.values]
    rw [List.getElem?_append_right (by omega), h1]
    congr 1
    omega

private theorem out_mem {params : Array F} {r : Frame} {out : List Event}
    (ho : out = Generated.air1.interactions.map (emit params r)) {i : Nat} {it : Interaction}
    (h : Generated.air1.interactions[i]? = some it) : emit params r it ∈ out := by
  rw [ho]
  exact List.mem_map_of_mem (List.mem_of_getElem? h)

private theorem recv0 {params : Array F} {r : Frame} {out : List Event}
    (ho : out = Generated.air1.interactions.map (emit params r))
    (hL : cell r.cur 0 + cell r.cur 1 + cell r.cur 2 = 1) (i : Nat) (hi : i < 16) :
    Received out 15 [0, 1, ofNat i, cell r.cur (7 + i)] := by
  have := out_mem ho (slot0_get i hi)
  have e : emit params r ⟨15, [.lit 0, .lit 1, .lit (ofNat i), .cur (7 + i)], .neg liveE, 1⟩ =
      ((15, [0, 1, ofNat i, cell r.cur (7 + i)]),
        -(cell r.cur 0 + cell r.cur 1 + cell r.cur 2)) := rfl
  rw [e, hL] at this
  exact this

private theorem recv1 {params : Array F} {r : Frame} {out : List Event}
    (ho : out = Generated.air1.interactions.map (emit params r))
    (ht : cell r.cur 0 = 1) (i : Nat) (hi : i < 16) :
    Received out 15 [1, 1, ofNat i, cell r.cur (23 + i)] := by
  have := out_mem ho (slot1_get i hi)
  have e : emit params r ⟨15, [.lit 1, .lit 1, .lit (ofNat i), .cur (23 + i)], .neg (.cur 0), 1⟩ =
      ((15, [1, 1, ofNat i, cell r.cur (23 + i)]), -(cell r.cur 0)) := rfl
  rw [e, ht] at this
  exact this

private theorem sent_dbl1 {params : Array F} {r : Frame} {out : List Event}
    (ho : out = Generated.air1.interactions.map (emit params r)) (ht : cell r.cur 0 = 1) :
    Sent out 84 ([cell r.cur 3] ++ blk r.cur 23 ++ blk r.cur 31 ++ blk r.cur 15 ++ blk r.pv 8) := by
  have := out_mem ho dbl1_get
  have e : emit params r ⟨84, [.cur 3] ++ cur8 23 ++ cur8 31 ++ cur8 15 ++ pv8 8, .cur 0, 1⟩ =
      ((84, [cell r.cur 3] ++ blk r.cur 23 ++ blk r.cur 31 ++ blk r.cur 15 ++ blk r.pv 8),
        cell r.cur 0) := by
    simp [emit, total, map_cur8, map_pv8]
  rw [e, ht] at this
  exact this

private theorem sent_dbl2 {params : Array F} {r : Frame} {out : List Event}
    (ho : out = Generated.air1.interactions.map (emit params r)) (hu : cell r.cur 1 = 1) :
    Sent out 84 ([cell r.cur 3] ++ blk r.cur 7 ++ blk r.cur 15 ++ blk r.pv 0 ++ blk r.pv 8) := by
  have := out_mem ho dbl2_get
  have e : emit params r ⟨84, [.cur 3] ++ cur8 7 ++ cur8 15 ++ pv8 0 ++ pv8 8, .cur 1, 1⟩ =
      ((84, [cell r.cur 3] ++ blk r.cur 7 ++ blk r.cur 15 ++ blk r.pv 0 ++ blk r.pv 8),
        cell r.cur 1) := by
    simp [emit, total, map_cur8, map_pv8]
  rw [e, hu] at this
  exact this

private theorem sent_item {params : Array F} {r : Frame} {out : List Event}
    (ho : out = Generated.air1.interactions.map (emit params r)) (ha : cell r.cur 2 = 1) :
    Sent out 85 ([0, cell r.cur 4 + cell r.cur 5 * 256 + cell r.cur 6 * 65536] ++
      blk r.pv 8 ++ blk r.cur 15) := by
  have := out_mem ho item_get
  have e : emit params r ⟨85, [.lit 0, .add (.add (.cur 4) (.mul (.cur 5) (.lit 256)))
      (.mul (.cur 6) (.lit 65536))] ++ pv8 8 ++ cur8 15, .cur 2, 1⟩ =
      ((85, [0, cell r.cur 4 + cell r.cur 5 * 256 + cell r.cur 6 * 65536] ++
        blk r.pv 8 ++ blk r.cur 15), cell r.cur 2) := by
    simp [emit, total, map_cur8, map_pv8]
  rw [e, ha] at this
  exact this

private theorem pvKey_spec {it : Interaction} {a b c : F} (h : pvKey it = some (a, b, c)) :
    ∃ d, it.message = [.lit a, .lit b, .lit c, d] := by
  unfold pvKey at h
  split at h <;> simp_all

/-- The only receive on the public value bus of slot 1, limb 0 is controlled by column 0. -/
private theorem recv_first {params : Array F} {r : Frame} {out : List Event} {v : F}
    (ho : out = Generated.air1.interactions.map (emit params r))
    (h : Received out 15 [1, 1, 0, v]) : cell r.cur 0 = 1 := by
  rw [ho] at h
  obtain ⟨it, hit, he⟩ := List.mem_map.mp h
  have hbus : it.bus = 15 := congrArg (·.1.1) he
  have hmsg : it.message.map (total params r) = [1, 1, 0, v] := congrArg (·.1.2) he
  have hcount : total params r it.count = -1 := congrArg (·.2) he
  obtain ⟨hs, hk⟩ := pv_keys it hit hbus
  obtain ⟨⟨a, b, c⟩, hk'⟩ := Option.isSome_iff_exists.mp hs
  obtain ⟨d, hd⟩ := pvKey_spec hk'
  rw [hd] at hmsg
  simp only [List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at hmsg
  obtain ⟨rfl, rfl, rfl, -⟩ := hmsg
  rw [hk hk'] at hcount
  simp only [total] at hcount
  grind

private theorem one_hot {t u a : F} (ht : t = 0 ∨ t = 1) (hu : u = 0 ∨ u = 1) (ha : a = 0 ∨ a = 1)
    (hL : t + u + a = 1) :
    (t = 1 ∧ u = 0 ∧ a = 0) ∨ (t = 0 ∧ u = 1 ∧ a = 0) ∨ (t = 0 ∧ u = 0 ∧ a = 1) := by
  rcases ht with rfl | rfl <;> rcases hu with rfl | rfl <;> rcases ha with rfl | rfl <;>
    revert hL <;> decide

private theorem one_hot' {t u a : F} (ht : t = 1) (hu : u = 0 ∨ u = 1) (ha : a = 0 ∨ a = 1)
    (hl : t + u + a = 0 ∨ t + u + a = 1) : t + u + a = 1 ∧ u = 0 ∧ a = 0 := by
  subst ht
  rcases hu with rfl | rfl <;> rcases ha with rfl | rfl <;> revert hl <;> decide

private theorem agree_blk {r : Frame} {x : F} (hx : x = 1)
    (h : ∀ j, j < 8 → x * (cell r.cur (7 + j) - cell r.pv j) = 0) :
    blk r.cur 7 = blk r.pv 0 := by
  subst hx
  unfold blk
  apply List.map_congr_left
  intro j hj
  have := h j (List.mem_range.mp hj)
  rw [Nat.zero_add]
  grind

theorem statement_sound {log : Log} {a : Child} {b : Option Child} {parent : Roots}
    {es : List Event} {params : Array F} {r : Frame} {out : List Event}
    (asize : a.Sized) (bsize : ∀ c ∈ b, c.Sized) (psize : parent.Sized)
    (pv : r.pv = parent.values.toArray) (reads : RootReads es a b)
    (dbl : DoubleOK log es) (item : ItemOK log es)
    (h : row Generated.air1 params r = some out) (sub : ∀ e ∈ out, e ∈ es)
    (live : (b = none ∧ r.first = true) ∨ ∃ v, Received out 15 [1, 1, 0, v]) :
    ValidJoin log ((a :: b.toList).map Child.roots) parent := by
  obtain ⟨ho, ht, hu, ha, hl, hfirst, hagree⟩ := facts h
  obtain ⟨hpb, hpa⟩ := blk_roots parent psize
  rw [← pv] at hpb hpa
  have slot0 : cell r.cur 0 + cell r.cur 1 + cell r.cur 2 = 1 →
      blk r.cur 7 = a.roots.before ∧ blk r.cur 15 = a.roots.after := by
    intro hL
    have hr : Reads es 0 1 (blk r.cur 7 ++ blk r.cur 15) :=
      reads_blocks fun i hi => sub _ (recv0 ho hL i hi)
    exact List.append_inj (reads.first _ (by simp [blk_length]) hr)
      (by simp [blk_length, asize.2.1.1])
  have slot1 : cell r.cur 0 = 1 → ∃ c, b = some c ∧
      blk r.cur 23 = c.roots.before ∧ blk r.cur 31 = c.roots.after := by
    intro ht1
    have hr : Reads es 1 1 (blk r.cur 23 ++ blk r.cur 31) :=
      reads_blocks fun i hi => sub _ (recv1 ho ht1 i hi)
    obtain ⟨c, hc, hv⟩ := reads.second _ (by simp [blk_length]) hr
    have hcs := bsize c (Option.mem_def.mpr hc)
    obtain ⟨e1, e2⟩ := List.append_inj hv (by simp [blk_length, hcs.2.1.1])
    exact ⟨c, hc, e1, e2⟩
  have unary : cell r.cur 0 + cell r.cur 1 + cell r.cur 2 = 1 → cell r.cur 1 = 1 → b = none →
      ValidJoin log ((a :: b.toList).map Child.roots) parent := by
    intro hL h1 hb
    subst hb
    obtain ⟨e1, e2⟩ := slot0 hL
    obtain ⟨p, -, -, f1, f2⟩ := dbl _ _ _ _ _ (blk_length _ _) (blk_length _ _) (blk_length _ _)
      (blk_length _ _) (sub _ (sent_dbl2 ho h1))
    rw [e1, hpb] at f1
    rw [e2, hpa] at f2
    exact ValidJoin.replace (child := a.roots) (d := parent.before) (f := parent.after) f1 f2
  have rearr : cell r.cur 0 + cell r.cur 1 + cell r.cur 2 = 1 → cell r.cur 0 = 0 →
      cell r.cur 2 = 1 → b = none →
      ValidJoin log ((a :: b.toList).map Child.roots) parent := by
    intro hL h0 h2 hb
    subst hb
    obtain ⟨e1, e2⟩ := slot0 hL
    have ag := agree_blk (x := cell r.cur 0 + cell r.cur 2) (by rw [h0, h2]; decide) hagree
    have hrr := item _ _ _ _ (blk_length _ _) (blk_length _ _) (sub _ (sent_item ho h2))
    rw [e2, hpa] at hrr
    have := ValidJoin.rearrange (log := log) (child := a.roots) (root := parent.after) hrr
    rw [← e1, ag, hpb] at this
    exact this
  have binary : cell r.cur 0 = 1 → cell r.cur 1 = 0 → cell r.cur 2 = 0 →
      ValidJoin log ((a :: b.toList).map Child.roots) parent := by
    intro h0 h1 h2
    have hL : cell r.cur 0 + cell r.cur 1 + cell r.cur 2 = 1 := by rw [h0, h1, h2]; decide
    obtain ⟨e1, e2⟩ := slot0 hL
    obtain ⟨c, hc, f1, f2⟩ := slot1 h0
    subst hc
    have ag := agree_blk (x := cell r.cur 0 + cell r.cur 2) (by rw [h0, h2]; decide) hagree
    obtain ⟨p, -, -, g1, g2⟩ := dbl _ _ _ _ _ (blk_length _ _) (blk_length _ _) (blk_length _ _)
      (blk_length _ _) (sub _ (sent_dbl1 ho h0))
    rw [f1, e2] at g1
    rw [f2, hpa] at g2
    have := ValidJoin.replace2 (log := log) (edited := a.roots) (replacement := c.roots)
      (path := p) (f := parent.after) g1 g2
    rw [← e1, ag, hpb] at this
    exact this
  rcases live with ⟨hb, hf⟩ | ⟨v, hv⟩
  · have hL := hfirst hf
    rcases one_hot ht hu ha hL with ⟨h0, -, -⟩ | ⟨-, h1, -⟩ | ⟨h0, -, h2⟩
    · obtain ⟨c, hc, -⟩ := slot1 h0
      rw [hb] at hc
      cases hc
    · exact unary hL h1 hb
    · exact rearr hL h0 h2 hb
  · have h0 := recv_first ho hv
    obtain ⟨-, h1, h2⟩ := one_hot' h0 hu ha hl
    exact binary h0 h1 h2

end VLean.J0
