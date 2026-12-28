/-
Row obligations of the key AIR (AIR 0 of the recursive join key J) for one
child's claims, following Proof/J0/Key.lean. A live row has exactly one of
three selectors, and each selects the profile the child must expose under the
parent's own profile (crates/vlean-join/src/air.rs, KeyAir with flag 2):

  cur 3 (j)  parent at depth 1, child J0 at depth 0
  cur 4 (u)  parent at depth 2, child J at depth 1
  b5    (h)  parent at depth 2, child J at depth 2

Index and shape facts about the generated lists are checked by the kernel.
-/
import Proof.J0.Ports
import Proof.J.Generated
import Proof.Swirl.BabyBear
import Proof.Swirl.Row

set_option autoImplicit false
namespace VLean.J
open Swirl EndToEnd
open J0 (Reads KeyReads Signed Received)

/-- The three kinds of join: J0 over links, J over J0 and J over J. The last
one covers every greater depth. -/
inductive Depth where
  | zero | one | two
  deriving DecidableEq

/-- The key that verifies a join of this depth. -/
def Depth.key : Depth → Kind
  | .zero => .J0
  | .one | .two => .J

/-- The key of the children, whose DAG is the cached commitment of the join. -/
def Depth.dag : Depth → Kind
  | .zero => .L
  | .one => .J0
  | .two => .J

/-- The joins that a recursive join of this depth accepts as children. -/
def Depth.children : Depth → List Depth
  | .zero => []
  | .one => [.zero]
  | .two => [.one, .two]

/-- The 66 public key limbs of a join of this depth. -/
def Depth.profile (pin : Kind → Pin) : Depth → List F
  | .zero => [1] ++ (pin .K).values ++ (pin .L).values ++ List.replicate 33 0
  | .one => [2] ++ (pin .K).values ++ (pin .L).values ++ (pin .J0).values ++ [1] ++
      List.replicate 16 0
  | .two => [2] ++ (pin .K).values ++ (pin .L).values ++ (pin .J0).values ++ [2] ++
      (pin .J).values

/-- The child's public values, cached commitment and VK pre-hash are those of
a join of this depth. -/
structure Authenticated (pin : Kind → Pin) (d : Depth) (c : J0.Child) : Prop where
  keyValues : c.keyValues = d.profile pin
  cache : c.cache = (pin d.dag).cache.toList
  preHash : c.preHash = (pin d.key).preHash.toList

/-- All children of one join have the key committed by the join's own cache. -/
theorem Depth.key_of_mem {d e : Depth} (h : e ∈ d.children) : e.key = d.dag := by
  cases d <;> cases e <;> simp_all [children, key, dag]

/-- The native root check accepts exactly the three profiles above. -/
theorem rootProfile_iff (s : Setup) (out : Export) (values : Array F) :
    rootProfile s out values = true ↔ ∃ d : Depth, out.source = .checked d.key ∧
      out.cache = some (s.pin d.dag).cache ∧ values.toList = d.profile s.pin := by
  obtain ⟨source, cache, pvs⟩ := out
  constructor
  · intro h
    match source, h with
    | .checked .J0, h =>
      simp only [rootProfile, Bool.and_eq_true, beq_iff_eq] at h
      exact ⟨.zero, rfl, h.1, by simpa [Depth.profile] using h.2⟩
    | .checked .J, h =>
      simp only [rootProfile, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with h | h
      · exact ⟨.one, rfl, h.1, by simpa [Depth.profile] using h.2⟩
      · exact ⟨.two, rfl, h.1, by simpa [Depth.profile] using h.2⟩
    | .checked .K, h => simp [rootProfile] at h
    | .checked .L, h => simp [rootProfile] at h
    | .other _, h => simp [rootProfile] at h
  · rintro ⟨d, hs, hc, hv⟩
    simp only at hs hc
    subst hs hc
    cases d <;> simp [rootProfile, Depth.key, Depth.dag, Depth.profile, hv]

private abbrev b5 : Expr := .sub (.sub (.sub (.cur 1) (.cur 2)) (.cur 3)) (.cur 4)

private def pvInt (i : Nat) : Interaction :=
  ⟨15, [.cur 0, .lit 0, .lit (ofNat i), .cur (5 + i)], .neg (.cur 1), 1⟩

private def lcache (k : Nat) : Expr :=
  .add (.add (.add (.mul (.cur 2) (.cur (6 + k))) (.mul (.cur 3) (.cur (22 + k))))
    (.mul (.cur 4) (.cur (38 + k)))) (.mul b5 (.cur (55 + k)))

private def cacheInt : Interaction :=
  ⟨35, [.cur 0, .lit 3, .lit 0, .lit 0] ++ (List.range 8).map lcache, .neg (.cur 1), 1⟩

private def lpre (k : Nat) : Expr :=
  .add (.add (.mul (.cur 2) (.pv (25 + k))) (.mul (.cur 3) (.pv (41 + k))))
    (.mul (.add (.cur 4) b5) (.pv (58 + k)))

private def preInt : Interaction :=
  ⟨36, .cur 0 :: (List.range 8).map lpre, .neg (.cur 1), 1⟩

/-- For each limb, the constraints that copy it from the parent's profile or
clear it, by selector. -/
private def groupZeros (k : Nat) : List Expr := [
  .mul (.cur 1) (.sub (.pv (1 + k)) (.cur (6 + k))),
  .mul (.sub (.cur 1) (.cur 2)) (.sub (.pv (17 + k)) (.cur (22 + k))),
  .mul (.add (.cur 4) b5) (.sub (.pv (33 + k)) (.cur (38 + k))),
  .mul b5 (.sub (.pv (50 + k)) (.cur (55 + k))),
  .mul (.add (.cur 2) (.cur 3)) (.cur (38 + k)),
  .mul (.sub (.cur 1) b5) (.cur (55 + k))]

private theorem int_shape : ∀ i ∈ Generated.air0.interactions,
    i.count = .neg (.cur 1) ∧ (i.bus = 15 ∨ i.bus = 35 ∨ i.bus = 36 ∨ i.bus = 80) := by
  decide +kernel

private theorem pv_int : ∀ i < 66, Generated.air0.interactions[i]? = some (pvInt i) := by
  decide +kernel

private theorem cache_int : ∀ i ∈ Generated.air0.interactions, i.bus = 35 → i = cacheInt := by
  decide +kernel

private theorem pre_int : preInt ∈ Generated.air0.interactions := by decide +kernel

private theorem group_mem : ∀ k < 16, ∀ e ∈ groupZeros k, e ∈ Generated.air0.zeros := by
  decide +kernel

private theorem bit_live {params : Array F} {r : Frame}
    (hz : ∀ e ∈ Generated.air0.zeros, total params r e = 0) :
    cell r.cur 1 = 0 ∨ cell r.cur 1 = 1 := by
  have h := hz (.mul (.cur 1) (.sub (.cur 1) (.lit 1))) (by decide +kernel)
  simp only [total] at h
  exact babyBear_bit _ h

/-- The key AIR only receives, once per live row. -/
theorem key_signed {params : Array F} {r : Frame} {out : List Event}
    (h : row Generated.air0 params r = some out) : Signed out [] [15, 35, 36, 80] := by
  obtain ⟨hz, ho⟩ := row_total h
  intro e he
  rw [ho] at he
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp he
  obtain ⟨hc, hb⟩ := int_shape i hi
  simp only [emit, hc, total]
  rcases bit_live hz with hl | hl
  · left; rw [hl]; decide
  · right; right
    rw [hl]
    refine ⟨by decide, ?_⟩
    rcases hb with hb | hb | hb | hb <;> simp [hb]

private def MidZero : Interaction → Bool
  | ⟨_, [_, .lit z, _, _], _, _⟩ => z == 0
  | _ => false

private theorem pv_mid : ∀ i ∈ Generated.air0.interactions, i.bus = 15 → MidZero i = true := by
  decide +kernel

private theorem mid_zero {i : Interaction} (h : MidZero i = true) :
    ∃ a c d, i.message = [a, .lit 0, c, d] := by
  obtain ⟨b, m, cnt, w⟩ := i
  match m, h with
  | [a, .lit z, c, d], h =>
    simp only [MidZero, beq_iff_eq] at h
    subst h
    exact ⟨a, c, d, rfl⟩

/-- The key AIR never reads the accumulator roots, the public values of AIR 1. -/
theorem key_no_roots {params : Array F} {r : Frame} {out : List Event} {i j v : F}
    (h : row Generated.air0 params r = some out) : ¬ Received out 15 [i, 1, j, v] := by
  intro hr
  obtain ⟨hz, ho⟩ := row_total h
  rw [ho] at hr
  obtain ⟨x, hx, hxe⟩ := List.mem_map.mp hr
  have hb : x.bus = 15 := by
    have := congrArg (fun e : Event => e.1.1) hxe
    simpa [emit] using this
  obtain ⟨a, c, d, hm⟩ := mid_zero (pv_mid x hx hb)
  have := congrArg (fun e : Event => e.1.2) hxe
  simp [emit, hm, total] at this

/-- Consecutive cells of a row or of the public values. -/
private def block (a : Array F) (start n : Nat) : List F :=
  (List.range n).map fun k => cell a (start + k)

private theorem block_congr {n : Nat} {f g : Nat → F} (h : ∀ k < n, f k = g k) :
    (List.range n).map f = (List.range n).map g :=
  List.map_congr_left fun k hk => h k (List.mem_range.mp hk)

private theorem block_zero {n : Nat} {f : Nat → F} (h : ∀ k < n, f k = 0) :
    (List.range n).map f = List.replicate n 0 := by
  rw [block_congr h]
  simp [List.map_const']

private theorem block_append (pre xs post : List F) {a : Array F} {start n : Nat}
    (h : a.toList = pre ++ (xs ++ post)) (hs : pre.length = start) (hn : xs.length = n) :
    block a start n = xs := by
  subst hs hn
  apply List.ext_getElem (by simp [block])
  intro k h1 h2
  simp only [block, List.getElem_map, List.getElem_range, cell]
  rw [← Array.getElem?_toList, h, List.getElem?_append_right (by omega),
    Nat.add_sub_cancel_left, List.getElem?_append_left h2, List.getElem?_eq_getElem h2]
  rfl

private theorem values_split (a : Array F) :
    (List.range 66).map (fun i => cell a (5 + i)) =
      [cell a 5] ++ block a 6 16 ++ block a 22 16 ++ block a 38 16 ++ [cell a 54] ++
        block a 55 16 := rfl

private theorem pin_length (p : Pin) : p.values.length = 16 := by simp [Pin.values]

/-- What a live row says about the child, for each selector. -/
private structure Selected (params : Array F) (r : Frame)
    (first depth : F) (third last cache pre : List F) : Prop where
  values : (List.range 66).map (fun i => cell r.cur (5 + i)) =
    [first] ++ block r.pv 1 16 ++ block r.pv 17 16 ++ third ++ [depth] ++ last
  cache : (List.range 8).map (fun k => total params r (lcache k)) = cache
  pre : (List.range 8).map (fun k => total params r (lpre k)) = pre

private theorem key_cases {params : Array F} {r : Frame}
    (hz : ∀ e ∈ Generated.air0.zeros, total params r e = 0) (hl : cell r.cur 1 = 1) :
    cell r.pv 0 = 2 ∧
    ((cell r.pv 49 = 1 ∧ Selected params r 1 0 (List.replicate 16 0) (List.replicate 16 0)
        (block r.pv 17 8) (block r.pv 41 8)) ∨
     (cell r.pv 49 = 2 ∧ Selected params r 2 1 (block r.pv 33 16) (List.replicate 16 0)
        (block r.pv 33 8) (block r.pv 58 8)) ∨
     (cell r.pv 49 = 2 ∧ Selected params r 2 2 (block r.pv 33 16) (block r.pv 50 16)
        (block r.pv 50 8) (block r.pv 58 8))) := by
  have z2 := hz (.cur 2) (by decide +kernel)
  have z3 := hz (.mul (.cur 3) (.sub (.cur 3) (.lit 1))) (by decide +kernel)
  have z4 := hz (.mul (.cur 4) (.sub (.cur 4) (.lit 1))) (by decide +kernel)
  have z5 := hz (.mul b5 (.sub b5 (.lit 1))) (by decide +kernel)
  have zf := hz (.sub (.mul (.cur 1) (.cur 5))
    (.add (.cur 3) (.mul (.lit 2) (.add (.cur 4) b5)))) (by decide +kernel)
  have zd := hz (.sub (.mul (.cur 1) (.cur 54)) (.add (.cur 4) (.mul (.lit 2) b5)))
    (by decide +kernel)
  have zp := hz (.sub (.mul (.cur 1) (.pv 49))
    (.add (.cur 3) (.mul (.lit 2) (.add (.cur 4) b5)))) (by decide +kernel)
  have z0 := hz (.sub (.pv 0) (.lit 2)) (by decide +kernel)
  simp only [total] at z2 z3 z4 z5 zf zd zp z0
  refine ⟨by grind, ?_⟩
  have hg : ∀ k < 16, ∀ e ∈ groupZeros k, total params r e = 0 :=
    fun k hk e he => hz e (group_mem k hk e he)
  simp only [groupZeros, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, total] at hg
  have sel : (cell r.cur 3 = 1 ∧ cell r.cur 4 = 0) ∨ (cell r.cur 3 = 0 ∧ cell r.cur 4 = 1) ∨
      (cell r.cur 3 = 0 ∧ cell r.cur 4 = 0) := by
    rcases babyBear_bit _ z3 with h3 | h3 <;> rcases babyBear_bit _ z4 with h4 | h4 <;>
      rcases babyBear_bit _ z5 with h5 | h5 <;> grind
  have h1 : block r.cur 6 16 = block r.pv 1 16 := block_congr fun k hk => by
    have := hg k hk
    grind
  have h2 : block r.cur 22 16 = block r.pv 17 16 := block_congr fun k hk => by
    have := hg k hk
    grind
  rcases sel with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩
  · refine .inl ⟨by grind, ?_, ?_, ?_⟩
    · have e1 : cell r.cur 5 = 1 := by grind
      have e2 : cell r.cur 54 = 0 := by grind
      have e3 : block r.cur 38 16 = List.replicate 16 0 := block_zero fun k hk => by
        have := hg k hk
        grind
      have e4 : block r.cur 55 16 = List.replicate 16 0 := block_zero fun k hk => by
        have := hg k hk
        grind
      rw [values_split, h1, h2, e1, e2, e3, e4]
    · refine block_congr fun k hk => ?_
      have := hg k (by omega)
      simp only [lcache, b5, total]
      grind
    · refine block_congr fun k hk => ?_
      simp only [lpre, b5, total]
      grind
  · refine .inr (.inl ⟨by grind, ?_, ?_, ?_⟩)
    · have e1 : cell r.cur 5 = 2 := by grind
      have e2 : cell r.cur 54 = 1 := by grind
      have e3 : block r.cur 38 16 = block r.pv 33 16 := block_congr fun k hk => by
        have := hg k hk
        grind
      have e4 : block r.cur 55 16 = List.replicate 16 0 := block_zero fun k hk => by
        have := hg k hk
        grind
      rw [values_split, h1, h2, e1, e2, e3, e4]
    · refine block_congr fun k hk => ?_
      have := hg k (by omega)
      simp only [lcache, b5, total]
      grind
    · refine block_congr fun k hk => ?_
      simp only [lpre, b5, total]
      grind
  · refine .inr (.inr ⟨by grind, ?_, ?_, ?_⟩)
    · have e1 : cell r.cur 5 = 2 := by grind
      have e2 : cell r.cur 54 = 2 := by grind
      have e3 : block r.cur 38 16 = block r.pv 33 16 := block_congr fun k hk => by
        have := hg k hk
        grind
      have e4 : block r.cur 55 16 = block r.pv 50 16 := block_congr fun k hk => by
        have := hg k hk
        grind
      rw [values_split, h1, h2, e1, e2, e3, e4]
    · refine block_congr fun k hk => ?_
      have := hg k (by omega)
      simp only [lcache, b5, total]
      grind
    · refine block_congr fun k hk => ?_
      simp only [lpre, b5, total]
      grind

/-- The key limbs read by a live row, its cache and its pre-hash are those of
an admissible child of a join with the row's own public profile. -/
private theorem key_child {pin : Kind → Pin} {d : Depth} {params : Array F} {r : Frame}
    (pv : r.pv = (d.profile pin).toArray)
    (hz : ∀ e ∈ Generated.air0.zeros, total params r e = 0) (hl : cell r.cur 1 = 1) :
    ∃ e ∈ d.children,
      (List.range 66).map (fun i => cell r.cur (5 + i)) = e.profile pin ∧
      (List.range 8).map (fun k => total params r (lcache k)) = (pin e.dag).cache.toList ∧
      (List.range 8).map (fun k => total params r (lpre k)) = (pin e.key).preHash.toList := by
  have list : r.pv.toList = d.profile pin := by simp [pv]
  obtain ⟨tag, cases⟩ := key_cases hz hl
  have at0 (x : F) (xs : List F) (h : r.pv.toList = x :: xs) : cell r.pv 0 = x := by
    simp [cell, ← Array.getElem?_toList, h]
  have at49 (pre : List F) (x : F) (post : List F) (h : r.pv.toList = pre ++ ([x] ++ post))
      (hp : pre.length = 49) : cell r.pv 49 = x := by
    simpa [block] using block_append pre [x] post h hp rfl
  cases d with
  | zero =>
    have := at0 1 _ (by rw [list]; simp [Depth.profile]; rfl)
    rw [this] at tag
    exact absurd tag (by decide)
  | one =>
    have hd := at49 ([2] ++ (pin .K).values ++ (pin .L).values ++ (pin .J0).values) 1
      (List.replicate 16 0) (by simp [list, Depth.profile]) (by simp [pin_length])
    have hk := block_append [2] (pin .K).values
      ((pin .L).values ++ (pin .J0).values ++ [1] ++ List.replicate 16 0) (start := 1)
      (by rw [list]; simp [Depth.profile]) rfl (pin_length _)
    have hlk := block_append ([2] ++ (pin .K).values) (pin .L).values
      ((pin .J0).values ++ [1] ++ List.replicate 16 0) (start := 17)
      (by rw [list]; simp [Depth.profile]) (by simp [pin_length]) (pin_length _)
    have hlc := block_append ([2] ++ (pin .K).values) (pin .L).cache.toList
      ((pin .L).preHash.toList ++ (pin .J0).values ++ [1] ++ List.replicate 16 0)
      (start := 17) (n := 8) (by rw [list]; simp [Depth.profile, Pin.values])
      (by simp [pin_length]) (by simp)
    have hjp := block_append ([2] ++ (pin .K).values ++ (pin .L).values ++ (pin .J0).cache.toList)
      (pin .J0).preHash.toList ([1] ++ List.replicate 16 0) (start := 41) (n := 8)
      (by rw [list]; simp [Depth.profile, Pin.values]) (by simp [pin_length]) (by simp)
    rcases cases with ⟨_, s⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · refine ⟨.zero, by simp [Depth.children], ?_, s.cache.trans hlc, s.pre.trans hjp⟩
      rw [s.values, hk, hlk]
      simp only [Depth.profile, List.append_assoc]
      rfl
    · exact absurd (hd.symm.trans h) (by decide)
    · exact absurd (hd.symm.trans h) (by decide)
  | two =>
    have hd := at49 ([2] ++ (pin .K).values ++ (pin .L).values ++ (pin .J0).values) 2
      (pin .J).values (by simp [list, Depth.profile]) (by simp [pin_length])
    have hk := block_append [2] (pin .K).values
      ((pin .L).values ++ (pin .J0).values ++ [2] ++ (pin .J).values) (start := 1)
      (by rw [list]; simp [Depth.profile]) rfl (pin_length _)
    have hlk := block_append ([2] ++ (pin .K).values) (pin .L).values
      ((pin .J0).values ++ [2] ++ (pin .J).values) (start := 17)
      (by rw [list]; simp [Depth.profile]) (by simp [pin_length]) (pin_length _)
    have hj0 := block_append ([2] ++ (pin .K).values ++ (pin .L).values) (pin .J0).values
      ([2] ++ (pin .J).values) (start := 33)
      (by rw [list]; simp [Depth.profile]) (by simp [pin_length]) (pin_length _)
    have hj0c := block_append ([2] ++ (pin .K).values ++ (pin .L).values)
      (pin .J0).cache.toList ((pin .J0).preHash.toList ++ [2] ++ (pin .J).values)
      (start := 33) (n := 8) (by rw [list]; simp [Depth.profile, Pin.values])
      (by simp [pin_length]) (by simp)
    have hj := block_append
      ([2] ++ (pin .K).values ++ (pin .L).values ++ (pin .J0).values ++ [2]) (pin .J).values
      [] (start := 50)
      (by rw [list]; simp [Depth.profile]) (by simp [pin_length]) (pin_length _)
    have hjc := block_append
      ([2] ++ (pin .K).values ++ (pin .L).values ++ (pin .J0).values ++ [2])
      (pin .J).cache.toList (pin .J).preHash.toList (start := 50) (n := 8)
      (by rw [list]; simp [Depth.profile, Pin.values]) (by simp [pin_length]) (by simp)
    have hjp := block_append
      ([2] ++ (pin .K).values ++ (pin .L).values ++ (pin .J0).values ++ [2] ++
        (pin .J).cache.toList) (pin .J).preHash.toList [] (start := 58) (n := 8)
      (by rw [list]; simp [Depth.profile, Pin.values]) (by simp [pin_length]) (by simp)
    rcases cases with ⟨h, _⟩ | ⟨_, s⟩ | ⟨_, s⟩
    · exact absurd (hd.symm.trans h) (by decide)
    · refine ⟨.one, by simp [Depth.children], ?_, s.cache.trans hj0c, s.pre.trans hjp⟩
      rw [s.values, hk, hlk, hj0]
      rfl
    · refine ⟨.two, by simp [Depth.children], ?_, s.cache.trans hjc, s.pre.trans hjp⟩
      rw [s.values, hk, hlk, hj0, hj]
      rfl

/-- A row that receives the child's cached commitment authenticates the child
under the profile of the current join. A join of depth 1 gets a J0 at depth 0.
One of depth 2 gets a J at depth 1 or 2. The profile of J0 itself never
satisfies the constraints of this AIR. -/
theorem key_sound {pin : Kind → Pin} {d : Depth} {slot : F} {c : J0.Child} {es : List Event}
    {params : Array F} {r : Frame} {out : List Event}
    (pv : r.pv = (d.profile pin).toArray)
    (reads : KeyReads es slot c) (h : row Generated.air0 params r = some out)
    (recv : Received out 35 ([slot, 3, 0, 0] ++ c.cache))
    (sub : ∀ e ∈ out, e ∈ es) : ∃ e ∈ d.children, Authenticated pin e c := by
  obtain ⟨hz, ho⟩ := row_total h
  rw [ho] at recv
  obtain ⟨x, hx, hxe⟩ := List.mem_map.mp recv
  have hxb : x.bus = 35 := by simpa [emit] using congrArg (fun e : Event => e.1.1) hxe
  have hxc := cache_int x hx hxb
  subst hxc
  have hmsg := congrArg (fun e : Event => e.1.2) hxe
  have hcnt := congrArg (fun e : Event => e.2) hxe
  simp only [emit, cacheInt, total, List.map_map, List.cons_append, List.nil_append,
    List.map_cons, List.cons.injEq] at hmsg hcnt
  obtain ⟨c0, -, -, -, hcache⟩ := hmsg
  have hl : cell r.cur 1 = 1 := by grind
  have hreads : Reads es slot 0 ((List.range 66).map fun i => cell r.cur (5 + i)) := by
    intro n v hv
    rw [List.getElem?_map] at hv
    by_cases hn : n < 66
    · rw [List.getElem?_range hn] at hv
      simp only [Option.map_some, Option.some.injEq] at hv
      have := sub (emit params r (pvInt n)) (by
        rw [ho]
        exact List.mem_map.mpr ⟨pvInt n, List.mem_of_getElem? (pv_int n hn), rfl⟩)
      simp only [emit, pvInt, total, List.map_cons, List.map_nil] at this
      rw [c0, hl, hv] at this
      exact this
    · rw [List.getElem?_eq_none (by simp; omega)] at hv
      simp at hv
  have hpre : Received es 36 (slot :: (List.range 8).map fun k => total params r (lpre k)) := by
    have := sub (emit params r preInt) (by
      rw [ho]
      exact List.mem_map.mpr ⟨preInt, pre_int, rfl⟩)
    simp only [emit, preInt, total, List.map_cons, List.map_map] at this
    rw [c0, hl] at this
    exact this
  obtain ⟨e, he, values, cache, pre⟩ := key_child pv hz hl
  exact ⟨e, he, (reads.key _ (by simp) hreads).symm.trans values, hcache.symm.trans cache,
    (reads.pre _ hpre).symm.trans pre⟩

end VLean.J
