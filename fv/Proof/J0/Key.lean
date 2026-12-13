/-
Row obligations of the key AIR (AIR 0 of the J0 key) for one child's claims.
Every interaction of the row has count `-live`, and the pairing of its
registers with the child's public values is read off the generated
expressions: `live` is a bit, selector `cur 2` equals it, and the key
values are then the profile slots of that selector. Index and shape facts
about the generated list are checked by the kernel.
-/
import Proof.J0.Ports
import Proof.Swirl.BabyBear
import Proof.Swirl.Row
import Spec.J0.Generated

set_option autoImplicit false
namespace VLean.J0
open Swirl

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

private def groupZeros (j : Nat) : List Expr := [
  .mul (.cur 1) (.sub (.pv (1 + j)) (.cur (6 + j))),
  .mul (.cur 2) (.cur (22 + j)),
  .mul (.add (.cur 2) (.cur 3)) (.cur (38 + j)),
  .mul (.sub (.cur 1) b5) (.cur (55 + j))]

private theorem int_shape : ∀ i ∈ Generated.air0.interactions,
    i.count = .neg (.cur 1) ∧ (i.bus = 15 ∨ i.bus = 35 ∨ i.bus = 36 ∨ i.bus = 80) := by
  decide +kernel

private theorem pv_int : ∀ i < 66, Generated.air0.interactions[i]? = some (pvInt i) := by
  decide +kernel

private theorem cache_int : Generated.air0.interactions[66]? = some cacheInt := by decide +kernel
private theorem pre_int : Generated.air0.interactions[67]? = some preInt := by decide +kernel
private theorem bus35 : ∀ i ∈ Generated.air0.interactions, i.bus = 35 → i = cacheInt := by decide +kernel
private theorem group_mem : ∀ j < 16, ∀ e ∈ groupZeros j, e ∈ Generated.air0.zeros := by decide +kernel

private theorem bit_live {params : Array F} {r : Frame}
    (hz : ∀ e ∈ Generated.air0.zeros, total params r e = 0) :
    cell r.cur 1 = 0 ∨ cell r.cur 1 = 1 := by
  have h := hz (.mul (.cur 1) (.sub (.cur 1) (.lit 1))) (by decide +kernel)
  simp only [total] at h
  exact babyBear_bit _ h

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

private theorem key_facts {params : Array F} {r : Frame}
    (hz : ∀ e ∈ Generated.air0.zeros, total params r e = 0)
    (hl : cell r.cur 1 = 1) :
    cell r.cur 2 = 1 ∧ cell r.cur 3 = 0 ∧ cell r.cur 4 = 0 ∧
    cell r.cur 5 = 0 ∧ cell r.cur 54 = 0 ∧
    ∀ j < 16, cell r.cur (6 + j) = cell r.pv (1 + j) ∧ cell r.cur (22 + j) = 0 ∧
      cell r.cur (38 + j) = 0 ∧ cell r.cur (55 + j) = 0 := by
  have z2 := hz (.sub (.cur 2) (.cur 1)) (by decide +kernel)
  have z3 := hz (.mul (.cur 3) (.sub (.cur 3) (.lit 1))) (by decide +kernel)
  have z4 := hz (.mul (.cur 4) (.sub (.cur 4) (.lit 1))) (by decide +kernel)
  have z5 := hz (.mul b5 (.sub b5 (.lit 1))) (by decide +kernel)
  have z6 := hz (.sub (.mul (.cur 1) (.cur 5))
    (.add (.cur 3) (.mul (.lit 2) (.add (.cur 4) b5)))) (by decide +kernel)
  have z7 := hz (.sub (.mul (.cur 1) (.cur 54)) (.add (.cur 4) (.mul (.lit 2) b5)))
    (by decide +kernel)
  simp only [total] at z2 z3 z4 z5 z6 z7
  have c2 : cell r.cur 2 = 1 := by grind
  have hb3 := babyBear_bit _ z3
  have hb4 := babyBear_bit _ z4
  have hb5 := babyBear_bit _ z5
  have c34 : cell r.cur 3 = 0 ∧ cell r.cur 4 = 0 := by
    rcases hb3 with h3 | h3 <;> rcases hb4 with h4 | h4 <;> rcases hb5 with h5 | h5 <;>
      grind
  obtain ⟨c3, c4⟩ := c34
  refine ⟨c2, c3, c4, by grind, by grind, ?_⟩
  intro j hj
  have hg : ∀ e ∈ groupZeros j, total params r e = 0 := fun e he => hz e (group_mem j hj e he)
  simp only [groupZeros, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, total] at hg
  obtain ⟨g1, g2, g3, g4⟩ := hg
  refine ⟨by grind, by grind, by grind, by grind⟩

private theorem len8 {α : Type} {l : List α} (h : l.length = 8) :
    ∃ a b c d e f g i, l = [a, b, c, d, e, f, g, i] := by
  match l, h with
  | [a, b, c, d, e, f, g, i], _ => exact ⟨a, b, c, d, e, f, g, i, rfl⟩

private theorem map_range8 {l : List F} {f : Nat → F} (hl : l.length = 8)
    (h : ∀ k < 8, f k = l.getD k 0) : (List.range 8).map f = l := by
  apply List.ext_getElem (by simp [hl])
  intro n h1 h2
  simp only [List.length_map, List.length_range] at h1
  simp [h n h1, List.getElem?_eq_getElem h2]

private theorem pv_cells {p : Pins} {r : Frame} (ps : p.Sized)
    (pv : r.pv = p.profile.toArray) :
    cell r.pv 0 = 1 ∧ (∀ j < 16, cell r.pv (1 + j) = (p.kernelCache ++ p.kernelPre).getD j 0) ∧
      ∀ j < 8, cell r.pv (25 + j) = p.linkPre.getD j 0 := by
  obtain ⟨hkc, hkp, hlc, hlp⟩ := ps
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, ha⟩ := len8 hkc
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hb⟩ := len8 hkp
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, hc⟩ := len8 hlc
  obtain ⟨d0, d1, d2, d3, d4, d5, d6, d7, hd⟩ := len8 hlp
  refine ⟨?_, ?_, ?_⟩
  · simp [cell, pv, Pins.profile]
  · simp only [Nat.forall_lt_succ_right]
    simp [cell, pv, Pins.profile, ha, hb, hc, hd]
  · simp only [Nat.forall_lt_succ_right]
    simp [cell, pv, Pins.profile, ha, hb, hc, hd]

private theorem key_vals {params : Array F} {r : Frame}
    (hz : ∀ e ∈ Generated.air0.zeros, total params r e = 0) (hl : cell r.cur 1 = 1)
    {kc kp : List F} (hkc : kc.length = 8) (hkp : kp.length = 8)
    (hpv : ∀ j < 16, cell r.pv (1 + j) = (kc ++ kp).getD j 0) :
    (List.range 66).map (fun i => cell r.cur (5 + i)) =
      [0] ++ kc ++ kp ++ List.replicate 49 0 := by
  obtain ⟨c2, c3, c4, c5, c54, hg⟩ := key_facts hz hl
  have hlen : (kc ++ kp).length = 16 := by simp [hkc, hkp]
  have hrhs : [0] ++ kc ++ kp ++ List.replicate 49 0 =
      [0] ++ ((kc ++ kp) ++ List.replicate 49 0) := by simp
  have hzero : ∀ n, 17 ≤ n → n < 66 → cell r.cur (5 + n) = 0 := by
    intro n h1 h2
    by_cases a : n < 33
    · have := (hg (n - 17) (by omega)).2.1
      rwa [show 22 + (n - 17) = 5 + n by omega] at this
    by_cases b : n < 49
    · have := (hg (n - 33) (by omega)).2.2.1
      rwa [show 38 + (n - 33) = 5 + n by omega] at this
    by_cases c : n = 49
    · subst c; exact c54
    · have := (hg (n - 50) (by omega)).2.2.2
      rwa [show 55 + (n - 50) = 5 + n by omega] at this
  rw [hrhs]
  apply List.ext_getElem?
  intro n
  by_cases n66 : n < 66
  · by_cases n0 : n = 0
    · subst n0
      simp [c5]
    · rw [List.getElem?_map, List.getElem?_range n66, List.getElem?_append_right (by simp; omega)]
      simp only [Option.map_some, List.length_singleton]
      by_cases n16 : n ≤ 16
      · rw [List.getElem?_append_left (by omega)]
        have h1 := (hg (n - 1) (by omega)).1
        rw [hpv (n - 1) (by omega), show 6 + (n - 1) = 5 + n by omega] at h1
        rw [h1, List.getElem?_eq_getElem (by omega)]
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : n - 1 < (kc ++ kp).length)]
      · rw [List.getElem?_append_right (by omega)]
        rw [List.getElem?_replicate]
        simp [hzero n (by omega) n66]
        omega
  · rw [List.getElem?_map, List.getElem?_eq_none (by simp; omega),
      List.getElem?_eq_none (by simp; omega)]
    rfl

theorem key_sound {p : Pins} {slot : F} {c : Child} {es : List Event}
    {params : Array F} {r : Frame} {out : List Event}
    (ps : p.Sized) (cs : c.Sized) (pv : r.pv = p.profile.toArray)
    (reads : KeyReads es slot c) (h : row Generated.air0 params r = some out)
    (recv : Received out 35 ([slot, 3, 0, 0] ++ c.cache))
    (sub : ∀ e ∈ out, e ∈ es) : Authenticated p c := by
  have _ := cs
  obtain ⟨hz, ho⟩ := row_total h
  have recv' := recv
  rw [ho] at recv'
  obtain ⟨x, hx, hxe⟩ := List.mem_map.mp recv'
  have hxb : x.bus = 35 := by simpa [emit] using congrArg (fun e : Event => e.1.1) hxe
  have hxc := bus35 x hx hxb
  subst hxc
  have hmsg := congrArg (fun e : Event => e.1.2) hxe
  have hcnt := congrArg (fun e : Event => e.2) hxe
  simp only [emit, cacheInt, total, List.map_map, List.cons_append, List.nil_append,
    List.map_cons, List.cons.injEq] at hmsg hcnt
  obtain ⟨c0, -, -, -, hcache⟩ := hmsg
  have hl : cell r.cur 1 = 1 := by grind
  obtain ⟨pv0, pvkey, pvlp⟩ := pv_cells ps pv
  obtain ⟨c2, c3, c4, c5, c54, hg⟩ := key_facts hz hl
  obtain ⟨hkc, hkp, hlc, hlp⟩ := ps
  have hpvkc : ∀ k < 8, cell r.pv (1 + k) = p.kernelCache.getD k 0 := by
    intro k hk
    rw [pvkey k (by omega)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : k < p.kernelCache.length)]
  have hreads : Reads es slot 0 ((List.range 66).map fun i => cell r.cur (5 + i)) := by
    intro n v hv
    rw [List.getElem?_map] at hv
    by_cases hn : n < 66
    · rw [List.getElem?_range hn] at hv
      simp only [Option.map_some, Option.some.injEq] at hv
      have hmem : emit params r (pvInt n) ∈ out := by
        rw [ho]
        exact List.mem_map.mpr ⟨pvInt n, List.mem_of_getElem? (pv_int n hn), rfl⟩
      have := sub _ hmem
      simp only [emit, pvInt, total, List.map_cons, List.map_nil] at this
      rw [c0, hl, hv] at this
      exact this
    · rw [List.getElem?_eq_none (by simp; omega)] at hv
      simp at hv
  have hpre : Received es 36 (slot :: (List.range 8).map fun k => total params r (lpre k)) := by
    have hmem : emit params r preInt ∈ out := by
      rw [ho]
      exact List.mem_map.mpr ⟨preInt, List.mem_of_getElem? pre_int, rfl⟩
    have := sub _ hmem
    simp only [emit, preInt, total, List.map_cons, List.map_map] at this
    rw [c0, hl] at this
    exact this
  refine ⟨?_, ?_, ?_⟩
  · rw [← key_vals hz hl hkc hkp pvkey]
    exact (reads.key _ (by simp) hreads).symm
  · rw [← hcache]
    refine map_range8 hkc fun k hk => ?_
    obtain ⟨e1, e2, e3, e4⟩ := hg k (by omega)
    have := hpvkc k hk
    show total params r (lcache k) = _
    simp only [lcache, b5, total]
    grind
  · have := reads.pre _ hpre
    rw [← this]
    refine map_range8 hlp fun k hk => ?_
    obtain ⟨e1, e2, e3, e4⟩ := hg k (by omega)
    have := pvlp k hk
    simp only [lpre, b5, total]
    grind
