import Proof.K.Exports.Inventory
import Proof.L.Batch
import Proof.Swirl.BabyBear
import Proof.Swirl.Row

set_option autoImplicit false
namespace VLean.K.Exports
open Swirl J0

/-- A unit request on ExportCore (keyed by slot) or JudgmentExport (keyed by index). -/
def CoreRequested (events : List Event) (core : Digest) : Prop :=
  (∃ slot : F, ((45, slot :: core), (1 : F)) ∈ events) ∨
  (∃ index : F, ((120, index :: core), (1 : F)) ∈ events)

/-- The adapter supplies the logged EXPORT_NODE and EXPORT_EMPTY states,
using the signed slots of the production candidate key. -/
def SetupLogged (params : Array F) (log : Log) : Prop :=
  ∃ node empty : Vector F 8,
    (∀ i : Fin 8, params[400 + 2 * i.val]? = some node[i.val]) ∧
    (∀ i : Fin 8, params[401 + 2 * i.val]? = some (-node[i.val])) ∧
    (∀ i : Fin 8, params[416 + 2 * i.val]? = some empty[i.val]) ∧
    ⟨zero, header 85, node.toList⟩ ∈ log ∧
    ⟨zero, header 86, empty.toList⟩ ∈ log

def CompressionRequestsLogged (events : List Event) (log : Log) : Prop :=
  ∀ a b raw : Digest, a.length = 8 → b.length = 8 → raw.length = 8 →
    ((2, a ++ b ++ raw), (1 : F)) ∈ events →
    Call.mk a b (List.zipWith (· + ·) raw a) ∈ log

private def digestAt (a : Array F) (first : Nat) : Digest :=
  (List.range 8).map fun i => cell a (first + i)

private theorem digestAt_length (a : Array F) (first : Nat) :
    (digestAt a first).length = 8 := by simp [digestAt]

private theorem digestAt_pv (a : Array F) (size : a.size = 8) :
    digestAt a 0 = a.toList := by
  apply List.ext_getElem
  · simp [digestAt, size]
  · intro i _ hi
    have h : i < a.size := by simpa using hi
    simp [digestAt, cell, Array.getElem?_eq_getElem h]

private theorem zeroAt {a : Air} {params : Array F} {r : Frame} {out : List Event}
    {e : Expr} (h : row a params r = some out) (he : e ∈ a.zeros) :
    total params r e = 0 :=
  (row_total h).1 e he

private theorem emits {a : Air} {params : Array F} {r : Frame} {out : List Event}
    {i : Interaction} (h : row a params r = some out) (hi : i ∈ a.interactions) :
    emit params r i ∈ out := by
  rw [(row_total h).2]
  exact List.mem_map.mpr ⟨i, hi, rfl⟩

private theorem tree_event {a : Air} {params : Array F} {r : Frame}
    {out : List Event} {msg : List F} {m : F}
    (h : row a params r = some out) (he : ((44, msg), m) ∈ out) :
    ∃ it ∈ a.interactions.filter (fun it => it.bus == 44),
      emit params r it = ((44, msg), m) := by
  rw [(row_total h).2] at he
  obtain ⟨it, hi, he⟩ := List.mem_map.mp he
  have hb : it.bus = 44 := congrArg (fun e : Event => e.1.1) he
  exact ⟨it, List.mem_filter.mpr ⟨hi, by simp [hb]⟩, he⟩

private theorem minus_one_mul (x : F) : x * (-1) = -x := by
  apply Fin.ext
  rw [Fin.val_mul, Fin.val_neg x]
  change x.val * (2013265921 - 1) % 2013265921 = _
  rw [show 2013265921 - 1 = 2013265920 by decide]
  have hx := x.isLt
  split <;> omega

private theorem add_neg_right (x y : F) : (-y + x) + y = x := by
  apply Fin.ext
  have hx := x.isLt
  have hy := y.isLt
  simp only [Fin.val_add, Fin.val_neg]
  split <;> omega

private theorem add_neg_left (x y : F) : (x + -y) + y = x := by
  apply Fin.ext
  have hx := x.isLt
  have hy := y.isLt
  simp only [Fin.val_add, Fin.val_neg]
  split <;> omega

private theorem active {a : Air} {params : Array F} {r : Frame} {out : List Event}
    {col : Nat} (h : row a params r = some out)
    (hbit : Expr.mul (.cur 0) (.add (.lit (-1)) (.cur 0)) ∈ a.zeros)
    (hinactive : Expr.mul (.add (.lit 1) (.mul (.cur 0) (.lit (-1)))) (.cur col) ∈ a.zeros)
    (hm : -cell r.cur col ≠ 0) : cell r.cur 0 = 1 := by
  have hz := zeroAt h hbit
  have hc := zeroAt h hinactive
  change cell r.cur 0 * (-1 + cell r.cur 0) = 0 at hz
  change (1 + cell r.cur 0 * (-1)) * cell r.cur col = 0 at hc
  rcases (babyBear_mul_eq_zero _ _).mp hz with hg | hg
  · rw [hg, Fin.zero_mul] at hc
    change (1 : F) * cell r.cur col = 0 at hc
    have he : cell r.cur col = 0 := by simpa only [Fin.one_mul] using hc
    exact (hm (by rw [he]; rfl)).elim
  · have eq := congrArg (fun x : F => x + 1) hg
    simpa [add_neg_right] using eq

private theorem air3_count_bit {params : Array F} {r : Frame} {out : List Event}
    (h : row air3 params r = some out) :
    cell r.cur 0 + cell r.cur 8 * (-1) = 0 ∨ cell r.cur 0 + cell r.cur 8 * (-1) = 1 := by
  have hz := zeroAt h (e := .mul
    (.add (.cur 0) (.mul (.cur 8) (.lit (-1))))
    (.add (.add (.lit (-1)) (.cur 0)) (.mul (.cur 8) (.lit (-1))))) (by decide)
  change (cell r.cur 0 + cell r.cur 8 * (-1)) * ((-1 + cell r.cur 0) + cell r.cur 8 * (-1)) = 0 at hz
  have assoc (x y z : F) : (x + y) + z = x + (y + z) := by
    apply Fin.ext
    simp only [Fin.val_add]
    omega
  rw [assoc] at hz
  rcases (babyBear_mul_eq_zero _ _).mp hz with hz | hz
  · exact .inl hz
  · have eq := congrArg (fun x : F => x + 1) hz
    exact .inr (by simpa [add_neg_right] using eq)

/-- AIR 3 cannot provide the counter-event needed to match a tree request. -/
theorem air3_tree_count {params : Array F} {r : Frame} {out : List Event}
    {msg : List F} {m : F} (h : row air3 params r = some out) (he : ((44, msg), m) ∈ out) :
    m = 0 ∨ m = 1 := by
  obtain ⟨it, hit, eq⟩ := tree_event h he
  have hit' : it = air3.interactions[3]'(by decide) := List.mem_singleton.mp hit
  subst it
  have hm : cell r.cur 0 + cell r.cur 8 * (-1) = m := congrArg Prod.snd eq
  rw [← hm]
  exact air3_count_bit h

/-- AIR 3's first row either exposes the logged empty export digest or
issues a unit tree request at start index zero. -/
theorem air3_first_row {params : Array F} {r : Frame} {out : List Event} {log : Log}
    (h : row air3 params r = some out) (first : r.first = true) (size : r.pv.size = 8)
    (setup : SetupLogged params log) :
    Hash log 86 [] r.pv.toList ∨
      ∃ count : F, ((44, [0, count] ++ r.pv.toList), (1 : F)) ∈ out := by
  have hg := zeroAt h (e := .mul .first (.sub (.cur 0) (.lit 1))) (by decide)
  simp only [total, first, ite_true, Fin.one_mul] at hg
  have g : cell r.cur 0 = 1 := by grind
  rcases air3_count_bit h with h0 | h1
  · rw [g, minus_one_mul] at h0
    have one : cell r.cur 8 = 1 := by
      have eq := congrArg (fun x : F => x + cell r.cur 8) h0
      simpa [add_neg_left] using eq.symm
    obtain ⟨_, empty, _, _, slots, _, logged⟩ := setup
    have hp : digestAt r.pv 0 = empty.toList := by
      apply List.ext_getElem
      · simp [digestAt_length]
      · intro i _ hi
        have hi' : i < 8 := by simpa using hi
        have he : .mul (.cur 8) (.sub (.pv i) (.param (416 + 2 * i))) ∈ air3.zeros := by
          apply List.mem_append_left
          apply List.mem_append_right
          exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi', rfl⟩
        have hz := zeroAt h he
        simp only [total, one, Fin.one_mul] at hz
        have hc : cell params (416 + 2 * i) = empty[i] := by simp [cell, slots ⟨i, hi'⟩]
        rw [hc] at hz
        simp only [digestAt, List.getElem_map, List.getElem_range, Nat.zero_add,
          Vector.getElem_toList]
        grind
    rw [digestAt_pv _ size] at hp
    left
    rw [hp]
    exact .step logged .done
  · right
    refine ⟨cell r.cur 3, ?_⟩
    have he := emits h (i := air3.interactions[3]'(by decide)) (by decide)
    change ((44, [0, cell r.cur 3] ++ digestAt r.pv 0),
      cell r.cur 0 + cell r.cur 8 * (-1)) ∈ out at he
    simpa only [digestAt_pv _ size, h1] using he

/-- A nonzero AIR 4 ExportTree provider opens a core and issues its unit
declaration or judgment request on the same row. -/
theorem air4_provider {params : Array F} {r : Frame} {out : List Event}
    {msg : List F} {m : F} (h : row air4 params r = some out)
    (he : ((44, msg), m) ∈ out) (nonzero : m ≠ 0) :
    ∃ index : F, ∃ core : Digest, msg = [index, 1] ++ core ∧ CoreRequested out core := by
  obtain ⟨it, hit, eq⟩ := tree_event h he
  have hit' : it = air4.interactions[5]'(by decide) := List.mem_singleton.mp hit
  subst it
  have hm : -cell r.cur 15 = m := congrArg Prod.snd eq
  have hmsg : [cell r.cur 1, 1] ++ digestAt r.cur 7 = msg :=
    congrArg (fun e : Event => e.1.2) eq
  have g := active h (col := 15) (by decide) (by decide) (hm ▸ nonzero)
  refine ⟨cell r.cur 1, digestAt r.cur 7, hmsg.symm, ?_⟩
  have hz := zeroAt h (e := .mul (.cur 6) (.add (.lit (-1)) (.cur 6))) (by decide)
  change cell r.cur 6 * (-1 + cell r.cur 6) = 0 at hz
  rcases (babyBear_mul_eq_zero _ _).mp hz with hz | hz
  · left
    refine ⟨cell r.cur 4, ?_⟩
    have hc := emits h (i := air4.interactions[3]'(by decide)) (by decide)
    change ((45, cell r.cur 4 :: digestAt r.cur 7), cell r.cur 0 + cell r.cur 6 * (-1)) ∈ out at hc
    rw [g, hz] at hc
    exact hc
  · right
    refine ⟨cell r.cur 1, ?_⟩
    have eq := congrArg (fun x : F => x + 1) hz
    have hj : cell r.cur 6 = 1 := by simpa [add_neg_right] using eq
    have hc := emits h (i := air4.interactions[4]'(by decide)) (by decide)
    change ((120, cell r.cur 1 :: digestAt r.cur 7), cell r.cur 6) ∈ out at hc
    simpa only [hj] using hc

/-- A matching AIR 5 provider logs an EXPORT_NODE hash and requests both
children at the start and count cells specified by the same row. -/
theorem air5_provider {params : Array F} {r : Frame} {out events : List Event}
    {msg : List F} {m : F} {log : Log}
    (h : row air5 params r = some out) (he : ((44, msg), m) ∈ out) (notZero : m ≠ 0)
    (notRequest : m ≠ 1) (included : ∀ e ∈ out, e ∈ events)
    (setup : SetupLogged params log) (compress : CompressionRequestsLogged events log) :
    ∃ start count leftCount : F, ∃ left right root : Digest,
      msg = [start, count] ++ root ∧ Hash log 85 [left, right] root ∧
      ((44, [start, leftCount] ++ left), (1 : F)) ∈ events ∧
      ((44, [start + leftCount, count - leftCount] ++ right), (1 : F)) ∈ events := by
  obtain ⟨it, hit, eq⟩ := tree_event h he
  have hit' : it = air5.interactions[13]'(by decide) ∨ it = air5.interactions[14]'(by decide) ∨
      it = air5.interactions[17]'(by decide) := by
    change it ∈ [air5.interactions[13]'(by decide), air5.interactions[14]'(by decide), air5.interactions[17]'(by decide)] at hit
    simpa only [List.mem_cons, List.not_mem_nil, or_false] using hit
  have gBit : cell r.cur 0 = 0 ∨ cell r.cur 0 = 1 := by
    have hz := zeroAt h (e := .mul (.cur 0) (.add (.lit (-1)) (.cur 0))) (by decide)
    change cell r.cur 0 * (-1 + cell r.cur 0) = 0 at hz
    rcases (babyBear_mul_eq_zero _ _).mp hz with z | z
    · exact .inl z
    · have eq := congrArg (fun x : F => x + 1) z
      exact .inr (by simpa [add_neg_right] using eq)
  have noRequest (eq : cell r.cur 0 = m) : False := by
    rcases gBit with z | o
    · exact notZero (eq ▸ z)
    · exact notRequest (eq ▸ o)
  rcases hit' with rfl | rfl | rfl
  · exact (noRequest (congrArg Prod.snd eq)).elim
  · exact (noRequest (congrArg Prod.snd eq)).elim
  have hm : -cell r.cur 48 = m := congrArg Prod.snd eq
  have g := active h (col := 48) (by decide) (by decide) (by rw [hm]; exact notZero)
  let left := digestAt r.cur 16
  let right := digestAt r.cur 24
  let mid := digestAt r.cur 32
  let root := digestAt r.cur 40
  have hmsg : [cell r.cur 1, cell r.cur 2] ++ root = msg :=
    congrArg (fun e : Event => e.1.2) eq
  refine ⟨cell r.cur 1, cell r.cur 2, cell r.cur 3, left, right, root, hmsg.symm, ?_, ?_, ?_⟩
  · obtain ⟨node, _, nodeSlots, negativeSlots, _, logged, _⟩ := setup
    let seed := (List.range 8).map fun i => cell params (400 + 2 * i)
    let raw1 := (List.range 8).map fun i => cell params (401 + 2 * i) + cell r.cur (32 + i)
    let raw2 := (List.range 8).map fun i => cell r.cur (40 + i) + cell r.cur (32 + i) * (-1)
    have h1 := emits h (i := air5.interactions[15]'(by decide)) (by decide)
    have h2 := emits h (i := air5.interactions[16]'(by decide)) (by decide)
    change ((2, seed ++ left ++ raw1), cell r.cur 0) ∈ out at h1
    change ((2, mid ++ right ++ raw2), cell r.cur 0) ∈ out at h2
    rw [g] at h1 h2
    have c1 := compress seed left raw1 (by simp [seed]) (digestAt_length _ _) (by simp [raw1])
      (included _ h1)
    have c2 := compress mid right raw2 (digestAt_length _ _) (digestAt_length _ _)
      (by simp [raw2]) (included _ h2)
    have lhs : seed = node.toList := by
      apply List.ext_getElem
      · simp [seed]
      · intro i hi _
        have hi' : i < 8 := by simpa [seed] using hi
        simp [seed, cell, nodeSlots ⟨i, hi'⟩]
    have out1 : List.zipWith (· + ·) raw1 seed = mid := by
      apply List.ext_getElem
      · simp [raw1, seed, mid, digestAt_length]
      · intro i hi _
        have hi' : i < 8 := by simpa [raw1, seed] using hi
        simp [raw1, seed, mid, digestAt, cell,
          negativeSlots ⟨i, hi'⟩, nodeSlots ⟨i, hi'⟩, add_neg_right]
    have out2 : List.zipWith (· + ·) raw2 mid = root := by
      apply List.ext_getElem
      · simp [raw2, mid, root, digestAt_length]
      · intro i _ _
        simp [raw2, mid, root, digestAt, minus_one_mul, add_neg_left]
    rw [out1, lhs] at c1
    rw [out2] at c2
    exact .step logged (.step c1 (.step c2 .done))
  · have hl := emits h (i := air5.interactions[13]'(by decide)) (by decide)
    change ((44, [cell r.cur 1, cell r.cur 3] ++ left), cell r.cur 0) ∈ out at hl
    exact included _ (g ▸ hl)
  · have hr := emits h (i := air5.interactions[14]'(by decide)) (by decide)
    change ((44, [cell r.cur 1 + cell r.cur 3, cell r.cur 2 + cell r.cur 3 * (-1)] ++ right),
      cell r.cur 0) ∈ out at hr
    rw [g, minus_one_mul, ← Fin.sub_eq_add_neg] at hr
    exact included _ hr

end VLean.K.Exports
