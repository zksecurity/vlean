import Proof.K.LevelNorm.Rank
import Proof.K.LevelNorm.Routing

/-! Each listed member of AIR 229 applies its Lean rule. A selected row reads
its level and array records from the checked stores, takes the facts of the
other buses from the premises below, and takes the facts of the four buses
proved here from requests of smaller rank. -/

set_option autoImplicit false
namespace VLean.K.LevelNorm
open Swirl Expressions Core
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

/-! ### Premises on the buses that this proof only reads -/

/-- Unit facts of the LOffset bus. -/
def Offsets (traces : List (Option Trace)) (events : List Event) : Prop :=
  ∀ {l b n : F}, ((112, [l, b, n]), (1 : F)) ∈ events →
    LOffset (Levels.read traces l) (Levels.read traces b) n.val

/-- Unit facts of the LMaxS bus. -/
def Maxes (traces : List (Option Trace)) (events : List Event) : Prop :=
  ∀ {a b out : F}, ((113, [a, b, out]), (1 : F)) ∈ events →
    LMaxS (Levels.read traces a) (Levels.read traces b) (Levels.read traces out)

/-- Unit facts of the LIMaxS bus. -/
def IMaxes (traces : List (Option Trace)) (events : List Event) : Prop :=
  ∀ {a b out : F}, ((114, [a, b, out]), (1 : F)) ∈ events →
    LIMaxS (Levels.read traces a) (Levels.read traces b) (Levels.read traces out)

/-- Unit facts of the LLt bus. -/
def Orders (traces : List (Option Trace)) (events : List Event) : Prop :=
  ∀ {a b : F}, ((140, [a, b]), (1 : F)) ∈ events →
    LLt (Levels.read traces a) (Levels.read traces b)

/-- Unit facts of the LFlat bus. -/
def Flats (traces : List (Option Trace)) (events : List Event) : Prop :=
  ∀ {m t : F}, ((141, [m, t]), (1 : F)) ∈ events →
    LFlat (Levels.read traces m) (Levels.read traces t)

/-- Unit facts of the LDomN bus. -/
def Dominations (traces : List (Option Trace)) (events : List Event) : Prop :=
  ∀ {m args : F}, ((146, [m, args]), (1 : F)) ∈ events →
    LDomN (Levels.read traces m) (Arrays.readLevels traces args)

/-- The checked batch with the facts of the buses that the rows read. -/
structure Setting (key : OracleCircuit) (params : Array F) (pvs : List (Array F))
    (heights : List (Option Nat)) (traces : List (Option Trace)) (events : List Event) : Prop where
  batch : Batch key params pvs heights traces events
  levels : Levels.checkAir key = true
  arrays : Arrays.checkInventory key = true
  inventory : checkInventory key = true
  offsets : Offsets traces events
  maxes : Maxes traces events
  imaxes : IMaxes traces events
  orders : Orders traces events
  flats : Flats traces events
  dominations : Dominations traces events

/-- The four relations at every request of rank below `bound`. -/
structure Below (traces : List (Option Trace)) (events : List Event) (bound : Nat) : Prop where
  norm : ∀ {u n : F}, ((142, [u, n]), (1 : F)) ∈ events →
    normRank (Levels.read traces u) < bound →
    LNorm (Levels.read traces u) (Levels.read traces n)
  arg : ∀ {u x : F}, ((143, [u, x]), (1 : F)) ∈ events →
    argRank (Levels.read traces u) < bound →
    LArg (Levels.read traces u) (Levels.read traces x)
  list : ∀ {u off args out first maxoff : F},
    ((144, [u, off, args, out, first, maxoff]), (1 : F)) ∈ events →
    listRank (Levels.read traces u) < bound →
    LNList (Levels.read traces u) off.val (Arrays.readLevels traces args)
      (Levels.read traces out) (Levels.read traces first) maxoff.val
  dom : ∀ {u args : F}, ((145, [u, args]), (1 : F)) ∈ events →
    domRank (Levels.read traces u) < bound →
    LDom (Levels.read traces u) (Arrays.readLevels traces args)

theorem val_add {a b : F} (ha : a.val < 2 ^ 28) (hb : b.val < 2 ^ 28) :
    (a + b).val = a.val + b.val := by
  rw [Fin.val_add, Nat.mod_eq_of_lt (by omega : a.val + b.val < 2013265921)]

section Members

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {r : Frame} {bound : Nat}

/-- rule/order.rs `Rule::level_normal("atom")`. -/
theorem normAtom_sound (s : Setting key params pvs heights traces events)
    (h : Live params events normAtom r) {u n : F}
    (message : normAtom.message.map (total params r) = [u, n]) :
    LNorm (Levels.read traces u) (Levels.read traces n) := by
  have eqs : [cell r.cur 23, cell r.cur 23] = [u, n] := message
  simp only [List.cons.injEq, and_true] at eqs
  obtain ⟨rfl, rfl⟩ := eqs
  have shape : Shape (Levels.read traces) (cell r.cur 30) (cell r.cur 31) (cell r.cur 32)
      (cell r.cur 33) := h.shape s.batch s.levels (start := 30) (by decide)
  have offset : LOffset (Levels.read traces (cell r.cur 23)) (Levels.read traces (cell r.cur 30))
      (cell r.cur 20).val :=
    s.offsets (h.request (bus := 112) (message := [c 23, c 30, c 20]) (by decide))
  have kind := h.poly (e := .mul (c 31) (.add (k (-1)) (c 31))) (by decide)
  simp only [total] at kind
  refine .lnorm_atom _ _ _ offset ?_
  rcases (babyBear_mul_eq_zero _ _).mp kind with z | o
  · exact .inl (shape.zero_of_tag z)
  · exact .inr ⟨_, shape.param_of_tag (by grind)⟩

/-- rule/order.rs `Rule::level_normal("imax")`. -/
theorem normIMax_sound (s : Setting key params pvs heights traces events)
    (below : Below traces events bound) (h : Live params events normIMax r) {u n : F}
    (message : normIMax.message.map (total params r) = [u, n])
    (rank : normRank (Levels.read traces u) ≤ bound) :
    LNorm (Levels.read traces u) (Levels.read traces n) := by
  have eqs : [cell r.cur 61, cell r.cur 75] = [u, n] := message
  simp only [List.cons.injEq, and_true] at eqs
  obtain ⟨rfl, rfl⟩ := eqs
  have shape : Shape (Levels.read traces) (cell r.cur 82) (cell r.cur 83) (cell r.cur 84)
      (cell r.cur 85) := h.shape s.batch s.levels (start := 82) (by decide)
  have tag : cell r.cur 83 = 4 := h.column (col := 83) (rhs := k 4) (by decide)
  have left : cell r.cur 84 = cell r.cur 20 := h.column (col := 84) (rhs := c 20) (by decide)
  have right : cell r.cur 85 = cell r.cur 34 := h.column (col := 85) (rhs := c 34) (by decide)
  have node := shape.imax_of_tag tag
  rw [left, right] at node
  have offset : LOffset (Levels.read traces (cell r.cur 61)) (Levels.read traces (cell r.cur 82))
      (cell r.cur 55).val :=
    s.offsets (h.request (bus := 112) (message := [c 61, c 82, c 55]) (by decide))
  rw [node] at offset
  have big : size (Levels.read traces (cell r.cur 20)) + size (Levels.read traces (cell r.cur 34))
      + 1 ≤ size (Levels.read traces (cell r.cur 61)) := by
    rcases offset_size offset with same | lt
    · rw [same, size_imax]
    · rw [size_imax] at lt
      exact Nat.le_of_lt lt
  have topL := normTop_le (Levels.read traces (cell r.cur 20))
  have topR := normTop_le (Levels.read traces (cell r.cur 34))
  unfold normRank at rank
  have reqL : ((142, [cell r.cur 20, cell r.cur 27]), (1 : F)) ∈ events :=
    h.request (bus := 142) (message := [c 20, c 27]) (by decide)
  have reqR : ((142, [cell r.cur 34, cell r.cur 41]), (1 : F)) ∈ events :=
    h.request (bus := 142) (message := [c 34, c 41]) (by decide)
  have normL := below.norm reqL (by unfold normRank; omega)
  have normR := below.norm reqR (by unfold normRank; omega)
  have combine : LIMaxS (Levels.read traces (cell r.cur 27)) (Levels.read traces (cell r.cur 41))
      (Levels.read traces (cell r.cur 68)) :=
    s.imaxes (h.request (bus := 114) (message := [c 27, c 41, c 68]) (by decide))
  have inner : LOffset (Levels.read traces (cell r.cur 68)) (Levels.read traces (cell r.cur 48))
      (cell r.cur 58).val :=
    s.offsets (h.request (bus := 112) (message := [c 68, c 48, c 58]) (by decide))
  have outer : LOffset (Levels.read traces (cell r.cur 75)) (Levels.read traces (cell r.cur 48))
      (cell r.cur 55 + cell r.cur 58).val :=
    s.offsets (h.request (bus := 112) (message := [c 75, c 48, .add (c 55) (c 58)]) (by decide))
  have shiftBound : (cell r.cur 55).val < 2 ^ 28 := h.bound (col := 55) (by decide)
  have innerBound : (cell r.cur 58).val < 2 ^ 28 := h.bound (col := 58) (by decide)
  rw [val_add shiftBound innerBound, Nat.add_comm] at outer
  exact .lnorm_imax _ _ _ _ _ _ _ _ _ _ offset normL normR combine inner outer

/-- rule/order.rs `Rule::level_normal("max")`. -/
theorem normMax_sound (s : Setting key params pvs heights traces events)
    (below : Below traces events bound) (h : Live params events normMax r) {u n : F}
    (message : normMax.message.map (total params r) = [u, n])
    (rank : normRank (Levels.read traces u) ≤ bound) :
    LNorm (Levels.read traces u) (Levels.read traces n) := by
  have eqs : [cell r.cur 36, cell r.cur 46] = [u, n] := message
  simp only [List.cons.injEq, and_true] at eqs
  obtain ⟨rfl, rfl⟩ := eqs
  have shape : Shape (Levels.read traces) (cell r.cur 53) (cell r.cur 54) (cell r.cur 55)
      (cell r.cur 56) := h.shape s.batch s.levels (start := 53) (by decide)
  have tag : cell r.cur 54 = 3 := h.column (col := 54) (rhs := k 3) (by decide)
  have node := shape.max_of_tag tag
  have offset : LOffset (Levels.read traces (cell r.cur 36)) (Levels.read traces (cell r.cur 53))
      (cell r.cur 33).val :=
    s.offsets (h.request (bus := 112) (message := [c 36, c 53, c 33]) (by decide))
  have reqList : ((144, [cell r.cur 53, cell r.cur 33, cell r.cur 20, cell r.cur 46,
      cell r.cur 26, cell r.cur 43]), (1 : F)) ∈ events :=
    h.request (bus := 144) (message := [c 53, c 33, c 20, c 46, c 26, c 43]) (by decide)
  have reqDom : ((145, [cell r.cur 53, cell r.cur 20]), (1 : F)) ∈ events :=
    h.request (bus := 145) (message := [c 53, c 20]) (by decide)
  have ranks : listRank (Levels.read traces (cell r.cur 53)) < bound ∧
      domRank (Levels.read traces (cell r.cur 53)) < bound := by
    unfold normRank at rank
    unfold listRank domRank
    rw [node, domTop_max]
    rcases offset_size offset with same | lt
    · rw [same, node, normTop_max] at rank
      omega
    · rw [node] at lt
      omega
  have sorted := below.list reqList ranks.1
  have dom := below.dom reqDom ranks.2
  rw [node] at offset sorted dom
  exact .lnorm_max _ _ _ _ _ _ _ _ offset sorted dom

/-- rule/order.rs `Rule::level_normal("arg")`. -/
theorem normArg_sound (s : Setting key params pvs heights traces events)
    (below : Below traces events bound) (h : Live params events normArg r) {u x : F}
    (message : normArg.message.map (total params r) = [u, x])
    (rank : argRank (Levels.read traces u) ≤ bound) :
    LArg (Levels.read traces u) (Levels.read traces x) := by
  have eqs : [cell r.cur 27, cell r.cur 41] = [u, x] := message
  simp only [List.cons.injEq, and_true] at eqs
  obtain ⟨rfl, rfl⟩ := eqs
  have shape : Shape (Levels.read traces) (cell r.cur 27) (cell r.cur 28) (cell r.cur 29)
      (cell r.cur 30) := h.shape s.batch s.levels (start := 27) (by decide)
  have tag : cell r.cur 28 = 3 := h.column (col := 28) (rhs := k 3) (by decide)
  have node := shape.max_of_tag tag
  have leaf : LFlat (Levels.read traces (cell r.cur 27)) (Levels.read traces (cell r.cur 34)) :=
    s.flats (h.request (bus := 141) (message := [c 27, c 34]) (by decide))
  have entry : LFlat (Levels.read traces (cell r.cur 20)) (Levels.read traces (cell r.cur 41)) :=
    s.flats (h.request (bus := 141) (message := [c 20, c 41]) (by decide))
  have req : ((142, [cell r.cur 34, cell r.cur 20]), (1 : F)) ∈ events :=
    h.request (bus := 142) (message := [c 34, c 20]) (by decide)
  rw [node] at leaf rank ⊢
  have small := flat_max_size leaf
  have top := normTop_le (Levels.read traces (cell r.cur 34))
  unfold argRank at rank
  have norm := below.norm req (by unfold normRank; omega)
  exact .lnorm_arg _ _ _ _ _ leaf norm entry

/-- rule/order.rs `Rule::level_list("one")`. -/
theorem listOne_sound (s : Setting key params pvs heights traces events)
    (below : Below traces events bound) (h : Live params events listOne r)
    {u off args out first maxoff : F}
    (message : listOne.message.map (total params r) = [u, off, args, out, first, maxoff])
    (rank : listRank (Levels.read traces u) ≤ bound) :
    LNList (Levels.read traces u) off.val (Arrays.readLevels traces args)
      (Levels.read traces out) (Levels.read traces first) maxoff.val := by
  have eqs : [cell r.cur 52, cell r.cur 33, cell r.cur 20, cell r.cur 45, cell r.cur 59,
      cell r.cur 36] = [u, off, args, out, first, maxoff] := message
  simp only [List.cons.injEq, and_true] at eqs
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := eqs
  have whole : Arrays.View .level traces (cell r.cur 20) (cell r.cur 21) (cell r.cur 22)
      (cell r.cur 23) (cell r.cur 24) := h.view s.batch s.arrays (start := 20) (by decide)
  have empty : Arrays.View .level traces (cell r.cur 39) (cell r.cur 40) (cell r.cur 41)
      (cell r.cur 42) (cell r.cur 43) := h.view s.batch s.arrays (start := 39) (by decide)
  have nilTag : cell r.cur 40 = 0 := h.poly (e := c 40) (by decide)
  have snocTag : cell r.cur 21 = 1 := h.column (col := 21) (rhs := k 1) (by decide)
  have prior : cell r.cur 22 = cell r.cur 39 := h.column (col := 22) (rhs := c 39) (by decide)
  have entry : cell r.cur 23 = cell r.cur 59 := h.column (col := 23) (rhs := c 59) (by decide)
  have listed : Arrays.readLevels traces (cell r.cur 20) =
      [Levels.read traces (cell r.cur 59)] := by
    rcases whole.cases with ⟨tag, _⟩ | ⟨_, _, eq⟩
    · rw [snocTag] at tag
      exact absurd tag (by decide)
    · rcases empty.cases with ⟨_, nil⟩ | ⟨tag, _⟩
      · rw [prior, nil, entry] at eq
        exact (congrArg (List.map (Levels.read traces)) eq).trans rfl
      · rw [nilTag] at tag
        exact absurd tag (by decide)
  have reqArg : ((143, [cell r.cur 52, cell r.cur 59]), (1 : F)) ∈ events :=
    h.request (bus := 143) (message := [c 52, c 59]) (by decide)
  unfold listRank at rank
  have arg := below.arg reqArg (by unfold argRank; omega)
  have offset : LOffset (Levels.read traces (cell r.cur 59)) (Levels.read traces (cell r.cur 26))
      (cell r.cur 36).val :=
    s.offsets (h.request (bus := 112) (message := [c 59, c 26, c 36]) (by decide))
  have shift : LOffset (Levels.read traces (cell r.cur 45)) (Levels.read traces (cell r.cur 26))
      (cell r.cur 33 + cell r.cur 36).val :=
    s.offsets (h.request (bus := 112) (message := [c 45, c 26, .add (c 33) (c 36)]) (by decide))
  have shiftBound : (cell r.cur 33).val < 2 ^ 28 := h.bound (col := 33) (by decide)
  have entryBound : (cell r.cur 36).val < 2 ^ 28 := h.bound (col := 36) (by decide)
  rw [val_add shiftBound entryBound, Nat.add_comm] at shift
  rw [listed]
  exact .lnlist_one _ _ _ _ _ _ arg offset shift

/-- rule/order.rs `Rule::level_list("snoc")`. The prefix list is a request at
the same level and a smaller array. -/
theorem listSnoc_sound (s : Setting key params pvs heights traces events)
    (below : Below traces events bound) (h : Live params events listSnoc r)
    {u off args out first maxoff : F}
    (message : listSnoc.message.map (total params r) = [u, off, args, out, first, maxoff])
    (rank : listRank (Levels.read traces u) ≤ bound)
    (tail : ∀ {u' off' args' out' first' maxoff' : F},
      ((144, [u', off', args', out', first', maxoff']), (1 : F)) ∈ events →
      listRank (Levels.read traces u') ≤ bound → args'.val < args.val →
      LNList (Levels.read traces u') off'.val (Arrays.readLevels traces args')
        (Levels.read traces out') (Levels.read traces first') maxoff'.val) :
    LNList (Levels.read traces u) off.val (Arrays.readLevels traces args)
      (Levels.read traces out) (Levels.read traces first) maxoff.val := by
  have eqs : [cell r.cur 75, cell r.cur 40, cell r.cur 20, cell r.cur 62, cell r.cur 82,
      cell r.cur 52] = [u, off, args, out, first, maxoff] := message
  simp only [List.cons.injEq, and_true] at eqs
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := eqs
  have active : cell r.cur 15 = 1 := h.active
  -- The array is the prefix array followed by the entry.
  have whole : Arrays.View .level traces (cell r.cur 20) (cell r.cur 21) (cell r.cur 22)
      (cell r.cur 23) (cell r.cur 24) := h.view s.batch s.arrays (start := 20) (by decide)
  have before : Arrays.View .level traces (cell r.cur 69) (cell r.cur 70) (cell r.cur 71)
      (cell r.cur 72) (cell r.cur 73) := h.view s.batch s.arrays (start := 69) (by decide)
  have beforeTag : cell r.cur 70 = 1 := h.column (col := 70) (rhs := k 1) (by decide)
  have snocTag : cell r.cur 21 = 1 := h.column (col := 21) (rhs := k 1) (by decide)
  have prior : cell r.cur 22 = cell r.cur 69 := h.column (col := 22) (rhs := c 69) (by decide)
  have entry : cell r.cur 23 = cell r.cur 82 := h.column (col := 23) (rhs := c 82) (by decide)
  obtain ⟨smaller, listed⟩ : (cell r.cur 69).val < (cell r.cur 20).val ∧
      Arrays.readLevels traces (cell r.cur 20) =
        Arrays.readLevels traces (cell r.cur 69) ++ [Levels.read traces (cell r.cur 82)] := by
    rcases whole.cases with ⟨tag, _⟩ | ⟨_, lt, eq⟩
    · rw [snocTag] at tag
      exact absurd tag (by decide)
    · rw [prior] at lt eq
      rw [entry] at eq
      exact ⟨lt, (congrArg (List.map (Levels.read traces)) eq).trans List.map_append⟩
  have nonempty : Arrays.readLevels traces (cell r.cur 69) ≠ [] := by
    rcases before.cases with ⟨tag, _⟩ | ⟨_, _, eq⟩
    · rw [beforeTag] at tag
      exact absurd tag (by decide)
    · intro none
      have image := (congrArg (List.map (Levels.read traces)) eq).symm.trans none
      exact absurd image (by simp)
  -- The premises of the rule.
  have base : Shape (Levels.read traces) (cell r.cur 26) (cell r.cur 27) (cell r.cur 28)
      (cell r.cur 29) := h.shape s.batch s.levels (start := 26) (by decide)
  have reqArg : ((143, [cell r.cur 75, cell r.cur 82]), (1 : F)) ∈ events :=
    h.request (bus := 143) (message := [c 75, c 82]) (by decide)
  have arg := below.arg reqArg (by unfold argRank; unfold listRank at rank; omega)
  have offset : LOffset (Levels.read traces (cell r.cur 82)) (Levels.read traces (cell r.cur 26))
      (cell r.cur 43).val :=
    s.offsets (h.request (bus := 112) (message := [c 82, c 26, c 43]) (by decide))
  have reqTail : ((144, [cell r.cur 75, cell r.cur 40, cell r.cur 69, cell r.cur 55,
      cell r.cur 96, cell r.cur 49]), (1 : F)) ∈ events :=
    h.request (bus := 144) (message := [c 75, c 40, c 69, c 55, c 96, c 49]) (by decide)
  have rest := tail reqTail rank smaller
  have prev : LOffset (Levels.read traces (cell r.cur 96)) (Levels.read traces (cell r.cur 33))
      (cell r.cur 46).val :=
    s.offsets (h.request (bus := 112) (message := [c 96, c 33, c 46]) (by decide))
  have ordered : LLt (Levels.read traces (cell r.cur 26)) (Levels.read traces (cell r.cur 33)) :=
    s.orders (h.request (bus := 140) (message := [c 26, c 33]) (by decide))
  have shift : LOffset (Levels.read traces (cell r.cur 89)) (Levels.read traces (cell r.cur 26))
      (cell r.cur 40 + cell r.cur 43).val :=
    s.offsets (h.request (bus := 112) (message := [c 89, c 26, .add (c 40) (c 43)]) (by decide))
  have combine : LMaxS (Levels.read traces (cell r.cur 89)) (Levels.read traces (cell r.cur 55))
      (Levels.read traces (cell r.cur 62)) :=
    s.maxes (h.request (bus := 113) (message := [c 89, c 55, c 62]) (by decide))
  have shiftBound : (cell r.cur 40).val < 2 ^ 28 := h.bound (col := 40) (by decide)
  have entryBound : (cell r.cur 43).val < 2 ^ 28 := h.bound (col := 43) (by decide)
  have tailBound : (cell r.cur 49).val < 2 ^ 28 := h.bound (col := 49) (by decide)
  rw [val_add shiftBound entryBound, Nat.add_comm] at shift
  -- The larger of the entry's offset and the prefix's largest offset.
  have bit := h.poly (e := .mul (c 103) (.add (k (-1)) (c 103))) (by decide)
  have delta := h.poly
    (e := .sub (.mul (c 103) (.add (c 43) (.mul (c 49) (k (-1))))) (c 104)) (by decide)
  have sum : cell r.cur 52 = cell r.cur 49 + cell r.cur 104 :=
    h.column (col := 52) (rhs := .add (c 49) (c 104)) (by decide)
  have gap : (total params r
      (.add (.add (.mul (c 43) (k (-1))) (c 49)) (.mul (c 104) (k 2)))).val < 2 ^ 28 :=
    h.range ⟨c 15, .add (.add (.mul (c 43) (k (-1))) (c 49)) (.mul (c 104) (k 2)), 105, 106⟩
      (by decide) active
  simp only [total] at bit delta gap
  have largest : max (cell r.cur 43).val (cell r.cur 49).val = (cell r.cur 52).val := by
    rcases (babyBear_mul_eq_zero _ _).mp bit with z | o
    · rw [z] at delta
      have none : cell r.cur 104 = 0 := by grind
      have le := le28 (left := cell r.cur 43) (right := cell r.cur 49) entryBound gap
        (by rw [none]; grind)
      have top : cell r.cur 52 = cell r.cur 49 := by rw [sum, none]; grind
      rw [top]
      exact Nat.max_eq_right le
    · have one : cell r.cur 103 = 1 := by grind
      rw [one] at delta
      have all : cell r.cur 104 = cell r.cur 43 - cell r.cur 49 := by grind
      have le := le28 (left := cell r.cur 49) (right := cell r.cur 43) tailBound gap
        (by rw [all]; grind)
      have top : cell r.cur 52 = cell r.cur 43 := by rw [sum, all]; grind
      rw [top]
      exact Nat.max_eq_left le
  -- A numeral entry has a larger offset than every entry of the prefix.
  have numeral : Levels.read traces (cell r.cur 26) = .zero →
      (cell r.cur 49).val < (cell r.cur 43).val := by
    intro isZero
    have kind := base.tag_of_zero isZero
    have inverse := h.poly
      (e := .sub (.mul (c 27) (c 108)) (.add (k 1) (.mul (c 107) (k (-1))))) (by decide)
    have same : cell r.cur 107 = cell r.cur 109 := h.column (col := 107) (rhs := c 109) (by decide)
    simp only [total] at inverse
    rw [kind] at inverse
    have gate : cell r.cur 109 = 1 := by grind
    have selected : total params r (.mul (c 15) (c 109)) = 1 := by
      show cell r.cur 15 * cell r.cur 109 = 1
      rw [active, gate, Fin.one_mul]
    have diff : (total params r
        (.add (.add (k (-1)) (c 43)) (.mul (c 49) (k (-1))))).val < 2 ^ 28 :=
      h.range ⟨.mul (c 15) (c 109), .add (.add (k (-1)) (c 43)) (.mul (c 49) (k (-1))), 110, 111⟩
        (by decide) selected
    simp only [total] at diff
    exact (Range.lt28 tailBound entryBound diff (by grind)).1
  rw [listed]
  exact .lnlist_snoc _ _ _ _ _ _ _ _ _ _ _ _ _ _ arg offset nonempty rest prev ordered shift
    combine largest numeral

/-- rule/order.rs `Rule::level_domination(false, "max")`. -/
theorem domMax_sound (s : Setting key params pvs heights traces events)
    (below : Below traces events bound) (h : Live params events domMax r) {u args : F}
    (message : domMax.message.map (total params r) = [u, args])
    (rank : domRank (Levels.read traces u) ≤ bound) :
    LDom (Levels.read traces u) (Arrays.readLevels traces args) := by
  have eqs : [cell r.cur 40, cell r.cur 27] = [u, args] := message
  simp only [List.cons.injEq, and_true] at eqs
  obtain ⟨rfl, rfl⟩ := eqs
  have shape : Shape (Levels.read traces) (cell r.cur 40) (cell r.cur 41) (cell r.cur 42)
      (cell r.cur 43) := h.shape s.batch s.levels (start := 40) (by decide)
  have tag : cell r.cur 41 = 3 := h.column (col := 41) (rhs := k 3) (by decide)
  have left : cell r.cur 42 = cell r.cur 20 := h.column (col := 42) (rhs := c 20) (by decide)
  have right : cell r.cur 43 = cell r.cur 33 := h.column (col := 43) (rhs := c 33) (by decide)
  have node := shape.max_of_tag tag
  rw [left, right] at node
  have reqL : ((145, [cell r.cur 20, cell r.cur 27]), (1 : F)) ∈ events :=
    h.request (bus := 145) (message := [c 20, c 27]) (by decide)
  have reqR : ((145, [cell r.cur 33, cell r.cur 27]), (1 : F)) ∈ events :=
    h.request (bus := 145) (message := [c 33, c 27]) (by decide)
  rw [node] at rank ⊢
  unfold domRank at rank
  rw [domTop_max, size_max] at rank
  have topL := domTop_le (Levels.read traces (cell r.cur 20))
  have topR := domTop_le (Levels.read traces (cell r.cur 33))
  exact .ldom_max _ _ _ (below.dom reqL (by unfold domRank; omega))
    (below.dom reqR (by unfold domRank; omega))

/-- rule/order.rs `Rule::level_domination(false, "leaf")`. -/
theorem domLeaf_sound (s : Setting key params pvs heights traces events)
    (below : Below traces events bound) (h : Live params events domLeaf r) {u args : F}
    (message : domLeaf.message.map (total params r) = [u, args])
    (rank : domRank (Levels.read traces u) ≤ bound) :
    LDom (Levels.read traces u) (Arrays.readLevels traces args) := by
  have eqs : [cell r.cur 33, cell r.cur 20] = [u, args] := message
  simp only [List.cons.injEq, and_true] at eqs
  obtain ⟨rfl, rfl⟩ := eqs
  have shape : Shape (Levels.read traces) (cell r.cur 33) (cell r.cur 34) (cell r.cur 35)
      (cell r.cur 36) := h.shape s.batch s.levels (start := 33) (by decide)
  have kind : cell r.cur 34 ≠ 3 := h.kind_ne (kind := 34) (tag := 3) (ind := 40) (fun _ mem => mem)
  have leaf : nonMax (Levels.read traces (cell r.cur 33)) := shape.not_max kind
  have req : ((142, [cell r.cur 33, cell r.cur 26]), (1 : F)) ∈ events :=
    h.request (bus := 142) (message := [c 33, c 26]) (by decide)
  have dom : LDomN (Levels.read traces (cell r.cur 26)) (Arrays.readLevels traces (cell r.cur 20)) :=
    s.dominations (h.request (bus := 146) (message := [c 26, c 20]) (by decide))
  unfold domRank at rank
  rw [domTop_leaf leaf] at rank
  exact .ldom_leaf _ _ _ leaf
    (below.norm req (by unfold normRank; rw [normTop_leaf leaf]; omega)) dom

end Members

end VLean.K.LevelNorm
