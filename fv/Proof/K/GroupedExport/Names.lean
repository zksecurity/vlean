import Proof.K.GroupedExport.Chain

/-! The names of the members of a block. AIR 206 lists the published
members of every block with their Slot index and their name. Its live
rows are strictly ordered by block and then by name, so a block has one
Slot index for each name. -/

set_option autoImplicit false
namespace VLean.K.GroupedExport.Names
open Swirl J0 Expressions

local notation "c" => Swirl.Expr.cur
local notation "n" => Swirl.Expr.next
local notation "k" => Swirl.Expr.lit

/-- A row provides its block, a Slot index and a name of eight limbs. -/
def provider : Interaction := ⟨75, (List.range' 1 10).map c, .neg (c 147), 0⟩

def minus (e : Swirl.Expr) : Swirl.Expr := .mul e (k (-1))

/-- Under the gate, the flag column is one when `d` is zero and zero
otherwise. -/
def isZero (gate d : Swirl.Expr) (flag inv : Nat) : List Swirl.Expr :=
  [.mul gate (.mul d (c flag)),
   .mul gate (.sub (.mul d (c inv)) (.add (k 1) (minus (c flag))))]

/-- The first of the sixteen columns that compare one name limb. -/
def base (i : Nat) : Nat := 19 + 16 * i

/-- The selector that is one while the block and all name limbs before
limb `i` agree with the next row. -/
def rem : Nat → Swirl.Expr
  | 0 => c 16
  | i + 1 => .add (rem i) (minus (c (base i + 2)))

/-- The canonical split of a field element into a low limb of sixteen
bits and a high limb. The high limb is at most 30720, and the low limb
is zero when the high limb is 30720. -/
def canonical (sel value : Swirl.Expr) (lo hi flag inv prod : Nat) : List Swirl.Expr :=
  [.mul sel (.sub value (.add (c lo) (.mul (c hi) (k 65536))))] ++
    isZero sel (.add (k (-30720)) (c hi)) flag inv ++
    [.sub (.mul sel (c flag)) (c prod), .mul (c prod) (c lo)]

def canonicalLookups (sel : Swirl.Expr) (lo hi : Nat) : List Interaction :=
  [⟨0, [c lo], sel, 1⟩, ⟨0, [c hi], sel, 1⟩, ⟨0, [.add (k 30720) (minus (c hi))], sel, 1⟩]

/-- The comparison of name limb `i` with the next row. Its selector is
one when this is the first limb that differs. Both limbs are split, and
the next row's limb is larger in the high limbs, or equal there and
larger in the low limbs. -/
def stageZeros (i : Nat) : List Swirl.Expr :=
  let b := base i
  let sel := c (b + 2)
  isZero (rem i) (.add (c (3 + i)) (minus (n (3 + i)))) b (b + 1) ++
    [.sub (.mul (rem i) (.add (k 1) (minus (c b)))) sel] ++
    canonical sel (c (3 + i)) (b + 3) (b + 4) (b + 5) (b + 6) (b + 7) ++
    canonical sel (n (3 + i)) (b + 8) (b + 9) (b + 10) (b + 11) (b + 12) ++
    isZero sel (.add (c (b + 4)) (minus (c (b + 9)))) (b + 13) (b + 14) ++
    [.sub (.mul sel (c (b + 13))) (c (b + 15))]

def stageLookups (i : Nat) : List Interaction :=
  let b := base i
  let sel := c (b + 2)
  canonicalLookups sel (b + 3) (b + 4) ++ canonicalLookups sel (b + 8) (b + 9) ++
    [⟨0, [.add (.add (k (-1)) (c (b + 9))) (minus (c (b + 4)))],
        .add sel (minus (c (b + 15))), 1⟩,
     ⟨0, [.add (.add (k (-1)) (c (b + 8))) (minus (c (b + 3)))], c (b + 15), 1⟩]

/-- The next row has another block. -/
def otherBlock : Swirl.Expr := .add (c 11) (minus (c 16))

def blockDiff : Swirl.Expr := .add (.add (k (-1)) (n 1)) (minus (c 1))

/-- Column 11 says that the next row is live, and needs a live row.
Column 14 says that the next row has the same block. Some name limb
differs when it has. The multiplicity needs a live row. -/
def tableZeros : List Swirl.Expr :=
  [.mul .transition (.sub (c 11) (n 0)),
   .mul (.add (k 1) (minus (c 0))) (c 11),
   .mul (.add (k 1) (minus (c 0))) (c 147),
   .sub (.mul (c 11) (c 14)) (c 16),
   rem 8] ++ isZero (c 11) (.add (c 1) (minus (n 1))) 14 15

def tableShape (a : Air) : Bool :=
  tableZeros.all a.zeros.contains &&
  Range.splitMatches a (c 0) (c 1) (c 12) (c 13) &&
  Range.splitMatches a otherBlock blockDiff (c 17) (c 18) &&
  (List.range 8).all fun i =>
    (stageZeros i).all a.zeros.contains && (stageLookups i).all a.interactions.contains

/-- Every interaction on bus 75 is a request with a bit count, or the
provider of the table. The table has the ordering registers. -/
def checkInventory (key : OracleCircuit) : Bool :=
  (key.circuit.airs.all fun a => a.interactions.all fun it => it.bus != 75 ||
    Range.requestCountBit a.zeros it.count || (a.id == 206 && it == provider)) &&
  (key.circuit.airs[206]?).any tableShape

/- Executable check against the decoded production fixture. -/
#guard Generated.candidateCircuit.any checkInventory

/-- Strict lexicographic order on keys of the same length. -/
def Before : List Nat → List Nat → Prop
  | x :: xs, y :: ys => x < y ∨ (x = y ∧ Before xs ys)
  | _, _ => False

theorem Before.irrefl : ∀ xs : List Nat, ¬Before xs xs
  | [] => by simp [Before]
  | x :: xs => by
    simp only [Before, Nat.lt_irrefl, true_and, false_or]
    exact Before.irrefl xs

theorem Before.trans : ∀ {xs ys zs : List Nat}, Before xs ys → Before ys zs → Before xs zs
  | x :: xs, y :: ys, z :: zs, h, g => by
    simp only [Before] at h g ⊢
    rcases h with lt | ⟨rfl, h⟩
    · rcases g with lt' | ⟨rfl, _⟩
      · exact .inl (Nat.lt_trans lt lt')
      · exact .inl lt
    · rcases g with lt' | ⟨rfl, g⟩
      · exact .inl lt'
      · exact .inr ⟨rfl, Before.trans h g⟩
  | [], _, _, h, _ => by simp [Before] at h
  | _ :: _, [], _, h, _ => by simp [Before] at h
  | _ :: _, _ :: _, [], _, g => by simp [Before] at g

/-- The message of a row. -/
def message (row : Array F) : List F := (List.range' 1 10).map (cell row)

/-- The key of a message: the block and the eight name limbs. -/
def keyOf (m : List F) : List Nat := (m.take 1 ++ m.drop 2).map Fin.val

/-- The values of `m` name limbs of a row from limb `i` on. -/
def limbs (row : Array F) (i m : Nat) : List Nat :=
  (List.range' (3 + i) m).map fun j => (cell row j).val

private theorem key_eq (row : Array F) :
    keyOf (message row) = (cell row 1).val :: limbs row 0 8 := rfl

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {a : Air} {r : Frame} {out : List Event}

private theorem isZero_sound {gate d : Swirl.Expr} {flag inv : Nat}
    (zeros : ∀ z ∈ isZero gate d flag inv, total params r z = 0)
    (on : total params r gate = 1) :
    (total params r d = 0 ∧ cell r.cur flag = 1) ∨
      (total params r d ≠ 0 ∧ cell r.cur flag = 0) := by
  have first := zeros _ (List.mem_cons_self ..)
  have second := zeros _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  simp only [total, minus, on] at first second
  by_cases zero : total params r d = 0
  · left
    rw [zero] at second
    exact ⟨zero, by grind⟩
  · right
    have prod : total params r d * cell r.cur flag = 0 := by grind
    exact ⟨zero, ((babyBear_mul_eq_zero _ _).mp prod).resolve_left zero⟩

private theorem lookup16 {msg count : Swirl.Expr}
    (mem : (⟨0, [msg], count, 1⟩ : Interaction) ∈ a.interactions)
    (accepted : row a params r = some out) (included : ∀ e ∈ out, e ∈ events)
    (bounds : Range.LookupBounds events) (on : total params r count = 1) :
    (total params r msg).val < 2 ^ 16 := by
  have sent := included _ (L.row_emit accepted mem)
  simp only [emit, List.map_cons, List.map_nil, on] at sent
  exact bounds.1 _ sent

private theorem recombine {x lo hi : F} (split : x = lo + hi * 65536) (low : lo.val < 2 ^ 16)
    (high : hi.val < 2 ^ 16) (cap : ((30720 : F) + hi * -1).val < 2 ^ 16)
    (edge : hi = 30720 → lo = 0) :
    x.val = lo.val + 65536 * hi.val ∧ hi.val ≤ 30720 := by
  have sum : (30720 : F) + hi * -1 + hi = 30720 := by grind
  have vals := congrArg Fin.val sum
  rw [Fin.val_add] at vals
  change (((30720 : F) + hi * -1).val + hi.val) % 2013265921 = 30720 at vals
  rw [Nat.mod_eq_of_lt (by omega)] at vals
  have le : hi.val ≤ 30720 := by omega
  have hmul : (hi * (65536 : F)).val = 65536 * hi.val := by
    rw [Fin.val_mul]
    change hi.val * 65536 % 2013265921 = 65536 * hi.val
    rw [Nat.mul_comm hi.val, Nat.mod_eq_of_lt (by omega)]
  refine ⟨?_, le⟩
  rw [split, Fin.val_add, hmul]
  by_cases top : hi.val = 30720
  · have none : lo = 0 := edge (Fin.ext top)
    subst none
    change (0 + 65536 * hi.val) % 2013265921 = 0 + 65536 * hi.val
    rw [Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.mod_eq_of_lt (by omega)]

private theorem lt16 {x y : F} (hx : x.val < 2 ^ 16) (hy : y.val < 2 ^ 16)
    (diff : ((-1 : F) + y + x * -1).val < 2 ^ 16) : x.val < y.val :=
  (Range.lt28 (by omega) (by omega) (by omega)
    (by grind : (-1 : F) + y + x * -1 = y - x - 1)).1

private theorem canonical_sound {sel value : Swirl.Expr} {lo hi flag inv prod : Nat}
    (zeros : ∀ z ∈ canonical sel value lo hi flag inv prod, total params r z = 0)
    (looks : ∀ l ∈ canonicalLookups sel lo hi, l ∈ a.interactions)
    (accepted : row a params r = some out) (included : ∀ e ∈ out, e ∈ events)
    (bounds : Range.LookupBounds events) (on : total params r sel = 1) :
    (total params r value).val = (cell r.cur lo).val + 65536 * (cell r.cur hi).val ∧
      (cell r.cur lo).val < 2 ^ 16 ∧ (cell r.cur hi).val ≤ 30720 := by
  have low := lookup16 (msg := c lo) (looks _ (by simp [canonicalLookups])) accepted included
    bounds on
  have high := lookup16 (msg := c hi) (looks _ (by simp [canonicalLookups])) accepted included
    bounds on
  have cap := lookup16 (msg := .add (k 30720) (minus (c hi)))
    (looks _ (by simp [canonicalLookups])) accepted included bounds on
  have split := zeros (.mul sel (.sub value (.add (c lo) (.mul (c hi) (k 65536)))))
    (by simp [canonical])
  have top := isZero_sound (gate := sel) (d := .add (k (-30720)) (c hi)) (flag := flag)
    (inv := inv) (fun z h => zeros z (by simp [canonical, h])) on
  have both := zeros (.sub (.mul sel (c flag)) (c prod)) (by simp [canonical])
  have edge := zeros (.mul (c prod) (c lo)) (by simp [canonical])
  simp only [total, minus, on] at low high cap split top both edge
  have none : cell r.cur hi = 30720 → cell r.cur lo = 0 := by
    intro full
    rcases top with ⟨_, set⟩ | ⟨other, _⟩
    · have one : cell r.cur prod = 1 := by grind
      rw [one] at edge
      grind
    · exact (other (by grind)).elim
  obtain ⟨eq, le⟩ := recombine (x := total params r value) (by grind) low high cap none
  exact ⟨eq, low, le⟩

private theorem stage {i : Nat} (zs : ∀ z ∈ stageZeros i, z ∈ a.zeros)
    (ls : ∀ l ∈ stageLookups i, l ∈ a.interactions)
    (accepted : row a params r = some out) (included : ∀ e ∈ out, e ∈ events)
    (bounds : Range.LookupBounds events) (on : total params r (rem i) = 1) :
    (cell r.cur (3 + i) = cell r.next (3 + i) ∧ total params r (rem (i + 1)) = 1) ∨
      (cell r.cur (3 + i)).val < (cell r.next (3 + i)).val := by
  have zero : ∀ z ∈ stageZeros i, total params r z = 0 :=
    fun z h => (row_total accepted).1 z (zs z h)
  have equal := isZero_sound (gate := rem i) (d := .add (c (3 + i)) (minus (n (3 + i))))
    (flag := base i) (inv := base i + 1) (fun z h => zero z (by simp [stageZeros, h])) on
  have selEq : cell r.cur (base i + 2) = 1 - cell r.cur (base i) := by
    have z := zero (.sub (.mul (rem i) (.add (k 1) (minus (c (base i))))) (c (base i + 2)))
      (by simp [stageZeros])
    simp only [total, minus, on] at z
    grind
  rcases equal with ⟨same, flag⟩ | ⟨_, flag⟩
  · left
    simp only [total, minus] at same
    refine ⟨by grind, ?_⟩
    simp only [rem, total, minus, on, selEq, flag]
    grind
  · right
    have sel : total params r (c (base i + 2)) = 1 := by
      simp only [total]
      rw [selEq, flag]
      grind
    obtain ⟨curVal, curLo, curHi⟩ := canonical_sound (sel := c (base i + 2))
      (value := c (3 + i)) (lo := base i + 3) (hi := base i + 4) (flag := base i + 5)
      (inv := base i + 6) (prod := base i + 7) (fun z h => zero z (by simp [stageZeros, h]))
      (fun l h => ls l (by simp [stageLookups, h])) accepted included bounds sel
    obtain ⟨nextVal, nextLo, nextHi⟩ := canonical_sound (sel := c (base i + 2))
      (value := n (3 + i)) (lo := base i + 8) (hi := base i + 9) (flag := base i + 10)
      (inv := base i + 11) (prod := base i + 12) (fun z h => zero z (by simp [stageZeros, h]))
      (fun l h => ls l (by simp [stageLookups, h])) accepted included bounds sel
    have high := isZero_sound (gate := c (base i + 2))
      (d := .add (c (base i + 4)) (minus (c (base i + 9)))) (flag := base i + 13)
      (inv := base i + 14) (fun z h => zero z (by simp [stageZeros, h])) sel
    have both : cell r.cur (base i + 15) = cell r.cur (base i + 13) := by
      have z := zero (.sub (.mul (c (base i + 2)) (c (base i + 13))) (c (base i + 15)))
        (by simp [stageZeros])
      simp only [total] at z sel
      rw [sel] at z
      grind
    simp only [total] at curVal nextVal sel
    rw [curVal, nextVal]
    rcases high with ⟨sameHi, flagHi⟩ | ⟨_, flagHi⟩
    · have look := lookup16 (msg := .add (.add (k (-1)) (c (base i + 8))) (minus (c (base i + 3))))
        (count := c (base i + 15)) (ls _ (by simp [stageLookups])) accepted included bounds
        (by simp only [total]; rw [both, flagHi])
      simp only [total, minus] at look sameHi
      have hiVal : (cell r.cur (base i + 4)).val = (cell r.cur (base i + 9)).val :=
        congrArg Fin.val (by grind)
      have less := lt16 curLo nextLo look
      omega
    · have look := lookup16 (msg := .add (.add (k (-1)) (c (base i + 9))) (minus (c (base i + 4))))
        (count := .add (c (base i + 2)) (minus (c (base i + 15))))
        (ls _ (by simp [stageLookups])) accepted included bounds
        (by simp only [total, minus]; rw [sel, both, flagHi]; grind)
      simp only [total, minus] at look
      have less := lt16 (by omega) (by omega) look
      omega

private theorem names_before
    (stages : ∀ i < 8, (∀ z ∈ stageZeros i, z ∈ a.zeros) ∧
      ∀ l ∈ stageLookups i, l ∈ a.interactions)
    (closed : rem 8 ∈ a.zeros)
    (accepted : row a params r = some out) (included : ∀ e ∈ out, e ∈ events)
    (bounds : Range.LookupBounds events) :
    ∀ m i, i + m = 8 → total params r (rem i) = 1 →
      Before (limbs r.cur i m) (limbs r.next i m) := by
  intro m
  induction m with
  | zero =>
    intro i size on
    have last : i = 8 := by omega
    subst last
    have z := (row_total accepted).1 _ closed
    rw [on] at z
    exact absurd z (by decide)
  | succ m ih =>
    intro i size on
    obtain ⟨zs, ls⟩ := stages i (by omega)
    have unfold (row : Array F) :
        limbs row i (m + 1) = (cell row (3 + i)).val :: limbs row (i + 1) m := by
      simp only [limbs, List.range'_succ, List.map_cons]
      rfl
    rw [unfold, unfold]
    rcases stage zs ls accepted included bounds on with ⟨same, next⟩ | less
    · exact .inr ⟨congrArg Fin.val same, ih (i + 1) (by omega) next⟩
    · exact .inl less

/-- A live row follows a live row with a smaller key. -/
private theorem step (shape : tableShape a = true) (bounds : Range.LookupBounds events)
    (accepted : row a params r = some out) (included : ∀ e ∈ out, e ∈ events)
    (notLast : r.last = false) (nextLive : cell r.next 0 = 1)
    (nextBound : (cell r.next 1).val < 2 ^ 28) :
    cell r.cur 0 = 1 ∧ Before (keyOf (message r.cur)) (keyOf (message r.next)) := by
  simp only [tableShape, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem,
    List.mem_range] at shape
  obtain ⟨⟨⟨fixed, blockSplit⟩, diffSplit⟩, stages⟩ := shape
  have zero : ∀ z ∈ tableZeros, total params r z = 0 :=
    fun z h => (row_total accepted).1 z (fixed z h)
  have hasNext : cell r.cur 11 = 1 := by
    have z := zero (.mul .transition (.sub (c 11) (n 0))) (by simp [tableZeros])
    simp only [total, notLast, nextLive] at z
    grind
  have live : cell r.cur 0 = 1 := by
    have z := zero (.mul (.add (k 1) (minus (c 0))) (c 11)) (by simp [tableZeros])
    simp only [total, minus, hasNext] at z
    grind
  refine ⟨live, ?_⟩
  have bound := (Range.split_of_row bounds accepted included blockSplit live).2
  have sameBlock := isZero_sound (gate := c 11) (d := .add (c 1) (minus (n 1))) (flag := 14)
    (inv := 15) (fun z h => zero z (by simp [tableZeros, h])) hasNext
  have opened : cell r.cur 16 = cell r.cur 14 := by
    have z := zero (.sub (.mul (c 11) (c 14)) (c 16)) (by simp [tableZeros])
    simp only [total, hasNext] at z
    grind
  rw [key_eq, key_eq]
  rcases sameBlock with ⟨same, flag⟩ | ⟨_, flag⟩
  · simp only [total, minus] at same
    have eq : cell r.cur 1 = cell r.next 1 := by grind
    exact .inr ⟨congrArg Fin.val eq, names_before stages (fixed _ (by simp [tableZeros]))
      accepted included bounds 8 0 rfl (by simp only [rem, total]; rw [opened, flag])⟩
  · left
    have gate : total params r otherBlock = 1 := by
      simp only [otherBlock, total, minus]
      rw [hasNext, opened, flag]
      grind
    have diff := (Range.split_of_row bounds accepted included diffSplit gate).2
    exact (Range.lt28 bound nextBound diff (by simp only [blockDiff, total, minus]; grind)).1

/-- The keys of the live rows increase along the trace. -/
private theorem sorted {trace : Trace} {pv : Array F} (shape : tableShape a = true)
    (bounds : Range.LookupBounds events)
    (rows : ∀ j, j < trace.size → ∃ out, row a params (frameAt trace pv j) = some out ∧
      ∀ e ∈ out, e ∈ events) :
    ∀ i j, i < j → j < trace.size → cell (frameAt trace pv j).cur 0 = 1 →
      Before (keyOf (message (frameAt trace pv i).cur))
        (keyOf (message (frameAt trace pv j).cur)) := by
  have split : Range.splitMatches a (c 0) (c 1) (c 12) (c 13) = true := by
    simp only [tableShape, Bool.and_eq_true] at shape
    exact shape.1.1.2
  have bounded (j : Nat) (hj : j < trace.size) (live : cell (frameAt trace pv j).cur 0 = 1) :
      (cell (frameAt trace pv j).cur 1).val < 2 ^ 28 := by
    obtain ⟨out, accepted, included⟩ := rows j hj
    exact (Range.split_of_row bounds accepted included split live).2
  have next (j : Nat) (hj : j + 1 < trace.size)
      (live : cell (frameAt trace pv (j + 1)).cur 0 = 1) :
      cell (frameAt trace pv j).cur 0 = 1 ∧
        Before (keyOf (message (frameAt trace pv j).cur))
          (keyOf (message (frameAt trace pv (j + 1)).cur)) := by
    obtain ⟨out, accepted, included⟩ := rows j (by omega)
    have nextCur : (frameAt trace pv j).next = (frameAt trace pv (j + 1)).cur := by
      simp [frameAt, Nat.mod_eq_of_lt hj]
    have notLast : (frameAt trace pv j).last = false := by
      simp [frameAt, show j + 1 ≠ trace.size by omega]
    have moved := step shape bounds accepted included notLast (nextCur ▸ live)
      (nextCur ▸ bounded (j + 1) hj live)
    rwa [nextCur] at moved
  intro i j
  induction j with
  | zero => omega
  | succ j ih =>
    intro lt hj live
    obtain ⟨prior, strict⟩ := next j hj live
    by_cases same : i = j
    · simpa only [same] using strict
    · exact (ih (by omega) (by omega) prior).trans strict

/-- A unit request on bus 75 is the message of a live row of the table. -/
theorem row_of_request (batch : Batch key params pvs heights traces events)
    (inv : checkInventory key = true) {sent : List F}
    (request : ((75, sent), (1 : F)) ∈ events) :
    ∃ (a : Air) (trace : Trace) (pv : Array F) (j : Nat),
      key.circuit.airs[206]? = some a ∧ traces[206]? = some (some trace) ∧
      pvs[a.id]? = some pv ∧ j < trace.size ∧ cell (frameAt trace pv j).cur 0 = 1 ∧
      sent = message (frameAt trace pv j).cur := by
  obtain ⟨_, balanced, boundaryBus⟩ := batch.balance
  have layout := (Generated.decodeCheckedKernel_iff.mp batch.decoded).1
  have cover := (Generated.decodeCircuitChecked_iff.mp layout).2
  obtain ⟨m, hm, nz, no⟩ := Stores.match_local balanced
    (Generated.event_bound layout batch.evaluation) boundaryBus (by decide) request
  obtain ⟨index, a, trace, pv, j, out, it, airAt, traceAt, pvAt, hj, accepted, reg, eq⟩ :=
    Stores.event_origin batch.evaluation hm
  simp only [checkInventory, Bool.and_eq_true] at inv
  have site := List.all_eq_true.mp (List.all_eq_true.mp inv.1 _ (List.mem_of_getElem? airAt))
    it reg
  have busEq : it.bus = 75 := congrArg (fun e : Event => e.1.1) eq
  have mass : total params (frameAt trace pv j) it.count = m := congrArg Prod.snd eq
  simp only [busEq, bne_self_eq_false, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true,
    beq_iff_eq] at site
  rcases site with bit | ⟨table, rfl⟩
  · have active := Range.requestCountBit_sound bit (row_total accepted).1
    rw [mass] at active
    exact (active.elim nz no).elim
  have at206 : index = 206 := (HeightLimit.covers_at cover airAt).1.symm.trans table
  subst at206
  have shape : tableShape a = true := by simpa [airAt] using inv.2
  have live : cell (frameAt trace pv j).cur 0 = 1 := by
    simp only [tableShape, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at shape
    have z := (row_total accepted).1 _
      (shape.1.1.1 (.mul (.add (k 1) (minus (c 0))) (c 147)) (by simp [tableZeros]))
    simp only [total, minus] at z
    have used : cell (frameAt trace pv j).cur 147 ≠ 0 := by
      intro none
      apply nz
      rw [← mass]
      change -cell (frameAt trace pv j).cur 147 = 0
      rw [none]
      rfl
    have off := ((babyBear_mul_eq_zero _ _).mp z).resolve_right used
    grind
  refine ⟨a, trace, pv, j, airAt, traceAt, pvAt, hj, live, ?_⟩
  have msg := congrArg (fun e : Event => e.1.2) eq
  simp only [emit, provider, List.map_map] at msg
  rw [← msg]
  rfl

/-- A block has one Slot index for each member name. -/
theorem unique (batch : Batch key params pvs heights traces events)
    (inv : checkInventory key = true) {block slot slot' : F} {name : List F}
    (left : ((75, block :: slot :: name), (1 : F)) ∈ events)
    (right : ((75, block :: slot' :: name), (1 : F)) ∈ events) : slot = slot' := by
  obtain ⟨a, trace, pv, i, airAt, traceAt, pvAt, hi, liveI, msgI⟩ :=
    row_of_request batch inv left
  obtain ⟨a', trace', pv', j, airAt', traceAt', pvAt', hj, liveJ, msgJ⟩ :=
    row_of_request batch inv right
  cases Option.some.inj (airAt.symm.trans airAt')
  cases Option.some.inj (Option.some.inj (traceAt.symm.trans traceAt'))
  cases Option.some.inj (pvAt.symm.trans pvAt')
  have shape : tableShape a = true := by
    simp only [checkInventory, Bool.and_eq_true] at inv
    simpa [airAt] using inv.2
  have order := sorted shape batch.bounds
    (fun j hj => Range.evaluated_row batch.evaluation airAt traceAt pvAt hj)
  have sameKey : keyOf (message (frameAt trace pv i).cur) =
      keyOf (message (frameAt trace pv j).cur) := by
    rw [← msgI, ← msgJ]
    rfl
  rcases Nat.lt_trichotomy i j with lt | same | gt
  · exact (Before.irrefl _ (sameKey ▸ order i j lt hj liveJ)).elim
  · subst same
    have eq := msgI.trans msgJ.symm
    simp only [List.cons.injEq, true_and] at eq
    exact eq.1
  · exact (Before.irrefl _ (sameKey ▸ order j i gt hi liveI)).elim

end VLean.K.GroupedExport.Names
