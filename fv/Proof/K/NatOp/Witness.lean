import Proof.K.NatOp
import Spec.TermAdmission.PointDeclarations

/-! Rows and parameters on which the hypotheses of the NatOp
interpretation hold.

`slotCells` computes a row of the slot store from an index, a kind and an
address, as the circuit determines its class and flag columns. The guards
evaluate AIR 11 of the production fixture with the production setup
parameters: it accepts these rows with all of its polynomials, each row
provides the expected NatOp record, and a row with another class or flag
is rejected. The production parameters satisfy `Pins`, with a proof that
reads the fifteen pinned digests.

The theorems then use a small parameter array and three rows that
`slotCells` computes for it. The parameters satisfy `Pins` and the rows
are `Valid`, and the class column of a row is not zero. The slot store of
a trace that holds such a row reads it at its index, and environments
with a primitive and with an eliminator satisfy `Agrees` and
`AddressAgrees` on that trace.

The rows are single rows. No evaluation of the whole circuit is built
here, so this is not a `Batch`. -/

set_option autoImplicit false
namespace VLean.K.NatOp.Witness

open Swirl Core
open Stores (Store ReadAt)
open Expressions (Decoders)

/-- `x ^ n` by repeated squaring, with at most `fuel` squarings. -/
def power (fuel : Nat) (x : F) (n : Nat) : F :=
  match fuel with
  | 0 => 1
  | fuel + 1 =>
    if n = 0 then 1
    else if n % 2 = 1 then x * power fuel (x * x) (n / 2)
    else power fuel (x * x) (n / 2)

/-- The inverse of a nonzero field element, as its power `p - 2`. -/
def inverse (x : F) : F := power 31 x 2013265919

/-- The two columns of a zero test: the indicator is 1 on zero, and the
next column holds the inverse of a nonzero value. -/
def test (value : F) (bit : Nat) : List (Nat × F) :=
  if value = 0 then [(bit, 1)] else [(bit + 1, inverse value)]

/-- A row of `width` columns that holds the listed cells and zero
elsewhere. The first cell of a column counts. -/
def sparse (width : Nat) (cells : List (Nat × F)) : Array F :=
  ⟨(List.range width).map fun i => (cells.lookup i).getD 0⟩

/-- An interior frame of AIR 11 over the row. Its next row is zero. -/
def frame (cells : List (Nat × F)) : Frame :=
  ⟨sparse 258 cells, sparse 258 [], #[], false, false⟩

/-- The columns of the class of an address: the fifteen first-limb tests,
the number of selected pins, the comparison of the eight limbs and the
class. The parameters are read at the negated slots, as the polynomials
of the circuit read them. -/
def classCells (params : Array F) (address : List F) : List (Nat × F) :=
  let limb (l : Nat) : F := address.getD l 0
  let picked (i : Nat) : F := if cell params (pin i + 1) + limb 0 = 0 then 1 else 0
  let found : F := ((List.range 15).map picked).sum
  let difference (l : Nat) : F :=
    limb l + ((List.range 15).map fun i => picked i * cell params (pin i + 1 + 2 * l)).sum
  let compared := (List.range 8).foldl (fun (state : F × List (Nat × F)) l =>
    let equal : F := if difference l = 0 then state.1 else 0
    (equal, state.2 ++ (if state.1 = 0 then [] else test (difference l) (gate l + 1)) ++
      [(gate (l + 1), equal)])) (found, [(gate 0, found)])
  (List.range 15).flatMap (fun i => test (cell params (pin i + 1) + limb 0) (pick i)) ++
    compared.2 ++
    [(236, compared.1 * ((List.range 15).map fun i => picked i * ofNat (i + 1)).sum)]

/-- The columns of the eliminator flag of a kind. -/
def kindCells (kind : F) : List (Nat × F) :=
  test (-6 + kind) 237 ++ test (-9 + kind) 239 ++ test (-10 + kind) 241 ++ [(243, flagOf kind)]

/-- A live row of the slot store for an imported declaration without a
value: its rank is zero, its name is zero, and its NatOp record is
requested once. Columns 85, 87, … hold the inverses of the first limbs of
the 36 reserved names. -/
def slotCells (params : Array F) (id kind : F) (address : List F) : List (Nat × F) :=
  [(0, 1), (1, id), (3, id), (7, kind), (30, kind), (32, 10 - kind), (70, 1), (72, 1),
    (244, 1)] ++
  (List.range 36).map (fun i => (85 + 2 * i, inverse (cell params (513 + 32 * i)))) ++
  (List.range 8).map (fun l => (22 + l, address.getD l 0)) ++
  classCells params address ++ kindCells kind

/-- AIR 11 accepts the row with all of its polynomials and the row emits
the event. -/
def provides (key : OracleCircuit) (params : Array F) (r : Frame) (event : Event) : Bool :=
  (key.circuit.airs[air]?).any fun a => (row a params r).any fun events => events.contains event

/-- AIR 11 accepts the row with all of its polynomials. -/
def accepted (key : OracleCircuit) (params : Array F) (r : Frame) : Bool :=
  (key.circuit.airs[air]?).any fun a => (row a params r).isSome

/-- An address that is not pinned. -/
def plain : List F := [1, 2, 3, 4, 5, 6, 7, 8]

/-- The pinned address of class 1 with another last limb. -/
def near (params : Array F) : List F :=
  (pinDigest params 0).take 7 ++ [cell params (pin 0 + 14) + 1]

/-- The names of the setup digests at the roots of the pins, in class
order. Classes 1 to 14 are the binary primitives of
`Core.primitiveName`, and class 15 is the successor. -/
def pinNames : List String :=
  ["Nat.add", "Nat.sub", "Nat.mul", "Nat.div", "Nat.mod", "Nat.gcd", "Nat.pow", "Nat.beq",
    "Nat.ble", "Nat.land", "Nat.lor", "Nat.xor", "Nat.shiftLeft", "Nat.shiftRight", "Nat.succ"]

/-- The production setup names the digest at the root of each pin as the
reserved address of the primitive of its class. -/
def named : Bool :=
  (List.range 15).all fun i =>
    (Generated.candidateDigests[root i]?).any fun entry =>
      entry.1 == "reserved address " ++ pinNames.getD i ""

#guard named

/- The production parameters hold the sign pairs of the pins, and the
first limbs of the pins are distinct. -/
#guard checkPins Generated.concreteParams

/-- Executable check against a decoded fixture and the production
parameters. A slot at the pinned address of class `i + 1` provides class
`i + 1`. A slot at another address provides class 0, also when seven
limbs equal those of a pin. A recursor, `Quot.lift` and `Quot.ind`
provide the flag, and an inductive type does not. -/
def positive (key : OracleCircuit) : Bool :=
  let params := Generated.concreteParams
  ((List.range 15).all fun i =>
    provides key params (frame (slotCells params 7 1 (pinDigest params i)))
      ((bus, [7, ofNat (i + 1), 0]), -1)) &&
  provides key params (frame (slotCells params 7 5 (pinDigest params 14)))
    ((bus, [7, 15, 0]), -1) &&
  provides key params (frame (slotCells params 7 1 plain)) ((bus, [7, 0, 0]), -1) &&
  provides key params (frame (slotCells params 7 1 (near params))) ((bus, [7, 0, 0]), -1) &&
  provides key params (frame (slotCells params 7 6 plain)) ((bus, [7, 0, 1]), -1) &&
  provides key params (frame (slotCells params 7 9 plain)) ((bus, [7, 0, 1]), -1) &&
  provides key params (frame (slotCells params 7 10 plain)) ((bus, [7, 0, 1]), -1) &&
  provides key params (frame (slotCells params 7 4 plain)) ((bus, [7, 0, 0]), -1)

/-- Controls on the same fixture. Each row differs from an accepted row
in the listed cells, and AIR 11 rejects it: the class of another pin, no
class at a pinned address, a class at an address that is not pinned, a
class at an address that equals a pin on seven limbs, a pinned address
without its first-limb indicator, no flag for a recursor, and a flag for
a definition. -/
def negative (key : OracleCircuit) : Bool :=
  let params := Generated.concreteParams
  let add := slotCells params 7 1 (pinDigest params 0)
  accepted key params (frame add) &&
  !accepted key params (frame ((236, 2) :: add)) &&
  !accepted key params (frame ((236, 0) :: add)) &&
  !accepted key params (frame ((236, 1) :: slotCells params 7 1 plain)) &&
  !accepted key params (frame ((236, 1) :: slotCells params 7 1 (near params))) &&
  !accepted key params
    (frame ((List.range 8).map (fun l => (22 + l, (pinDigest params 0).getD l 0)) ++
      slotCells params 7 1 plain)) &&
  !accepted key params (frame ((243, 0) :: slotCells params 7 6 plain)) &&
  !accepted key params (frame ((243, 1) :: slotCells params 7 1 plain))

#guard Generated.candidateCircuit.any positive

#guard Generated.candidateCircuit.any negative

/-- The production parameters satisfy the two facts about the pins. The
proof reads the fifteen pinned digests of the production setup. -/
theorem pins_concrete : Pins Generated.concreteParams := by
  have present : ∀ i < 15, (Generated.candidateDigests[root i]?).isSome = true := by
    decide +kernel
  refine Pins.of_signed (digests := Generated.candidateDigests.map Prod.snd)
    (entry := fun i =>
      ((Generated.candidateDigests[root i]?).map Prod.snd).getD EndToEnd.zero) ?_ ?_
  · intro i lt
    rw [Array.getElem?_map]
    cases found : Generated.candidateDigests[root i]? with
    | none =>
      have some := present i lt
      rw [found] at some
      cases some
    | some entry => rfl
  · decide +kernel

/-- A polynomial that reads only literals, parameters and the current
row. -/
def reads : Swirl.Expr → Bool
  | .lit _ | .param _ | .cur _ => true
  | .add a b | .sub a b | .mul a b => reads a && reads b
  | .neg a => reads a
  | _ => false

/-- The value of such a polynomial over parameters and a row that are
given as functions of the index. -/
def value (param col : Nat → F) : Swirl.Expr → F
  | .lit x => x
  | .param i => param i
  | .cur i => col i
  | .add a b => value param col a + value param col b
  | .sub a b => value param col a - value param col b
  | .mul a b => value param col a * value param col b
  | .neg a => -value param col a
  | _ => 0

theorem total_eq_value (params : Array F) (r : Frame) {e : Swirl.Expr} (plain : reads e = true) :
    total params r e = value (cell params) (cell r.cur) e := by
  induction e with
  | lit | param | cur => rfl
  | next | pv | first | last | transition => cases plain
  | add a b iha ihb | sub a b iha ihb | mul a b iha ihb =>
    simp only [reads, Bool.and_eq_true] at plain
    simp only [total, value, iha plain.1, ihb plain.2]
  | neg a ih =>
    simp only [total, value, ih plain]

/-- `Valid` as a test on the cells of the parameters and of the row. -/
def checkValid (param col : Nat → F) : Bool :=
  col 0 == 1 && zeros.all fun poly => reads poly && value param col poly == 0

theorem valid_of_check {params : Array F} {r : Frame} {param col : Nat → F}
    (atParam : ∀ k, cell params k = param k) (atCol : ∀ k, cell r.cur k = col k)
    (checked : checkValid param col = true) : Valid params r := by
  simp only [checkValid, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at checked
  refine ⟨(atCol 0).trans checked.1, fun poly mem => ?_⟩
  rw [total_eq_value params r (checked.2 poly mem).1, funext atParam, funext atCol]
  exact (checked.2 poly mem).2

/-- The cells of an array that lists the values of a function. -/
theorem cell_range (n : Nat) (f : Nat → F) (k : Nat) :
    cell ⟨(List.range n).map f⟩ k = if k < n then f k else 0 := by
  unfold cell
  by_cases lt : k < n
  · simp [lt]
  · simp [lt]

/-- The cells of a row over a list of cells. -/
def colAt (cells : List (Nat × F)) (col : Nat) : F :=
  if col < 258 then (cells.lookup col).getD 0 else 0

theorem cell_frame (cells : List (Nat × F)) (col : Nat) :
    cell (frame cells).cur col = colAt cells col :=
  cell_range 258 (fun i => (cells.lookup i).getD 0) col

/-- Small parameters: slot `16 * r + 2 * l` holds `1000 * (r + 1) + l` and
the next slot holds its negation. -/
def smallAt (slot : Nat) : F :=
  if slot < 1376 then
    if slot % 2 = 0 then ofNat (1000 * (slot / 16 + 1) + slot % 16 / 2)
    else -ofNat (1000 * (slot / 16 + 1) + slot % 16 / 2)
  else 0

def small : Array F := ⟨(List.range 1376).map smallAt⟩

theorem cell_small (k : Nat) : cell small k = smallAt k := by
  rw [small, cell_range]
  split
  · rfl
  · next beyond => simp [smallAt, beyond]

theorem small_pins : Pins small := by
  have negative : ∀ i < 15, ∀ l < 8, smallAt (pin i + 1 + 2 * l) = -smallAt (pin i + 2 * l) := by
    decide +kernel
  have distinct : ∀ i < 15, ∀ j < 15, smallAt (pin i) = smallAt (pin j) → i = j := by
    decide +kernel
  refine ⟨fun i lt l bound => ?_, fun i lt j bound same => ?_⟩
  · rw [cell_small, cell_small]
    exact negative i lt l bound
  · rw [cell_small, cell_small] at same
    exact distinct i lt j bound same

/-- The columns that the class, the flag and the NatOp record read. -/
def relevant (col : Nat) : Bool :=
  col < 2 || col == 7 || (22 ≤ col && col < 30) || (181 ≤ col && col < 245)

/-- A definition at the pinned address of class 1. -/
def addCells : List (Nat × F) :=
  [(0, 1), (1, 7), (7, 1), (244, 1), (22, 60000), (23, 60001), (24, 60002), (25, 60003),
    (26, 60004), (27, 60005), (28, 60006), (29, 60007), (181, 1), (184, 161396818),
    (186, 1127680574), (188, 499491275), (190, 80698409), (192, 1219607734), (194, 563840287),
    (196, 242095227), (198, 484190454), (200, 1395976220), (202, 1256378598), (204, 44017314),
    (206, 1046982165), (208, 1276178294), (210, 1969248607), (211, 1), (212, 1), (214, 1),
    (215, 1), (217, 1), (218, 1), (220, 1), (221, 1), (223, 1), (224, 1), (226, 1), (227, 1),
    (229, 1), (230, 1), (232, 1), (233, 1), (235, 1), (236, 1), (238, 402653184),
    (240, 251658240), (242, 1565873494), (243, 0)]

/-- A constructor at the pinned address of class 15. -/
def succCells : List (Nat × F) :=
  [(0, 1), (1, 8), (7, 5), (244, 1), (22, 38000), (23, 38001), (24, 38002), (25, 38003),
    (26, 38004), (27, 38005), (28, 38006), (29, 38007), (182, 44017314), (184, 609803867),
    (186, 837585732), (188, 1288553104), (190, 620618827), (192, 697988110), (194, 1191058715),
    (196, 1276178294), (198, 1046982165), (200, 628189299), (202, 1748713192), (204, 22008657),
    (206, 896384768), (208, 1530124043), (209, 1), (211, 1), (212, 1), (214, 1), (215, 1),
    (217, 1), (218, 1), (220, 1), (221, 1), (223, 1), (224, 1), (226, 1), (227, 1), (229, 1),
    (230, 1), (232, 1), (233, 1), (235, 1), (236, 15), (238, 2013265920), (240, 503316480),
    (242, 402653184), (243, 0)]

/-- A recursor at an address that is not pinned. -/
def recCells : List (Nat × F) :=
  [(0, 1), (1, 9), (7, 6), (244, 1), (22, 1), (23, 2), (24, 3), (25, 4), (26, 5), (27, 6),
    (28, 7), (29, 8), (182, 1010475007), (184, 190988620), (186, 377848199), (188, 1927700897),
    (190, 1585860407), (192, 1080050143), (194, 726083312), (196, 289851907), (198, 1358294492),
    (200, 744917941), (202, 1021795559), (204, 1995318173), (206, 1995601699), (208, 681521849),
    (210, 983400320), (211, 0), (214, 0), (217, 0), (220, 0), (223, 0), (226, 0), (229, 0),
    (232, 0), (235, 0), (236, 0), (237, 1), (240, 671088640), (242, 503316480), (243, 1)]

/- The three lists are the cells that `slotCells` computes for the small
parameters, on the columns that the class, the flag and the record read. -/
#guard addCells == (slotCells small 7 1 (pinDigest small 0)).filter fun cell => relevant cell.1
#guard succCells == (slotCells small 8 5 (pinDigest small 14)).filter fun cell => relevant cell.1
#guard recCells == (slotCells small 9 6 plain).filter fun cell => relevant cell.1

def addRow : Frame := frame addCells

def succRow : Frame := frame succCells

def recRow : Frame := frame recCells

theorem addRow_valid : Valid small addRow :=
  valid_of_check cell_small (cell_frame addCells) (by decide +kernel)

theorem succRow_valid : Valid small succRow :=
  valid_of_check cell_small (cell_frame succCells) (by decide +kernel)

theorem recRow_valid : Valid small recRow :=
  valid_of_check cell_small (cell_frame recCells) (by decide +kernel)

/-- The NatOp records of the three rows. The class is 1 at the first pin,
15 at the last pin and 0 at an address that is not pinned, and only the
recursor has the flag. -/
theorem records :
    emit small addRow provider = ((147, [7, 1, 0]), -1) ∧
    emit small succRow provider = ((147, [8, 15, 0]), -1) ∧
    emit small recRow provider = ((147, [9, 0, 1]), -1) := by
  decide +kernel

/-- The class column of the first row is the class of its address, as
`Valid.cls_val` derives it, and this class is not zero. -/
theorem addRow_class : (cell addRow.cur 236).val = 1 := by
  rw [addRow_valid.cls_val small_pins]
  decide +kernel

/-- The traces of an evaluation whose slot store holds one row. -/
def traces (row : Array F) : List (Option Trace) :=
  List.replicate 11 none ++ [some #[row]]

/-- A live row is read by the slot store of its trace, at the index in
its column 1. -/
theorem row_read {row : Array F} (live : cell row 0 = 1) :
    ReadAt (traces row) .slot #[row] 0 (cell row 1) (Store.slot.fields row) :=
  ⟨rfl, Nat.zero_lt_one, live, rfl, rfl⟩

/-- The only live row of the slot store of `traces row` is the row. -/
theorem single {row : Array F} {trace : Trace} {j : Nat} {id : F} {fields : List F}
    (read : ReadAt (traces row) .slot trace j id fields) : fields = Store.slot.fields row := by
  have same : trace = #[row] :=
    (Option.some.inj (Option.some.inj ((show (traces row)[Store.slot.air]? = some (some #[row])
      from rfl).symm.trans read.traceAt))).symm
  subst same
  have first : j = 0 := by
    have bound := read.inBounds
    simpa using bound
  subst first
  exact read.fieldsEq

/-- The slot store reads the row of the first pin at index 7, so the
hypothesis of the agreement on primitives is met on its trace. -/
theorem addRow_read :
    ReadAt (traces addRow.cur) .slot #[addRow.cur] 0 7 (Store.slot.fields addRow.cur) := by
  have index : cell addRow.cur 1 = 7 := (cell_frame addCells 1).trans (by decide +kernel)
  exact index ▸ row_read addRow_valid.live

/-- The slot store reads the row of the recursor at index 9, so the
hypothesis of the agreement on eliminators is met on its trace. -/
theorem recRow_read :
    ReadAt (traces recRow.cur) .slot #[recRow.cur] 0 9 (Store.slot.fields recRow.cur) := by
  have index : cell recRow.cur 1 = 9 := (cell_frame recCells 1).trans (by decide +kernel)
  exact index ▸ row_read recRow_valid.live

/-- The address of the row of the first pin is the first pin. -/
theorem addRow_address : pinDigest small 0 = (Store.slot.fields addRow.cur).drop 15 := by
  decide +kernel

/-- The kind of the row of the recursor is 6. -/
theorem recRow_kind : (Store.slot.fields recRow.cur).head? = some 6 := by
  decide +kernel

/-- An environment whose slots are primitives of class 1 agrees with a
slot store that holds the row of the first pin. -/
theorem addRow_agrees (d : Decoders) :
    Agrees small d { Admission.empty.1 with natOpClass := fun _ => 1 } (traces addRow.cur) where
  primitive read eq := by
    have fields := single read
    subst fields
    have first : 0 = _ := Nat.succ.inj eq
    subst first
    exact ⟨by decide, addRow_address⟩
  eliminator _ on := by cases on

/-- An environment whose slots are eliminators agrees with a slot store
that holds the row of a recursor. -/
theorem recRow_agrees (d : Decoders) :
    Agrees small d { Admission.empty.1 with eliminator := fun _ => true } (traces recRow.cur) where
  primitive _ eq := (Nat.succ_ne_zero _ eq.symm).elim
  eliminator read _ := by
    have head := congrArg List.head? (single read)
    simp only [List.head?_cons] at head
    exact .inl (Option.some.inj (head.trans recRow_kind))

/-- The agreement on primitives in a numbering of the declarations by
their addresses, on the same environment and trace. -/
theorem addRow_addressAgrees (slot : J0.Digest → Nat) :
    AddressAgrees small slot { Admission.empty.1 with natOpClass := fun _ => 1 }
      (traces addRow.cur) where
  primitive read eq := by
    have fields := single read
    subst fields
    have first : 0 = _ := Nat.succ.inj eq
    subst first
    exact ⟨by decide, addRow_address⟩
  eliminator _ on := by cases on

/-- The agreement on eliminators in a numbering of the declarations by
their addresses, on the same environment and trace. -/
theorem recRow_addressAgrees (slot : J0.Digest → Nat) :
    AddressAgrees small slot { Admission.empty.1 with eliminator := fun _ => true }
      (traces recRow.cur) where
  primitive _ eq := (Nat.succ_ne_zero _ eq.symm).elim
  eliminator read _ := by
    have head := congrArg List.head? (single read)
    simp only [List.head?_cons] at head
    exact .inl (Option.some.inj (head.trans recRow_kind))

end VLean.K.NatOp.Witness
