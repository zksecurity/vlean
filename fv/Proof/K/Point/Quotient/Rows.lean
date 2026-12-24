import Proof.K.Judgment.Constants
import Proof.K.Judgment.LiteralTyping.Reads
import Proof.K.Judgment.Quotient.Rows
import Proof.K.Slot.Quotient
import Spec.TermAdmission.QuotientAdmission

/-! The four admission selectors of AIR 211. The reduction and import selectors
share the AIR but do not publish on ExportCore. -/

set_option autoImplicit false
namespace VLean.K.Point.Quotient

open Swirl Expressions ExportCore Judgment
open Core.Admission.QuotientPackage (Part)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

def part (i : Fin 4) : Part :=
  match i.val with
  | 0 => .former
  | 1 => .ctor
  | 2 => .lift
  | _ => .ind

def exportRegister (i : Fin 4) : Nat := if i.val < 2 then 21 + 24 * i.val else 26 + 24 * i.val
def admissionRoute (i : Fin 4) : Route :=
  ⟨211, exportRegister i, 45, 19, 286 + 4 * i.val, i.val, .quotient (1744 + 80 * i.val)⟩

def rankColumn (i : Fin 4) : Nat := if i.val = 2 then 91 else 67
def parentRank (i : Fin 4) (r : Frame) : F := cell r.cur (rankColumn i)
def typeRank (i : Fin 4) : Nat := if i.val = 2 then 102 else 75
def eqRank (i : Fin 4) : Nat := rankColumn i + 5

def eqPin : Nat := 880
def formerPin : Nat := 1392
def memberPin (i : Fin 4) : Nat := formerPin + 32 * i.val
def eqTypePin : Nat := 1664
def memberTypePin (i : Fin 4) : Nat := 1696 + 80 * i.val

private def record (i : Fin 4) (slot : Nat) : Interaction :=
  ⟨7, (List.range' slot 24).map c, c i.val, 1⟩

private def pinRequest (i : Fin 4) (bus id offset : Nat) : Interaction :=
  ⟨bus, c id :: (Limbs.params offset).exprs, c i.val, 1⟩

private def rankedRequest (i : Fin 4) (bus : Nat) (message : List Swirl.Expr) : Interaction :=
  ⟨bus, message, c i.val, 1⟩

private def registers (i : Fin 4) : List (Nat × Interaction) :=
  let e := exportRegister i
  let base := if i.val = 2 then 48 else 24 * i.val + (if i.val = 3 then 5 else 0)
  [(base + 1, record i 19), (base + 2, record i 43),
   (base + (if i.val = 2 then 9 else 8), pinRequest i 28 43 eqPin),
   (base + (if i.val = 2 then 10 else 9), pinRequest i 29 46 eqTypePin),
   (base + (if i.val = 2 then 13 else 12), rankedRequest i 24 [c 43, k 1, c 46, c (eqRank i)]),
   (e - 8, pinRequest i 29 22 (memberTypePin i)),
   (e - 5, rankedRequest i 18 [c 22, c 10, c (typeRank i)]),
   (e - 1, ⟨28, c 19 :: (Limbs.params (memberPin i)).exprs, .neg (c (285 + 4 * i.val)), 0⟩),
   (e, (admissionRoute i).provider),
   (e + 1, ⟨24, [c 19, c 21, c 22, c (rankColumn i)], .neg (c (287 + 4 * i.val)), 0⟩),
   (e + 2, ⟨26, [c 19, c (rankColumn i)], .neg (c (288 + 4 * i.val)), 0⟩)] ++
    if i.val = 2 then [(51, record i 67),
      (62, pinRequest i 28 67 Judgment.Quotient.mkPin),
      (65, rankedRequest i 24 [c 67, k 1, c 70, c 99])] else []

private def gap (i : Fin 4) (child : Nat) : Requirement :=
  .split (c i.val) (Rule.gap (rankColumn i) child) (child + 1) (child + 2)

private def requirements (i : Fin 4) : List Requirement :=
  [.split (c i.val) (c (rankColumn i)) (rankColumn i + 1) (rankColumn i + 2),
    .split (c i.val) (.add (k (-1)) (c (rankColumn i))) (rankColumn i + 3) (rankColumn i + 4),
    gap i (eqRank i), gap i (typeRank i), equalWhen i.val 44 (k 4),
    equalWhen i.val 20 (k (ofNat (7 + i.val))),
    equalWhen i.val 21 (k (Slot.Interface.quotientArity i.val)),
    equalWhen i.val 26 (c (rankColumn i))] ++
    (List.range 8).map (fun j => equalWhen i.val (35 + j) (.param (memberPin i + 2 * j))) ++
    if i.val = 2 then [gap i 99, equalWhen i.val 68 (k 8)] else []

private def checkSelector (a : Air) (i : Fin 4) : Bool :=
  (requirements i).all (Requirement.matches a) &&
    (registers i).all (fun (j, it) => decide (a.interactions[j]? = some it))

private def selectors : List (Fin 4) := [0, 1, 2, 3]

def checkInventory (key : OracleCircuit) : Bool :=
  key.circuit.airs.any (fun a => a.id == 211) &&
    key.circuit.airs.all fun a => a.id != 211 || selectors.all (checkSelector a)

#guard Generated.candidateCircuit.any fun key =>
  checkInventory key && JudgmentRouting.checkInventory key &&
    Ranks.checkProviderInventory key && Constants.checkDeclarationRanks key

private def changeAir211 (key : OracleCircuit) (f : Air → Air) : OracleCircuit :=
  let airs := key.circuit.airs.map fun a => if a.id = 211 then f a else a
  let circuit := { key.circuit with airs := airs }
  { key with circuit := circuit }

#guard Generated.candidateCircuit.any fun key =>
  !checkInventory (changeAir211 key fun a =>
    let bad : Interaction := ⟨24, [c 67, k 1, c 70, c 102], c 2, 1⟩
    { a with interactions := a.interactions.set 65 bad })

#guard Generated.candidateCircuit.any fun key =>
  !checkInventory (changeAir211 key fun a =>
    { a with zeros := a.zeros.filter (· != .mul (c 3) (.sub (c 44) (k 4))) })

#guard Generated.candidateCircuit.any fun key =>
  !checkInventory (changeAir211 key fun a => { a with id := 0 })

theorem route_cases {route : Route} (listed : route ∈ routes) (air : route.air = 211) :
    ∃ i : Fin 4, route = admissionRoute i := by
  have mem : route ∈ routes.filter (fun r => r.air == 211) := List.mem_filter.mpr
    ⟨listed, beq_iff_eq.mpr air⟩
  change route ∈ [admissionRoute 0, admissionRoute 1, admissionRoute 2, admissionRoute 3] at mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨3, rfl⟩

theorem entry_address (i : Fin 4) (params : Array F) (r : Frame) :
    ((admissionRoute i).entry params r).address = paramDigest params (1712 + 80 * i.val) := by
  fin_cases i <;> rfl

structure DeclarationRequest (key : OracleCircuit) (params : Array F) (traces : List (Option Trace))
    (events : List Event) (limit : Nat) (id kind arity ty rank : F) : Prop where
  slot : ∃ tail, ((7, id :: kind :: arity :: ty :: tail), (1 : F)) ∈ events
  request : ((24, [id, 1, ty, rank]), (1 : F)) ∈ events
  matched : Ranks.MatchedProvider key params events 24 [id, 1, ty, rank]
  earlier : rank.val < limit

structure Premises (key : OracleCircuit) (params : Array F) (pvs : List (Array F))
    (traces : List (Option Trace)) (events : List Event) (i : Fin 4) (r : Frame) : Prop where
  own : ((7, cell r.cur 19 :: L.cols r.cur 20 23), (1 : F)) ∈ events
  address : (Limbs.row 35).read params r = paramDigest params (memberPin i)
  ownKind : cell r.cur 20 = ofNat (7 + i.val)
  ownArity : cell r.cur 21 = Slot.Interface.quotientArity i.val
  ownRank : cell r.cur 26 = parentRank i r
  parentBound : (parentRank i r).val < 2 ^ 28
  parentPositive : 0 < (parentRank i r).val
  eqAddress : ((28, cell r.cur 43 :: paramDigest params eqPin), (1 : F)) ∈ events
  eqHash : ((29, cell r.cur 46 :: paramDigest params eqTypePin), (1 : F)) ∈ events
  typeHash : ((29, cell r.cur 22 :: paramDigest params (memberTypePin i)), (1 : F)) ∈ events
  equality : DeclarationRequest key params traces events (parentRank i r).val
    (cell r.cur 43) 4 (cell r.cur 45) (cell r.cur 46) (cell r.cur (eqRank i))
  liftCtor : i.val = 2 → DeclarationRequest key params traces events (parentRank i r).val
    (cell r.cur 67) 8 (cell r.cur 69) (cell r.cur 70) (cell r.cur 99)
  ctorAddress : i.val = 2 →
    ((28, cell r.cur 67 :: paramDigest params Judgment.Quotient.mkPin), (1 : F)) ∈ events
  typeCheck : (cell r.cur (typeRank i)).val < (parentRank i r).val ∧
    JudgmentRouting.HasProvider key params pvs traces events 18
      [cell r.cur 22, cell r.cur 10, cell r.cur (typeRank i)]

/-- Recover the slot records, address and expression requests, and strict
descent to every matched declaration or Check row used by the admission. -/
theorem premises_of_provider {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
    {heights : List (Option Nat)} {traces : List (Option Trace)} {events out : List Event}
    {a : Air} {r : Frame} {i : Fin 4}
    (inventory : checkInventory key = true)
    (ranks : Constants.checkDeclarationRanks key = true)
    (batch : Batch key params pvs heights traces events)
    (routing : Routing key params pvs traces events)
    (member : a ∈ key.circuit.airs)
    (provider : ActiveRow (admissionRoute i) a params r out events) :
    Premises key params pvs traces events i r := by
  have inv := List.all_eq_true.mp (Bool.and_eq_true_iff.mp inventory).2 a member
  have id : a.id = 211 := provider.airId
  simp only [id, bne_self_eq_false, Bool.false_or] at inv
  have sel := List.all_eq_true.mp inv i (show i ∈ selectors by fin_cases i <;> decide)
  obtain ⟨reqs, regs⟩ := Bool.and_eq_true_iff.mp sel
  have live : cell r.cur i.val = 1 := provider.live
  have send {j : Nat} {it : Interaction} (mem : (j, it) ∈ registers i) :
      emit params r it ∈ events :=
    provider.included _ (L.row_emit provider.accepted (List.mem_of_getElem?
      (of_decide_eq_true (List.all_eq_true.mp regs _ mem))))
  have recordAt {j slot : Nat} (mem : (j, record i slot) ∈ registers i) :
      ((7, L.cols r.cur slot 24), (1 : F)) ∈ events := by
    simpa only [emit, record, List.map_map, Function.comp_def, total, live, L.cols] using send mem
  have pinAt {j bus slot offset : Nat} (mem : (j, pinRequest i bus slot offset) ∈ registers i) :
      ((bus, cell r.cur slot :: paramDigest params offset), (1 : F)) ∈ events := by
    simpa only [emit, pinRequest, Limbs.exprs, paramDigest, List.map_cons, List.map_map,
      Function.comp_def, total, live] using send mem
  have splitAt {value : Swirl.Expr} {lo hi : Nat}
      (mem : Requirement.split (c i.val) value lo hi ∈ requirements i) :
      (total params r value).val < 2 ^ 28 :=
    (Range.split_of_row batch.bounds provider.accepted provider.included
      (List.all_eq_true.mp reqs _ mem) live).2
  have col {j : Nat} {rhs : Swirl.Expr} (mem : equalWhen i.val j rhs ∈ requirements i) :
      cell r.cur j = total params r rhs := by
    have z := (row_total provider.accepted).1 _
      (of_decide_eq_true (List.all_eq_true.mp reqs _ mem))
    by_cases zero : rhs = k 0
    · simpa [equalWhen, zero, total, live] using z
    · simp only [zero, ite_false, total, live, Fin.one_mul] at z
      grind
  have parentBound : (parentRank i r).val < 2 ^ 28 :=
    splitAt (value := c (rankColumn i)) (lo := rankColumn i + 1) (hi := rankColumn i + 2)
      (by fin_cases i <;> decide)
  have descend {child : Nat} (mem : gap i child ∈ requirements i)
      (bound : (cell r.cur child).val < 2 ^ 28) : (cell r.cur child).val < (parentRank i r).val :=
    (Range.lt28 bound parentBound (splitAt mem)
      (by simp only [Rule.gap, parentRank, total]; grind)).1
  have decl {slot child : Nat} {tag : F}
      (slotRead : ((7, L.cols r.cur slot 24), (1 : F)) ∈ events)
      (tagEq : cell r.cur (slot + 1) = tag)
      (request : ((24, [cell r.cur slot, 1, cell r.cur (slot + 3), cell r.cur child]),
        (1 : F)) ∈ events)
      (split : gap i child ∈ requirements i) :
      DeclarationRequest key params traces events (parentRank i r).val (cell r.cur slot) tag
        (cell r.cur (slot + 2)) (cell r.cur (slot + 3)) (cell r.cur child) := by
    obtain ⟨bound, matched⟩ := Constants.declaration_rank batch ranks request
    have tail : L.cols r.cur slot 24 =
        cell r.cur slot :: cell r.cur (slot + 1) :: cell r.cur (slot + 2) ::
        cell r.cur (slot + 3) :: L.cols r.cur (slot + 4) 20 := by
      simp only [L.cols, List.range'_succ, List.map_cons]
    rw [tail, tagEq] at slotRead
    exact ⟨⟨_, slotRead⟩, request, matched, descend split bound⟩
  refine {
    own := recordAt (j := (if i.val = 2 then 48 else 24 * i.val + (if i.val = 3 then 5 else 0)) + 1)
      (by fin_cases i <;> decide)
    address := ?_
    ownKind := col (rhs := k (ofNat (7 + i.val))) (by fin_cases i <;> decide)
    ownArity := col (rhs := k (Slot.Interface.quotientArity i.val)) (by fin_cases i <;> decide)
    ownRank := col (rhs := c (rankColumn i)) (by fin_cases i <;> decide)
    parentBound
    parentPositive := ?_
    eqAddress := pinAt (j := if i.val = 2 then 57 else exportRegister i - 13)
      (by fin_cases i <;> decide)
    eqHash := pinAt (j := if i.val = 2 then 58 else exportRegister i - 12)
      (by fin_cases i <;> decide)
    typeHash := pinAt (j := exportRegister i - 8) (by fin_cases i <;> decide)
    equality := ?_
    liftCtor := ?_
    ctorAddress := ?_
    typeCheck := ?_ }
  · rw [read_row]
    unfold rowDigest paramDigest
    apply List.map_congr_left
    intro j hj
    exact col (rhs := .param (memberPin i + 2 * j))
      (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨j, hj, rfl⟩)))
  · have positive := splitAt (value := .add (k (-1)) (c (rankColumn i)))
      (lo := rankColumn i + 3) (hi := rankColumn i + 4) (by fin_cases i <;> decide)
    exact (Range.lt28 (show (0 : F).val < 2 ^ 28 by decide) parentBound positive
      (by simp only [parentRank, total]; grind)).1
  · have request := send (j := if i.val = 2 then 61 else exportRegister i - 9)
        (it := rankedRequest i 24 [c 43, k 1, c 46, c (eqRank i)]) (by fin_cases i <;> decide)
    exact decl (slot := 43) (recordAt
      (j := (if i.val = 2 then 48 else 24 * i.val + (if i.val = 3 then 5 else 0)) + 2)
      (by fin_cases i <;> decide)) (col (rhs := k 4) (by fin_cases i <;> decide))
      (by simpa only [emit, rankedRequest, List.map_cons, List.map_nil, List.cons_append, List.nil_append, total, live] using request)
      (by fin_cases i <;> decide)
  · intro lift
    have same : i = 2 := Fin.ext lift
    subst i
    exact decl (slot := 67) (child := 99) (recordAt (j := 51) (by decide))
      (col (rhs := k 8) (by decide))
      (by simpa only [emit, rankedRequest, List.map_cons, List.map_nil, total, live] using
        send (j := 65) (it := rankedRequest 2 24 [c 67, k 1, c 70, c 99]) (by decide))
      (by decide)
  · intro lift
    have same : i = 2 := Fin.ext lift
    subst i
    exact pinAt (j := 62) (by decide)
  · have request := send (j := exportRegister i - 5)
        (it := rankedRequest i 18 [c 22, c 10, c (typeRank i)]) (by fin_cases i <;> decide)
    obtain ⟨bound, matched⟩ := routing.ranked (bus := 18) (pre := [cell r.cur 22, cell r.cur 10])
      («k» := cell r.cur (typeRank i)) (by decide)
      (by simpa only [emit, rankedRequest, List.map_cons, List.map_nil, List.cons_append, List.nil_append, total, live] using request)
    exact ⟨descend (by fin_cases i <;> decide) bound, matched⟩

end VLean.K.Point.Quotient
