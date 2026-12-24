import Proof.K.Slot.ImportType
import Proof.K.Point.Opening
import Proof.K.Expressions.Digest

/-! Binding of the universe arity and term digest in an INFO opening.
An opaque, inductive, constructor or recursor interface includes the
name before the type. The other interfaces put the type first. -/

set_option autoImplicit false
namespace VLean.K.Slot
open Swirl J0 Expressions ExportCore
open private row_logged from Proof.K.Point.Opening

def typeIndex (tag : F) : Nat := if tag.val ∈ [67,68,69,70] then 1 else 0

def TypeOpening (log : Log) (info : Digest) (arity : F) (ty : Digest) : Prop :=
  ∃ (tag : F) (metadata : Digest) (payload : List Digest),
    Absorb log zero ((tag :: arity :: metadata) :: payload) info ∧
    payload[typeIndex tag]? = some ty

theorem TypeOpening.unique {log : Log} {info t u : Digest} {m n : F}
    (good : ¬Bad log) (left : TypeOpening log info m t) (right : TypeOpening log info n u) :
    m = n ∧ t = u := by
  obtain ⟨_, _, _, first, x⟩ := left
  obtain ⟨_, _, _, second, y⟩ := right
  have eq := (blocks_of_absorb good first).symm.trans (blocks_of_absorb good second)
  simp only [List.cons.injEq] at eq
  obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := eq
  exact ⟨rfl, Option.some.inj (x.symm.trans y)⟩

namespace Interface
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

/-- The state after the header, the tag, and the six remaining header
fields. All these AIRs put the arity in column 25. -/
structure Plan where
  state : Nat
  tag : F
  fields : List Swirl.Expr

def plan (air : Nat) : Option Plan :=
  match air with
  | 50 => some ⟨92, 64, List.replicate 6 (k 0)⟩
  | 51 => some ⟨108, 65, List.replicate 6 (k 0)⟩
  | 52 => some ⟨92, 66, List.replicate 6 (k 0)⟩
  | 53 => some ⟨68, 67, List.replicate 6 (k 0)⟩
  | 54 => some ⟨79, 68, [c 68,c 71,c 74,c 77,k 0,k 0]⟩
  | 55 => some ⟨75, 69, [c 68,c 71,k 0,k 0,k 0,k 0]⟩
  | 56 => some ⟨95, 70, [c 68,c 71,c 74,c 77,c 80,c 81]⟩
  | _ => none

def Plan.initial (p : Plan) : Interaction :=
  ⟨2, List.replicate 8 (k 0) ++ (k p.tag :: c 25 :: p.fields) ++ (Limbs.row p.state).exprs, c 0, 1⟩

def Plan.typeState (p : Plan) : Nat := if typeIndex p.tag = 1 then p.state + 8 else p.state

def Plan.finish (p : Plan) : Nat :=
  if p.tag = 65 then p.typeState + 8 + 8 else p.typeState + 8

def recRequest : Interaction :=
  ⟨40, [c 1, c 81] ++ (Limbs.row 111).exprs ++ (Limbs.row 84).exprs, c 0, 1⟩

def Plan.check (p : Plan) (a : Air) : Bool :=
  p.fields.length == 6 &&
  a.interactions.contains p.initial &&
  (typeIndex p.tag != 1 || a.interactions.contains (Point.rowStep p.state 9)) &&
  a.interactions.contains (Point.rowStep p.typeState 26) &&
  (p.tag != 65 || a.interactions.contains (Point.rowStep (p.typeState + 8) 68)) &&
  (p.tag != 70 || (p.finish == 111 && a.interactions.contains recRequest)) &&
  Address.tied a (c 0) (Limbs.row (if p.tag == 70 then 84 else p.finish)).exprs (Limbs.row 50).exprs

def checkInventory (key : OracleCircuit) : Bool :=
  key.circuit.airs.all fun a => match plan a.id with
    | some p => p.check a
    | none => true

variable {a : Air} {r : Frame} {params : Array F} {events out : List Event}
  {key : OracleCircuit} {log : Log} {p : Plan}

private theorem initial_logged (width : p.fields.length = 6)
    (compress : UnitCompressLogged log events) (live : cell r.cur 0 = 1)
    (sent : emit params r p.initial ∈ events) :
    (⟨zero, p.tag :: cell r.cur 25 :: p.fields.map (total params r),
      Point.digest r p.state⟩ : Call) ∈ log := by
  have event : ((2, zero ++ (p.tag :: cell r.cur 25 :: p.fields.map (total params r)) ++
      Point.digest r p.state), (1 : F)) ∈ events := by
    simpa only [emit, Plan.initial, List.map_append, List.map_replicate, List.map_cons,
      total, zero, live, Limbs.exprs, Point.digest, List.map_map, Function.comp_def] using sent
  have call := compress _ _ _ (by decide) (by simp [width]) (by simp [Point.digest]) event
  have eq : List.zipWith (· + ·) (Point.digest r p.state) zero = Point.digest r p.state := by
    apply List.ext_getElem (by simp [Point.digest, zero])
    intro i _ _
    simp only [zero, List.getElem_zipWith, List.getElem_replicate, Fin.add_zero]
  rwa [eq] at call

/-- A recursor appends a sequence of rule digests to the seed. -/
def RecChain (log : Log) (events : List Event) : Prop :=
  ∀ {i n : F} {seed finish : Digest}, seed.length = 8 → finish.length = 8 →
    ((40, [i,n] ++ seed ++ finish), (1 : F)) ∈ events →
    ∃ tail, Absorb log seed tail finish

theorem Plan.opening_tagged (checked : p.check a = true) (compress : UnitCompressLogged log events)
    (accepted : row a params r = some out) (included : ∀ e ∈ out, e ∈ events)
    (live : cell r.cur 0 = 1) (chain : RecChain log events) :
    ∃ metadata : Digest, ∃ payload : List Digest,
      Absorb log zero ((p.tag :: cell r.cur 25 :: metadata) :: payload) (Point.digest r 50) ∧
      payload[typeIndex p.tag]? = some (Point.digest r 26) := by
  simp only [Plan.check, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, List.contains_iff_mem,
    bne_iff_ne] at checked
  obtain ⟨⟨⟨⟨⟨⟨width, initial⟩, named⟩, typed⟩, value⟩, recs⟩, tied⟩ := checked
  have send (it : Interaction) (mem : it ∈ a.interactions) :=
    included _ (L.row_emit accepted mem)
  have first := initial_logged width compress live (send _ initial)
  have ty := row_logged p.typeState 26 compress live (send _ typed)
  have eq := Address.tied_sound (row_total accepted).1 (show total params r (c 0) = 1 from live) tied
  have aligned : Point.digest r (if p.tag = 70 then 84 else p.finish) = Point.digest r 50 := by
    simpa only [Point.digest, Limbs.exprs, List.map_map, Function.comp_def, total, beq_iff_eq] using eq
  have after : ∃ tail, Absorb log (Point.digest r (p.typeState + 8)) tail (Point.digest r 50) := by
    by_cases recursor : p.tag = 70
    · obtain ⟨finish, mem⟩ := recs.resolve_left (not_not.mpr recursor)
      have sent := send _ mem
      have suffix : ((40, [cell r.cur 1, cell r.cur 81] ++ Point.digest r 111 ++ Point.digest r 84),
          (1 : F)) ∈ events := by
        simpa only [emit, recRequest, List.map_append, List.map_cons, List.map_nil, total, live,
          Point.digest, Limbs.exprs, List.map_map, Function.comp_def] using sent
      simp only [Plan.finish, recursor, show (70 : F) ≠ 65 by decide, ite_false] at finish
      rw [ite_eq_left recursor] at aligned
      rw [← aligned, finish]
      exact chain (by simp [Point.digest]) (by simp [Point.digest]) suffix
    rw [ite_eq_right recursor] at aligned
    rw [← aligned]
    by_cases defn : p.tag = 65
    · have step := row_logged (p.typeState + 8) 68 compress live
        (send _ (value.resolve_left (not_not.mpr defn)))
      rw [Plan.finish, ite_eq_left defn]
      exact ⟨_, .step step .done⟩
    · rw [Plan.finish, ite_eq_right defn]
      exact ⟨_, .done⟩
  obtain ⟨tail, rest⟩ := after
  by_cases name : typeIndex p.tag = 1
  · have step := row_logged p.state 9 compress live (send _ (named.resolve_left (not_not.mpr name)))
    rw [← show p.typeState = p.state + 8 from ite_eq_left name] at step
    exact ⟨_, _, .step first (.step step (.step ty rest)), by rw [name]; rfl⟩
  · have idx : typeIndex p.tag = 0 := by
      unfold typeIndex at name ⊢
      split <;> grind
    rw [← show p.typeState = p.state from ite_eq_right name] at first
    exact ⟨_, _, .step first (.step ty rest), by rw [idx]; rfl⟩

theorem Plan.opening (checked : p.check a = true) (compress : UnitCompressLogged log events)
    (accepted : row a params r = some out) (included : ∀ e ∈ out, e ∈ events)
    (live : cell r.cur 0 = 1) (chain : RecChain log events) :
    TypeOpening log (Point.digest r 50) (cell r.cur 25) (Point.digest r 26) := by
  exact ⟨p.tag, p.opening_tagged checked compress accepted included live chain⟩

end Interface
end VLean.K.Slot
