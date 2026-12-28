import Proof.K.Stores
import Proof.K.Range
import Spec.Rules.Substitution

set_option autoImplicit false
namespace VLean.K.Expressions
open Swirl Stores

/-- All observations below refer to one checked K evaluation. -/
structure Batch (key : OracleCircuit) (params : Array F) (pvs : List (Array F))
    (heights : List (Option Nat)) (traces : List (Option Trace)) (events : List Event) : Prop where
  decoded : Generated.decodeCheckedKernel Generated.candidateSlots = some key
  stores : Stores.checkInventory key = true
  evaluation : evaluate key.circuit params pvs heights traces = some events
  balance : ∃ boundary, Balanced (events ++ boundary) ∧ ∀ e ∈ boundary, e.1.1 = 2

theorem Batch.bounds {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
    {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
    (batch : Batch key params pvs heights traces events) : Range.LookupBounds events := by
  obtain ⟨boundary, balance, bus⟩ := batch.balance
  have inv := batch.stores
  simp only [Stores.checkInventory, Bool.and_eq_true] at inv
  exact Stores.rangeBounds_of_evaluate batch.decoded inv.1.1.1 inv.1.1.2 batch.evaluation balance bus

theorem Batch.lookup {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
    {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
    (batch : Batch key params pvs heights traces events) {bus : Nat} {id : F} {fields : List F}
    (internal : bus = 3 ∨ bus = 4) (sent : ((bus, id :: fields), (1 : F)) ∈ events) :
    ∃ (s : Store) (trace : Trace) (j : Nat), s.bus = bus ∧ ReadAt traces s trace j id fields := by
  obtain ⟨boundary, balance, onlyBus⟩ := batch.balance
  exact lookup_of_evaluate batch.decoded batch.stores batch.evaluation balance onlyBus
    (by rcases internal with rfl | rfl <;> decide) sent

theorem Batch.lookupExpr {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
    {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
    (batch : Batch key params pvs heights traces events) {id : F} {fields : List F}
    (sent : ((3, id :: fields), (1 : F)) ∈ events) :
    ∃ (arity : Fin 4) (trace : Trace) (j : Nat), ReadAt traces (.expr arity) trace j id fields := by
  obtain ⟨s, trace, j, bus, found⟩ := batch.lookup (.inl rfl) sent
  cases s with
  | level | exprArray | levelArray | slot => simp [Store.bus] at bus
  | expr arity => exact ⟨arity, trace, j, found⟩

/-- The attribute tail of the eight-field Expr record, in bus order. -/
def Attributes (term : VLean.Expr) (lbr fvb lpb : F) : Prop :=
  term.lbr = lbr.val ∧ term.fvb = fvb.val ∧ Core.exprLpb term = lpb.val ∧ lpb.val < 2 ^ 28

theorem fields_cell {s : Store} {trace : Trace} {traces : List (Option Trace)}
    {j offset : Nat} {id : F} {fields : List F}
    (read : ReadAt traces s trace j id fields) (lt : offset < s.payload.2) :
    fields[offset]? = some (cell (frameAt trace #[] j).cur (s.payload.1 + offset)) := by
  rw [read.fieldsEq]
  simp [Store.fields, L.cols, List.getElem?_map, List.getElem?_range' lt]

theorem fields_eq {arity : Fin 4} {trace : Trace} {traces : List (Option Trace)}
    {j : Nat} {id : F} {fields : List F} (read : ReadAt traces (.expr arity) trace j id fields) :
    fields = [cell (frameAt trace #[] j).cur 9, cell (frameAt trace #[] j).cur 10,
      cell (frameAt trace #[] j).cur 11, cell (frameAt trace #[] j).cur 12,
      cell (frameAt trace #[] j).cur 13, cell (frameAt trace #[] j).cur 14,
      cell (frameAt trace #[] j).cur 15, cell (frameAt trace #[] j).cur 16] :=
  read.fieldsEq

end VLean.K.Expressions
