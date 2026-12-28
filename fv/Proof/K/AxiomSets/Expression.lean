import Proof.K.AxiomSets.Expression.Rows
import Proof.CoreLocality.Slices
import Proof.TermAdmission.PublicSupport

/-! The AXSET field of a checked expression record bounds the constants of
its decoded term. An opening of that set contains an opening of the set
declared by the slot of every `const` node, through each child, binder and
free-variable type. Each slot is the one read on bus 7 by the constant's own
row. No admission history is used.

A projection's owner is different. `expression_air` in
`crates/vlean-circuit/src/store.rs` gives a PROJ row the set of its target
only, as `CoreSoundness.Locality.Kept` records. The owner's slot is read and
its kind is fixed to an inductive type, and its set stays unrelated. The
statements keep that record for the owner and make no claim about its set, so
`TermAdmission.References`, which also counts owners, needs a separate bound
on them. -/

set_option autoImplicit false
namespace VLean.K.AxiomSets.Expression

open Swirl Stores Expressions

local notation "c" => Swirl.Expr.cur

/-- `TermAdmission.References` with a separate predicate for projection owners. -/
def ReferencesWith (constant owner : Nat → Prop) : VLean.Expr → Prop
  | .const i _ => constant i
  | .proj i _ e => owner i ∧ ReferencesWith constant owner e
  | .fvar _ t => ReferencesWith constant owner t
  | .app f a | .lam f a | .pi f a => ReferencesWith constant owner f ∧ ReferencesWith constant owner a
  | .letE t v b =>
    ReferencesWith constant owner t ∧ ReferencesWith constant owner v ∧
      ReferencesWith constant owner b
  | _ => True

theorem referencesWith_same {P : Nat → Prop} {e : VLean.Expr} :
    ReferencesWith P P e ↔ TermAdmission.References P e := by
  induction e <;> simp_all [ReferencesWith, TermAdmission.References]

theorem ReferencesWith.mono {P Q P' Q' : Nat → Prop} (constants : ∀ i, P i → P' i)
    (owners : ∀ i, Q i → Q' i) {e : VLean.Expr} (h : ReferencesWith P Q e) :
    ReferencesWith P' Q' e := by
  induction e <;> simp_all [ReferencesWith]

/-- Dropping the owners leaves the constants that the circuit's sets follow. -/
theorem ReferencesWith.kept {P Q : Nat → Prop} {e : VLean.Expr} (h : ReferencesWith P Q e) :
    CoreSoundness.Locality.Kept P e := by
  induction e <;> simp_all [ReferencesWith, CoreSoundness.Locality.Kept]

/-- Slot `i` is decoded from an identifier with a unit Slot record whose
AXSET field opens inside the bound. -/
def SlotBelow (d : Decoders) (events : List Event) (log : J0.Log) (bound : List J0.Digest)
    (i : Nat) : Prop :=
  ∃ id kind ax, SlotRecord events id kind ax ∧ d.slot id = i ∧
    Union.OpensBelow events log ax bound

/-- Slot `i` is decoded from an identifier with a unit Slot record of kind 4,
an inductive type. Nothing is known about the record's AXSET field. -/
def OwnerSlot (d : Decoders) (events : List Event) (i : Nat) : Prop :=
  ∃ id ax, SlotRecord events id 4 ax ∧ d.slot id = i

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {log : J0.Log} {bound : List J0.Digest} {d : Decoders}

/-- The induction over the natural value of the expression index, at the
store row of each record. -/
theorem references_of_row
    (batch : Batch key params pvs heights traces events)
    (exprs : Expressions.checkInventory key = true)
    (sites : Expression.checkInventory key = true)
    (inventory : AxiomSets.checkInventory key = true) (order : checkStoreOrder key = true)
    (prefixOrder : Union.checkPrefixOrder key = true)
    (requests : Union.checkRequests key = true)
    (setup : AxiomSets.SetupLogged params log) (signed : Union.EmptySigned params)
    (compress : UnitCompressLogged log events) (good : ¬J0.Bad log)
    {arity : Fin 4} {trace : Trace} {j : Nat} {id : F} {fields : List F}
    (found : ReadAt traces (.expr arity) trace j id fields)
    (below : Union.OpensBelow events log (cell (frameAt trace #[] j).cur 16) bound) :
    ReferencesWith (SlotBelow d events log bound) (OwnerSlot d events) (readExpr d traces id) := by
  induction rank : id.val using Nat.strong_induction_on generalizing arity trace j id fields with
  | ind n ih =>
    have h := batch.checkedRow exprs found
    have row := row_of_read batch sites found
    have step := batch.read_at d found
    have descend {gate : Swirl.Expr} {col start lo hi : Nat} (positive : 0 < arity.val)
        (mem : ∀ req ∈ child arity.val gate col start lo hi, req ∈ requirements arity)
        (active : total #[] (frameAt trace #[] j) gate = 1)
        (inside : Union.OpensBelow events log
          (cell (frameAt trace #[] j).cur (start + 7)) bound) :
        (cell (frameAt trace #[] j).cur col).val < id.val ∧
          ReferencesWith (SlotBelow d events log bound) (OwnerSlot d events)
            (readExpr d traces (cell (frameAt trace #[] j).cur col)) := by
      obtain ⟨descent, sent⟩ := batch.childAt exprs found h positive mem active
      obtain ⟨_, _, _, childRow⟩ := batch.lookupExpr sent
      have ax := record_cell childRow (offset := 7) (by decide)
      exact ⟨descent, ih _ (rank ▸ descent) childRow (ax ▸ inside) rfl⟩
    rw [step]
    fin_cases arity
    · have kind : (cell (frameAt trace #[] j).cur 9).val = 0 := congrArg Fin.val h.kind0
      simp [construct, kind, ReferencesWith]
    · rcases h.kind1 with sort | nat | string
      · have kind : (cell (frameAt trace #[] j).cur 9).val = 2 := congrArg Fin.val sort
        simp [construct, kind, ReferencesWith]
      · have kind : (cell (frameAt trace #[] j).cur 9).val = 9 := congrArg Fin.val nat
        simp [construct, kind, Core.Primitive.Literal.expr, ReferencesWith]
      · have kind : (cell (frameAt trace #[] j).cur 9).val = 10 := congrArg Fin.val string
        simp [construct, kind, ReferencesWith]
    · rcases h.kind2 with fvar | const | binary
      · have kind : (cell (frameAt trace #[] j).cur 9).val = 1 := congrArg Fin.val fvar
        have on := h.gate1.1 fvar
        obtain ⟨descent, type⟩ := descend (gate := c 25) (col := 11) (start := 30) (lo := 28)
          (hi := 29) (by decide) (requirements_subset (by decide)) on
          (row.fvar batch inventory order on below)
        simp only [construct, kind, ite_eq_left descent, ReferencesWith]
        exact type
      · have kind : (cell (frameAt trace #[] j).cur 9).val = 3 := congrArg Fin.val const
        obtain ⟨slot, set⟩ := row.const batch inventory order (h.gate3.1 const) below
        simp only [construct, kind, ReferencesWith]
        exact ⟨_, _, _, slot, rfl, set⟩
      · have on := (h.binaryGates binary).1
        obtain ⟨left, right⟩ := row.binary batch inventory order prefixOrder requests setup
          signed compress good on below
        obtain ⟨dx, x⟩ := descend (gate := binaryGate) (col := 10) (start := 124) (lo := 120)
          (hi := 121) (by decide) (requirements_subset (by decide)) on left
        obtain ⟨dy, y⟩ := descend (gate := binaryGate) (col := 11) (start := 132) (lo := 122)
          (hi := 123) (by decide) (requirements_subset (by decide)) on right
        rcases binary with app | lam | pi
        · have kind : (cell (frameAt trace #[] j).cur 9).val = 4 := congrArg Fin.val app
          simp only [construct, kind, ite_eq_left dx, ite_eq_left dy, ReferencesWith]
          exact ⟨x, y⟩
        · have kind : (cell (frameAt trace #[] j).cur 9).val = 5 := congrArg Fin.val lam
          simp only [construct, kind, ite_eq_left dx, ite_eq_left dy, ReferencesWith]
          exact ⟨x, y⟩
        · have kind : (cell (frameAt trace #[] j).cur 9).val = 6 := congrArg Fin.val pi
          simp only [construct, kind, ite_eq_left dx, ite_eq_left dy, ReferencesWith]
          exact ⟨x, y⟩
    · rcases h.kind3 with letE | proj
      · have kind : (cell (frameAt trace #[] j).cur 9).val = 7 := congrArg Fin.val letE
        have on := h.gate7.1 letE
        obtain ⟨type, value, body⟩ := row.letE batch inventory order prefixOrder requests setup
          signed compress good on below
        obtain ⟨dx, x⟩ := descend (gate := c 25) (col := 10) (start := 30) (lo := 26)
          (hi := 27) (by decide) (requirements_subset (by decide)) on type
        obtain ⟨dy, y⟩ := descend (gate := c 25) (col := 11) (start := 38) (lo := 28)
          (hi := 29) (by decide) (requirements_subset (by decide)) on value
        obtain ⟨dz, z⟩ := descend (gate := c 25) (col := 12) (start := 48) (lo := 46)
          (hi := 47) (by decide) (requirements_subset (by decide)) on body
        simp only [construct, kind, ite_eq_left dx, ite_eq_left dy, ite_eq_left dz, ReferencesWith]
        exact ⟨x, y, z⟩
      · have kind : (cell (frameAt trace #[] j).cur 9).val = 8 := congrArg Fin.val proj
        have on := h.gate8.1 proj
        obtain ⟨owner, target⟩ := row.proj batch inventory order on below
        obtain ⟨dz, z⟩ := descend (gate := c 84) (col := 12) (start := 112) (lo := 110)
          (hi := 111) (by decide) (requirements_subset (by decide)) on target
        simp only [construct, kind, ite_eq_left dz, ReferencesWith]
        exact ⟨⟨_, _, owner, rfl⟩, z⟩

/-- Every unit Expr record whose AXSET field opens inside a bound decodes to
a term whose constants have slot records with sets inside the same bound.
A projection owner has a slot record of an inductive type. -/
theorem references_of_request
    (batch : Batch key params pvs heights traces events)
    (exprs : Expressions.checkInventory key = true)
    (sites : Expression.checkInventory key = true)
    (inventory : AxiomSets.checkInventory key = true) (order : checkStoreOrder key = true)
    (prefixOrder : Union.checkPrefixOrder key = true)
    (requests : Union.checkRequests key = true)
    (setup : AxiomSets.SetupLogged params log) (signed : Union.EmptySigned params)
    (compress : UnitCompressLogged log events) (good : ¬J0.Bad log)
    {id kind x y z lbr fvb lpb ax : F}
    (sent : ((3, [id, kind, x, y, z, lbr, fvb, lpb, ax]), (1 : F)) ∈ events)
    (below : Union.OpensBelow events log ax bound) :
    ReferencesWith (SlotBelow d events log bound) (OwnerSlot d events) (readExpr d traces id) := by
  obtain ⟨_, _, _, found⟩ := batch.lookupExpr sent
  have eq := fields_eq found
  simp only [List.cons.injEq, and_true] at eq
  exact references_of_row batch exprs sites inventory order prefixOrder requests setup signed
    compress good found (eq.2.2.2.2.2.2.2 ▸ below)

/-- In the predicate that follows the circuit's sets, where a projection
keeps only its target: every kept constant has its set inside the bound. -/
theorem kept_of_request
    (batch : Batch key params pvs heights traces events)
    (exprs : Expressions.checkInventory key = true)
    (sites : Expression.checkInventory key = true)
    (inventory : AxiomSets.checkInventory key = true) (order : checkStoreOrder key = true)
    (prefixOrder : Union.checkPrefixOrder key = true)
    (requests : Union.checkRequests key = true)
    (setup : AxiomSets.SetupLogged params log) (signed : Union.EmptySigned params)
    (compress : UnitCompressLogged log events) (good : ¬J0.Bad log)
    {id kind x y z lbr fvb lpb ax : F}
    (sent : ((3, [id, kind, x, y, z, lbr, fvb, lpb, ax]), (1 : F)) ∈ events)
    (below : Union.OpensBelow events log ax bound) :
    CoreSoundness.Locality.Kept (SlotBelow d events log bound) (readExpr d traces id) :=
  (references_of_request batch exprs sites inventory order prefixOrder requests setup signed
    compress good sent below).kept

/-- In `TermAdmission.References`, which also counts projection owners: each
constant or owner either has its set inside the bound or is an owner read as
an inductive type. -/
theorem references_or_owner
    (batch : Batch key params pvs heights traces events)
    (exprs : Expressions.checkInventory key = true)
    (sites : Expression.checkInventory key = true)
    (inventory : AxiomSets.checkInventory key = true) (order : checkStoreOrder key = true)
    (prefixOrder : Union.checkPrefixOrder key = true)
    (requests : Union.checkRequests key = true)
    (setup : AxiomSets.SetupLogged params log) (signed : Union.EmptySigned params)
    (compress : UnitCompressLogged log events) (good : ¬J0.Bad log)
    {id kind x y z lbr fvb lpb ax : F}
    (sent : ((3, [id, kind, x, y, z, lbr, fvb, lpb, ax]), (1 : F)) ∈ events)
    (below : Union.OpensBelow events log ax bound) :
    TermAdmission.References
      (fun i => SlotBelow d events log bound i ∨ OwnerSlot d events i)
      (readExpr d traces id) :=
  referencesWith_same.mp ((references_of_request batch exprs sites inventory order prefixOrder
    requests setup signed compress good sent below).mono (fun _ => .inl) (fun _ => .inr))

/-- With a separate bound on the sets of the projection owners, every
constant and owner of the term has its set inside the bound. -/
theorem references_of_owners
    (batch : Batch key params pvs heights traces events)
    (exprs : Expressions.checkInventory key = true)
    (sites : Expression.checkInventory key = true)
    (inventory : AxiomSets.checkInventory key = true) (order : checkStoreOrder key = true)
    (prefixOrder : Union.checkPrefixOrder key = true)
    (requests : Union.checkRequests key = true)
    (setup : AxiomSets.SetupLogged params log) (signed : Union.EmptySigned params)
    (compress : UnitCompressLogged log events) (good : ¬J0.Bad log)
    {id kind x y z lbr fvb lpb ax : F}
    (sent : ((3, [id, kind, x, y, z, lbr, fvb, lpb, ax]), (1 : F)) ∈ events)
    (below : Union.OpensBelow events log ax bound)
    (owners : ∀ i, OwnerSlot d events i → SlotBelow d events log bound i) :
    TermAdmission.References (SlotBelow d events log bound) (readExpr d traces id) :=
  referencesWith_same.mp ((references_of_request batch exprs sites inventory order prefixOrder
    requests setup signed compress good sent below).mono (fun _ h => h) owners)

end VLean.K.AxiomSets.Expression
