/-
Decoded boundary AIRs from crates/vlean-circuit/src/boundary.rs at 389aed5b.
One live row is represented by its inputs, enabled lookups and publications.
Comparisons use full values. The enclosing trace supplies store validity, bus
balance and ordered occurrences. A boundary slot observes the address column
directly: an imported opaque or family member does not open its address here.
-/
import Spec.Rules.AdmissionTrace
set_option autoImplicit false

namespace VLean.AdmissionRules.Boundary
open AdmissionSoundness.QuotientPackage (Part)

structure Slot where
  kind : Cell
  name : ConLeche.Name
  u : Cell
  address : Value
  rank : Cell
  typeId : Cell
  valueId : Cell
  hasValue : Cell
  setId : Cell

structure Columns where
  slot : Cell → Option Slot
  expression : Cell → Option Value
  members : Cell → Option (List Value)

inductive Fields where
  | axiomSlot | definition (body : Value) | theoremSlot | opaqueSlot
  | inductiveSlot (params indices ctors recursive : Cell)
  | ctor (params fields : Cell)
  | recursor (params indices motives minors k count : Cell) (rules : List Value)
  | quot (part : Part)

def Fields.kind : Fields → Cell
  | .axiomSlot => 0 | .definition _ => 1 | .theoremSlot => 2 | .opaqueSlot => 3
  | .inductiveSlot .. => 4 | .ctor .. => 5 | .recursor .. => 6
  | .quot p => AdmissionSoundness.QuotientPackage.kind p

-- recursor_chain: the zero prefix is the interface seed; each subsequent
-- row appends one actual rule and publishes that item at the previous index.
def Fields.info (u : Cell) (name : ConLeche.Name) (ty : Value) : Fields → Value
  | .axiomSlot => Value.record .infoAxiom [u] [ty]
  | .definition body => Value.record .infoDef [u] [ty,body]
  | .theoremSlot => Value.record .infoThm [u] [ty]
  | .opaqueSlot => Value.record .infoOpaque [u] [.name name,ty]
  | .inductiveSlot p i n r => Value.record .infoInd [u,p,i,n,r] [.name name,ty]
  | .ctor p f => Value.record .infoCtor [u,p,f] [.name name,ty]
  | .recursor p i m b k n rules =>
      rules.foldl Value.snoc (Value.record .infoRec [u,p,i,m,b,k,n] [.name name,ty])
  | .quot part => Value.record .quotientInfo [AdmissionSoundness.QuotientPackage.arity part]
      [AdmissionSoundness.QuotientPackage.typeValue part]

def Fields.check (slot : Slot) (ty : Value) (members : List Value) : Fields → Prop
  | .axiomSlot => slot.address = Value.record .addrAxiom [slot.u] [.name slot.name,ty]
  | .definition body => slot.address = Value.record .addrDef [slot.u] [.name slot.name,ty,body]
  | .theoremSlot => slot.address = Value.record .addrThm [slot.u] [.name slot.name,ty]
  | .opaqueSlot => True
  | .inductiveSlot p i n r => Ranged p ∧ Ranged i ∧ Ranged n ∧ IsBit r
  | .ctor p f => Ranged p ∧ Ranged f
  | .recursor p i m b k n rules =>
      Ranged p ∧ Ranged i ∧ Ranged m ∧ Ranged b ∧ IsBit k ∧ Ranged n ∧ rules.length = n.val
  | .quot part => slot.u = AdmissionSoundness.QuotientPackage.arity part ∧
      slot.address = AdmissionSoundness.QuotientPackage.memberAddress part ∧
      ty = AdmissionSoundness.QuotientPackage.typeValue part ∧ members = [] ∧
      slot.name = AdmissionSoundness.QuotientPackage.memberName part

structure Opening where
  type : Value
  fields : Fields
  axioms : List Value
  bindType : Bool
  bindValue : Bool

def Opening.core (o : Opening) (slot : Slot) : Value :=
  Value.record .core [] [slot.address,o.fields.info slot.u slot.name o.type,Value.axioms o.axioms]

def Binding (cols : Columns) (s : Slot) (o : Opening) : Prop :=
  (o.bindType = true → cols.expression s.typeId = some o.type) ∧
  (o.bindValue = true → ∃ body, o.fields = .definition body ∧ s.hasValue = 1 ∧
    cols.expression s.valueId = some body)

-- import_opening reads ImportCore and publishes VerifiedImport on this same
-- slot/core pair, plus Address and Imported. ConstType and ConstValue are
-- separately gated. Rank zero concerns this provider's local slot.
def ImportOpening (cols : Columns) (id : Cell) (o : Opening) (core : Value) : Prop :=
  ∃ slot, cols.slot id = some slot ∧ slot.rank = 0 ∧ slot.kind = o.fields.kind ∧
    cols.members slot.setId = some o.axioms ∧ o.fields.check slot o.type o.axioms ∧
    core = o.core slot ∧ Binding cols slot o

inductive Published (id : Cell) (s : Slot) (o : Opening) : Fact → Prop where
  | address : Published id s o (.address id s.address)
  | type (enabled : o.bindType = true) : Published id s o (.constType id s.u s.typeId 0)
  | body (enabled : o.bindValue = true) : Published id s o (.constValue id s.valueId 0)
  | former (p i n r) (fields : o.fields = .inductiveSlot p i n r) : Published id s o (.indData id p i n r 0)
  | ctor (p f) (fields : o.fields = .ctor p f) : Published id s o (.ctorData id p f 0)
  | recData (p i m b k n rules) (fields : o.fields = .recursor p i m b k n rules) :
      Published id s o (.recData id (p + m + b) i 0)
  | recK (p i m b n rules) (fields : o.fields = .recursor p i m b 1 n rules) : Published id s o (.recK id p 0)
  | item (p i m b k n rules j v) (fields : o.fields = .recursor p i m b k n rules)
      (atIndex : rules[j.val]? = some v) : Published id s o (.recItem id j v)

-- imports_air and export_leaf select different occurrence buses. The judgment
-- import position counts down, whereas an export's position counts up from zero.
inductive Occurrence where
  | declaration (slot : Cell) (core : Value)
  | judgment (core : Value)

def Occurrence.core : Occurrence → Value | .declaration _ v | .judgment v => v

structure Buses where
  declarationImport : Cell → Prop
  verifiedImport : Cell → Value → Prop
  declarationExport : Cell → Prop
  exportCore : Cell → Value → Prop
  judgmentImport : Cell → Value → Prop
  judgmentExport : Cell → Value → Prop

def Imports (b : Buses) (xs : List Occurrence) : Prop :=
  xs.length < 2 ^ 28 ∧ ∀ (i : Nat) (x : Occurrence), xs[i]? = some x →
    match x with
    | .declaration s v => b.declarationImport s ∧ b.verifiedImport s v
    | .judgment v => b.judgmentImport (Fin.ofNat _ (xs.length - i)) v

inductive Tree where
  | empty | leaf (core : Value) | branch (left right : Tree)

def ExportLeaf (b : Buses) (index : Nat) : Occurrence → Prop
  | .declaration s v => b.declarationExport s ∧ b.exportCore s v
  | .judgment v => b.judgmentExport (Fin.ofNat _ index) v

-- exports_air handles zero separately. Its nonempty ExportTree starts at 0.
-- export_node constrains the left count to a power of two and right ≤ left.
inductive ExportTree (b : Buses) : Nat → List Occurrence → Tree → Prop where
  | leaf (start x) (ranged : start < 2 ^ 28) (read : ExportLeaf b start x) :
      ExportTree b start [x] (.leaf x.core)
  | node (start xs ys t u) (bound : start + (xs.length + ys.length) < 2 ^ 28)
      (power : ∃ k < 28, xs.length = 2 ^ k) (right : 0 < ys.length ∧ ys.length ≤ xs.length)
      (leftTree : ExportTree b start xs t) (rightTree : ExportTree b (start + xs.length) ys u) :
      ExportTree b start (xs ++ ys) (.branch t u)

def Exports (b : Buses) (xs : List Occurrence) (t : Tree) : Prop :=
  xs.length < 2 ^ 28 ∧ ((xs = [] ∧ t = .empty) ∨ ExportTree b 0 xs t)

-- The imports accumulator commits to this ordered list. exports_air publishes
-- BatchMode with its chosen bit; only judgment openings and the declarations
-- specified by slot_air consume it. The data tree represents the export endpoint.
structure Statement where
  imports : List Value
  exports : Tree

def Rows (cols : Columns) (b : Buses) (ins outs : List Occurrence) (st : Statement) : Prop :=
  Imports b ins ∧ st.imports = ins.map Occurrence.core ∧ Exports b outs st.exports ∧
  ∀ id v, Occurrence.declaration id v ∈ ins → ∃ o, ImportOpening cols id o v

def Tree.leaves : Tree → List Value
  | .empty => []
  | .leaf v => [v]
  | .branch l r => l.leaves ++ r.leaves

end VLean.AdmissionRules.Boundary
