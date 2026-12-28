import Proof.K.Nested.Tables.Inventory
import Proof.K.Nested.View.Block
import Proof.K.Nested.Tele
import Proof.K.Nested.Lift
import Proof.K.Nested.Occur
import Proof.K.Nested.Infer.Rows

/-! The lookups which the `tables` rules make in the other certificate families,
and the projection tables which the header's table entries denote.

The header, member and constructor entries are read by `View.BlockTables`. The
predicates below add only what these rules read besides: the two counts, the
constructor type at the certificate's level representation, and the table and
body entries as functional lookups. -/

set_option autoImplicit false
namespace VLean.K.Nested.Tables
open Swirl Expressions Core.Families.Nested
open Core.Families.Nested.PublicCheck
open CoreSoundness (Names term)
open Shift (readTerm readTerms)

/-- The certificate's level representation: with large elimination, index 0
is the motive's universe and index `i + 1` the block's `i`. -/
def blockNames (large : Bool) : Names :=
  { indexNames with
    levelParam := fun i =>
      if large && i == 0 then motiveName else indexNames.levelParam (i - large.toNat) }

/-- These are the names of the inference family's bundles. -/
theorem bundle_names (B : Infer.Bundle) : B.names = blockNames B.large := rfl

/-- The block's own universe names are the positional range `[L, nu + L)`. -/
theorem paramNames_block (large : Bool) (n : Nat) :
    Occur.paramNames (blockNames large) large.toNat (large.toNat + n) = formals n := by
  unfold Occur.paramNames formals
  rw [Nat.add_sub_cancel_left, List.range'_eq_map_range, List.map_map]
  apply List.map_congr_left
  intro i _
  cases large <;> simp [blockNames, indexNames]

/-- The entries of the certificate's projection tables, as a lookup by table
and by body index. `count` tables are listed; table `tb` belongs to member
`member tb`, has `fields tb` bodies, and body `i` is stored as `body tb i`. -/
structure TableRows where
  count : Nat
  member : Nat → Nat
  ctor : Nat → Nat
  fields : Nat → Nat
  body : Nat → Nat → VLean.Expr

/-- Body `i` of table `tb` in the certificate's level representation. -/
def TableRows.bodyTerm (rows : TableRows) (p : PublicBlock) (tb i : Nat) : ConLeche.Expr :=
  term (blockNames p.original.large) id (rows.body tb i)

/-- The con-leche table recorded by the entries of table `tb`. -/
def TableRows.table (rows : TableRows) (p : PublicBlock) (tb : Nat) : ConLeche.ProjTable :=
  { structName := ((p.original.members[rows.member tb]?).map
      fun m => indexNames.constant m.former.index).getD .anonymous
    levelParams := formals p.original.numUniverses
    numParams := p.original.numParams
    ctor := indexNames.constant (rows.ctor tb)
    numFields := rows.fields tb
    bodies := ((List.range (rows.fields tb)).map (rows.bodyTerm p tb)).toArray }

def TableRows.tables (rows : TableRows) (p : PublicBlock) : List ConLeche.ProjTable :=
  (List.range rows.count).map (rows.table p)

/-- Lookups in the header family at this certificate key, beyond
`View.BlockTables`. A table or body request reads the entry at its index. No
clause relates a table entry to the constructor it should come from, and none
says that a body is well scoped: those are the conclusions of this family. -/
structure TableReads (events : List Event) (d : Decoders) (traces : List (Option Trace))
    (b first : F) (p : PublicBlock) (rows : TableRows) : Prop where
  counts : ∀ {q nu np l nm nr na ns nc nmin nrt nt rp sort isProp rec},
    ((222, [b, first, q, nu, np, l, nm, nr, na, ns, nc, nmin, nrt, nt, rp, sort, isProp, rec]), (1 : F)) ∈ events →
    p.original.members.length = nm.val ∧ rows.count = nt.val
  constructorType : ∀ {i j id nf ty typer m ctor},
    ((227, [b, first, i, j, id, nf, ty, typer]), (1 : F)) ∈ events →
    p.original.members[i.val]? = some m → m.ctors[j.val]? = some ctor →
    readTerm (blockNames p.original.large) d traces typer =
      encode (formals p.original.numUniverses) ctor.type
  entries : ∀ {tb member ctor nf}, ((236, [b, first, tb, member, ctor, nf]), (1 : F)) ∈ events →
    rows.member tb.val = member.val ∧ rows.ctor tb.val = d.slot ctor ∧ rows.fields tb.val = nf.val
  bodies : ∀ {tb i body}, ((237, [b, first, tb, i, body]), (1 : F)) ∈ events →
    rows.body tb.val i.val = readExpr d traces body

/-- Lookups in the view family made by the resolution rules, at a view level. -/
structure ResolveReads (events : List Event) (d : Decoders) (b first : F)
    (source : Core.Environment) (view : ConLeche.Env) (level : Nat) : Prop where
  viewAny : ∀ {lvl slot arity ty}, ((240, [b, first, lvl, slot, arity, ty]), (1 : F)) ∈ events →
    lvl.val ≤ level → ∃ ci, view.find? (indexNames.constant (d.slot slot)) = some ci
  natSlot : ∀ {slot}, ((248, [b, first, 0, slot]), (1 : F)) ∈ events →
    ∃ ty rank, source.natAddress (d.slot slot) = true ∧
      source.constType (d.slot slot) 0 ty rank ∧ Core.NatSlots source
  stringSlot : ∀ {slot}, ((248, [b, first, 1, slot]), (1 : F)) ∈ events →
    ∃ ty rank, source.stringAddress (d.slot slot) = some .stringType ∧
      source.constType (d.slot slot) 0 ty rank ∧ Core.StringSlots source

/-- The layout checks of the K providers whose proofs these rules use. -/
structure HelperChecks (key : OracleCircuit) : Prop where
  levels : Levels.checkAir key = true
  get : Arrays.checkGet key = true
  concat : Judgment.Stuck.checkConcat key = true
  reverse : ArrayOps.checkReverse key = true
  strip : Tele.checkStrip key = true
  bvarSeq : Tele.checkBvarSeq key = true
  lift : Lift.checkLift key = true
  instLift : Lift.checkInstLift key = true
  bound : Occur.checkLBB key = true
  noFvar : Occur.checkNoFv key = true
  levelConcat : Nested.Levels.checkLConcat key = true
  levelIn : Occur.checkLvIn key = true
  levelsIn : Occur.checkLvInA key = true
  levelRange : Occur.checkLpIn key = true

end VLean.K.Nested.Tables
