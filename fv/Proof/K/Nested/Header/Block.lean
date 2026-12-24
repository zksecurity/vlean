import Proof.K.Nested.Header.Facts
import Proof.K.Nested.View.Block

/-! The recovered tables as the public block read by the view rules.

`Represents` states which fields of a public block and of its witness the
tables determine. It suffices for `View.BlockTables`. The block built from
the tables represents them, so the statement has an instance for every
header row. -/

set_option autoImplicit false
noncomputable section
namespace VLean.K.Nested.Header
open Swirl Expressions Core.Families Core.Families.Nested Core.Families.Nested.PublicCheck
open Judgment.Application (Store)

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {r : Frame} {j : Nat} {T : Tables} {p : PublicBlock} {w : RelaxedWitness}

/-- The constructor fields that bus 227 states. -/
def ctorFields (x : Constructor) : Nat × Nat × VLean.Expr := (x.index, x.numFields, x.type)

/-- The member fields that buses 226 and 227 state. -/
def memberFields (m : Core.Families.Member) : Nat × Nat × VLean.Expr × List (Nat × Nat × VLean.Expr) :=
  (m.former.index, m.numIndices, m.former.type, m.ctors.map ctorFields)

def CtorData.fields (d : Decoders) (traces : List (Option Trace)) (x : CtorData) : Nat × Nat × VLean.Expr :=
  (d.slot x.slot, x.numFields.val, readExpr d traces x.type)

def MemData.fields (d : Decoders) (traces : List (Option Trace)) (x : MemData) :
    Nat × Nat × VLean.Expr × List (Nat × Nat × VLean.Expr) :=
  (d.slot x.slot, x.numIndices.val, readExpr d traces x.type, x.ctors.map (·.fields d traces))

/-- The public block and the witness have the contents of the tables. -/
structure Represents (d : Decoders) (traces : List (Option Trace)) (r : Frame) (T : Tables)
    (p : PublicBlock) (w : RelaxedWitness) : Prop where
  numUniverses : p.original.numUniverses = (cell r.cur 136).val
  numParams : p.original.numParams = (cell r.cur 121).val
  large : p.original.large.toNat = (cell r.cur 102).val
  members : p.original.members.map memberFields = T.members.map (·.fields d traces)
  recursors : p.recursors.map (·.constant.index) = T.recs.map fun x => d.slot x.slot
  gtys : w.gtys = T.recs.map fun x => encode (recursorFormals p.original) (readExpr d traces x.gty)

private theorem map_at {α β γ : Type} {f : α → γ} {g : β → γ} {xs : List α} {ys : List β}
    (same : xs.map f = ys.map g) {i : Nat} {y : β} (at_ : ys[i]? = some y) :
    ∃ x, xs[i]? = some x ∧ f x = g y := by
  have h := congrArg (fun l => l[i]?) same
  simp only [List.getElem?_map, at_, Option.map_some, Option.map_eq_some_iff] at h
  exact h

/-- The unit reads of a header key open the represented public block. -/
theorem blockTables (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) (h : Row key params pvs traces events hdr j r)
    (tables : Recovers key params pvs traces events r T) (rep : Represents d traces r T p w) :
    View.BlockTables events d traces (cell r.cur 56) (cell r.cur 80) p w where
  header := by
    intro q nu np l nm nr na ns nc nmin nrt nt rp sort isProp rec sent
    have read := header_read batch checked h sent rfl
    simp only [hdr, member, List.map_cons, List.map_nil, total, List.cons.injEq] at read
    obtain ⟨_, _, _, nuEq, npEq, lEq, _⟩ := read
    exact ⟨nuEq ▸ rep.numUniverses, npEq ▸ rep.numParams, lEq ▸ rep.large⟩
  members := by
    intro i slot ni nc ty typer sent
    obtain ⟨x, at_, rfl, rfl, count, rfl, _⟩ := tables.member_read batch checked h sent
    obtain ⟨m, memAt, same⟩ := map_at rep.members at_
    simp only [memberFields, MemData.fields, Prod.mk.injEq] at same
    refine ⟨m, memAt, same.1, same.2.1, ?_, same.2.2.1⟩
    simpa [count] using congrArg List.length same.2.2.2
  constructors := by
    intro i j id nf ty typer sent
    obtain ⟨x, y, at_, ctorAt, rfl, rfl, rfl, _⟩ := tables.ctor_read batch checked h sent
    obtain ⟨m, memAt, same⟩ := map_at rep.members at_
    simp only [memberFields, MemData.fields, Prod.mk.injEq] at same
    obtain ⟨z, at', fields⟩ := map_at same.2.2.2 ctorAt
    simp only [ctorFields, CtorData.fields, Prod.mk.injEq] at fields
    exact ⟨m, z, memAt, at', fields⟩
  recursors := by
    intro i id ni tgt nr ty cls gty sent
    obtain ⟨x, at_, rfl, _, _, _, _, _, rfl⟩ := tables.rec_read batch checked h sent
    obtain ⟨rec, recAt, same⟩ := map_at rep.recursors at_
    refine ⟨_, by simp only [shape, List.getElem?_map, List.getElem?_zipIdx, recAt, Option.map_some]; rfl, ?_, rfl, ?_⟩
    · simp only [encodeConstant, same]
    · simp only [rep.gtys, List.getElem?_map, at_, Option.map_some]

/-! ## The block of the tables -/

def constantOf (d : Decoders) (traces : List (Option Trace)) (names : Nat → ConLeche.Name) (slot type : F) :
    Constant := ⟨d.slot slot, names (d.slot slot), readExpr d traces type⟩

def RuleData.record (d : Decoders) (traces : List (Option Trace)) (y : RuleData) : RuleRecord :=
  ⟨d.slot y.ctor, y.numFields.val, readExpr d traces y.rhs⟩

def RecData.record (d : Decoders) (traces : List (Option Trace)) (names : Nat → ConLeche.Name) (x : RecData) :
    RecursorRecord :=
  ⟨constantOf d traces names x.slot x.type, x.numIndices.val, x.rules.map (·.record d traces)⟩

/-- A constructor entry with the rule of the same index. -/
def constructorOf (d : Decoders) (traces : List (Option Trace)) (names : Nat → ConLeche.Name)
    (z : CtorData) (y : RuleData) : Constructor :=
  { constantOf d traces names z.slot z.type with numFields := z.numFields.val, rhs := readExpr d traces y.rhs }

/-- A member entry with the recursor of the same index. -/
def memberOf (d : Decoders) (traces : List (Option Trace)) (names : Nat → ConLeche.Name) (isK : Nat → Bool)
    (m : MemData) (x : RecData) : Core.Families.Member where
  former := constantOf d traces names m.slot m.type
  numIndices := m.numIndices.val
  ctors := List.zipWith (constructorOf d traces names) m.ctors x.rules
  recursor := constantOf d traces names x.slot x.type
  isK := isK (d.slot m.slot)

/-- The public block of the tables. The names and the K flags are not in
the header tables, so they are arguments. -/
def Tables.publicBlock (T : Tables) (d : Decoders) (traces : List (Option Trace)) (r : Frame)
    (names : Nat → ConLeche.Name) (isK : Nat → Bool) : PublicBlock where
  original :=
    { numUniverses := (cell r.cur 136).val
      numParams := (cell r.cur 121).val
      members := List.zipWith (memberOf d traces names isK) T.members T.recs
      recursive := cell r.cur 186 != 0
      large := cell r.cur 102 != 0 }
  auxiliary := (T.recs.drop T.members.length).map (·.record d traces names)

private theorem zipWith_eq_map {α β γ : Type} {f : α → β → γ} {g : β → γ} :
    ∀ {xs : List α} {ys : List β}, xs.length = ys.length →
      (∀ {i : Nat} {x : α} {y : β}, xs[i]? = some x → ys[i]? = some y → f x y = g y) → List.zipWith f xs ys = ys.map g
  | [], [], _, _ => rfl
  | x :: xs, y :: ys, len, all => by
    simp only [List.zipWith_cons_cons, List.map_cons, List.cons.injEq]
    exact ⟨all (i := 0) rfl rfl, zipWith_eq_map (by simpa using len) fun {i _ _} hx hy =>
      all (i := i+1) (by simpa using hx) (by simpa using hy)⟩

private theorem zipWith_eq_map_left {α β γ : Type} {f : α → β → γ} {g : α → γ} {xs : List α} {ys : List β}
    (len : xs.length ≤ ys.length)
    (all : ∀ {i : Nat} {x : α} {y : β}, xs[i]? = some x → ys[i]? = some y → f x y = g x) :
    List.zipWith f xs ys = xs.map g := by
  induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih =>
    cases ys with
    | nil => exact absurd len (by simp)
    | cons y ys =>
      simp only [List.zipWith_cons_cons, List.map_cons, List.cons.injEq]
      exact ⟨all (i := 0) rfl rfl, ih (by simpa using len) fun {i _ _} hx hy =>
        all (i := i+1) (by simpa using hx) (by simpa using hy)⟩

private theorem zipWith_take {α β γ : Type} (f : α → β → γ) (xs : List α) (ys : List β) :
    List.zipWith f xs ys = List.zipWith f xs (ys.take xs.length) := by
  induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys => simp only [List.length_cons, List.take_succ_cons, List.zipWith_cons_cons, ← ih ys]

variable (names : Nat → ConLeche.Name) (isK : Nat → Bool)

private theorem sizes (store : Store key params pvs heights traces events d)
    (h : Row key params pvs traces events hdr j r) (tables : Recovers key params pvs traces events r T) :
    T.members.length ≤ T.recs.length := by
  rw [tables.members_length, tables.recs_length, (header_facts store h).numRecs]
  omega

/-- The recursor records of the block are all entries of the recursor
table: an original recursor has the fields and rules of its member. -/
theorem publicBlock_recursors (store : Store key params pvs heights traces events d)
    (checked : checkInventory key = true) (get : Arrays.checkGet key = true)
    (reader : d.readLevels = Arrays.readLevels traces) (h : Row key params pvs traces events hdr j r)
    (tables : Recovers key params pvs traces events r T) :
    (T.publicBlock d traces r names isK).recursors = T.recs.map (·.record d traces names) := by
  have le := sizes store h tables
  have original : (List.zipWith (memberOf d traces names isK) T.members T.recs).map
      (fun m => (⟨m.recursor, m.numIndices, m.ctors.map fun z => ⟨z.index, z.numFields, z.rhs⟩⟩ : RecursorRecord)) =
      (T.recs.take T.members.length).map (·.record d traces names) := by
    rw [zipWith_take, List.map_zipWith]
    apply zipWith_eq_map (by simp [le])
    intro i m x memAt recAt
    have lt : i < T.members.length := (List.getElem?_eq_some_iff.mp memAt).1
    rw [List.getElem?_take_of_lt lt] at recAt
    have small : i < (cell r.cur 99).val := tables.members_length ▸ lt
    obtain ⟨m', at', indices, count⟩ := (rec_facts store checked get reader h tables recAt).original small
    rw [memAt] at at'
    cases at'
    simp only [memberOf, RecData.record, RecursorRecord.mk.injEq, indices, true_and, List.map_zipWith]
    apply zipWith_eq_map count.symm
    intro n z y ctorAt ruleAt
    obtain ⟨m', z', at', at'', slot, fields⟩ := (rule_facts store checked h tables recAt ruleAt).original small
    rw [memAt] at at'
    cases at'
    rw [ctorAt] at at''
    cases at''
    simp only [constructorOf, constantOf, RuleData.record, slot, fields]
  simp only [PublicBlock.recursors, Tables.publicBlock, original]
  rw [← List.map_append, List.take_append_drop]

/-- The recursor prefix of the block is the checked header column. -/
theorem publicBlock_recPrefix (store : Store key params pvs heights traces events d)
    (checked : checkInventory key = true) (get : Arrays.checkGet key = true)
    (reader : d.readLevels = Arrays.readLevels traces) (h : Row key params pvs traces events hdr j r)
    (tables : Recovers key params pvs traces events r T) :
    (T.publicBlock d traces r names isK).recPrefix = (cell r.cur 176).val := by
  rw [PublicBlock.recPrefix, publicBlock_recursors names isK store checked get reader h tables,
    (header_facts store h).recPrefix, ← tables.rules_total store.batch checked h, ← tables.recs_length]
  simp [Tables.publicBlock, RecData.record, Function.comp_def]

/-- The block of the tables represents them. -/
theorem publicBlock_represents (store : Store key params pvs heights traces events d)
    (checked : checkInventory key = true) (get : Arrays.checkGet key = true)
    (reader : d.readLevels = Arrays.readLevels traces) (h : Row key params pvs traces events hdr j r)
    (tables : Recovers key params pvs traces events r T)
    (gtys : w.gtys = T.recs.map fun x => encode
      (recursorFormals (T.publicBlock d traces r names isK).original) (readExpr d traces x.gty)) :
    Represents d traces r T (T.publicBlock d traces r names isK) w where
  numUniverses := rfl
  numParams := rfl
  large := by
    rcases (header_facts store h).large with z | one
    · have : cell r.cur 102 = 0 := Fin.ext z
      simp [Tables.publicBlock, this]
    · have : cell r.cur 102 = 1 := Fin.ext one
      simp only [Tables.publicBlock, this]
      decide
  members := by
    simp only [Tables.publicBlock, List.map_zipWith]
    apply zipWith_eq_map_left (sizes store h tables)
    intro i m x memAt recAt
    have small : i < (cell r.cur 99).val := tables.members_length ▸ (List.getElem?_eq_some_iff.mp memAt).1
    obtain ⟨m', at', _, count⟩ := (rec_facts store checked get reader h tables recAt).original small
    rw [memAt] at at'
    cases at'
    simp only [memberFields, memberOf, MemData.fields, constantOf, Prod.mk.injEq, true_and, List.map_zipWith]
    exact zipWith_eq_map_left (Nat.le_of_eq count.symm) fun _ _ => rfl
  recursors := by
    rw [publicBlock_recursors names isK store checked get reader h tables]
    simp [RecData.record, constantOf, Function.comp_def]
  gtys := gtys

/-- Every header row determines ordered tables, and the public block built
from them satisfies the block reads of the view rules at this key. -/
theorem blockTables_of_header (store : Store key params pvs heights traces events d)
    (checked : checkInventory key = true) (get : Arrays.checkGet key = true)
    (reader : d.readLevels = Arrays.readLevels traces) (h : Row key params pvs traces events hdr j r) :
    ∃ T, Recovers key params pvs traces events r T ∧ ∀ (names : Nat → ConLeche.Name) (isK : Nat → Bool)
      (w : RelaxedWitness), (w.gtys = T.recs.map fun x => encode
        (recursorFormals (T.publicBlock d traces r names isK).original) (readExpr d traces x.gty)) →
      View.BlockTables events d traces (cell r.cur 56) (cell r.cur 80) (T.publicBlock d traces r names isK) w := by
  obtain ⟨T, tables⟩ := tables_of_header store.batch checked h
  exact ⟨T, tables, fun names isK _ gtys => blockTables store.batch checked h tables
    (publicBlock_represents names isK store checked get reader h tables gtys)⟩

end VLean.K.Nested.Header
