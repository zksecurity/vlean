import Proof.K.Family.Decoded
import Proof.K.Family.Constructor

/-! The constructors of a sealed block with one member. `Constructs` is the
conclusion of `Constructor.single_constructor` at one row that the block lists,
for the constructor that the row declares. The row's context is the context of
the member, so the relations hold at the parameters, the prefix, the motive and
the level of the seal, at the row's own minor premise and with its two bits. -/

set_option autoImplicit false
namespace VLean.K.Family.Singleton
open Swirl Core Core.Families
open Expressions hiding childDifference
open Judgment.Normal (Active)
open Seal (Row valuesAt ctorContext familyContext)
open Member (Support)
open Decoded (block member constructor)

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {labels : Nat → ConLeche.Name} {r : Frame} {e : Seal.Entry} {k : Nat × Frame}
  {i j : Nat} {annotations : Nat → Option Nat} {ΓF ΓR : Context}

/-- What the row `k` says about the constructor `ctor` of a block `b` whose
only member is `m`. -/
def Constructs (d : Decoders) (traces : List (Option Trace)) (annotations : Nat → Option Nat)
    (ΓF ΓR : Context) (b : Block) (m : Families.Member) (k : Frame) (ctor : Constructor) : Prop :=
  ∃ sorts walked,
    let cl := Constructor.layout d traces k sorts walked
    let motive := readExpr d traces (cell k.cur 250)
    Arrays.readArray d traces (cell k.cur 259) = [motive] ∧
    cell k.cur 110 = Fields.flag cl.erasable ∧ cell k.cur 160 = Nested.Occur.bit cl.recursive ∧
    Constructor.Placed d traces k ctor cl ∧
    RecursiveConstructor annotations ΓF ΓR b m ctor (Arrays.readArray d traces (cell k.cur 279))
      (Arrays.readArray d traces (cell k.cur 286)) motive cl.minor
      (d.readLevel (cell k.cur 199)) cl.erasable cl.recursive ∧
    (cell k.cur 160 = 0 →
      IndexedConstructor annotations ΓF ΓR b m ctor (Arrays.readArray d traces (cell k.cur 279))
        (Arrays.readArray d traces (cell k.cur 286)) motive cl.minor
        (d.readLevel (cell k.cur 199)) cl.erasable)

/-! ### The block with one row -/

/-- A seal with the member count one has one member row. -/
theorem single_entry {es : List Seal.Entry} (sealed : Seal.Block key params pvs d traces events r es)
    (one : cell r.cur 23 = 1) : ∃ e, es = [e] :=
  List.length_eq_one_iff.mp (by rw [sealed.flags.size, one]; rfl)

/-- The columns of the block's context in the seal `r` and in a constructor
row `k`, and the motive, which is a column of the member's row. -/
structure Shared (r m k : Frame) : Prop where
  params : cell k.cur 279 = cell r.cur 53
  prefixVars : cell k.cur 286 = cell r.cur 60
  motives : cell k.cur 259 = cell r.cur 46
  motive : cell k.cur 250 = cell m.cur 166
  level : cell k.cur 199 = cell r.cur 29

theorem shared_at {es : List Seal.Entry} (sealed : Seal.Block key params pvs d traces events r es)
    (at_ : es[i]? = some e) (inside : k ∈ e.ctors) : Shared r e.row.2 k.2 := by
  obtain ⟨n, at'⟩ := List.mem_iff_getElem?.mp inside
  have same := ((sealed.rows.constructors e (List.mem_of_getElem? at_)).row at').2.2
  have outer := Decoded.shared_at sealed.rows at_
  have column (n : Nat) := congrArg (fun l : List F => l[n]?) same
  exact ⟨(Option.some.inj (column 2)).trans outer.params,
    (Option.some.inj (column 4)).trans outer.prefixVars,
    (Option.some.inj (column 5)).trans outer.motives, Option.some.inj (column 14),
    (Option.some.inj (column 17)).trans outer.level⟩

/-- The motives array of a block with one member holds the member's motive. -/
theorem motives_single (sealed : Seal.Block key params pvs d traces events r [e]) :
    Arrays.readArray d traces (cell r.cur 46) = [readExpr d traces (cell e.row.2.cur 166)] := by
  rw [Arrays.readArray, show Arrays.Kind.expr.read traces (cell r.cur 46) = _ from sealed.lists.motives]
  rfl

/-- The minor premises of a member, read from the rows of its constructors. -/
noncomputable def minors (d : Decoders) (traces : List (Option Trace)) (e : Seal.Entry) :
    List VLean.Expr :=
  e.ctors.map fun k => readExpr d traces (cell k.2.cur 209)

theorem minors_single (sealed : Seal.Block key params pvs d traces events r [e]) :
    Arrays.readArray d traces (cell r.cur 39) = minors d traces e := by
  rw [Arrays.readArray, show Arrays.Kind.expr.read traces (cell r.cur 39) = _ from sealed.lists.minors]
  simp [minors]

/-- The prefix is the parameters, the motive and the minor premises. -/
theorem prefix_single (sup : Support key params pvs heights traces events d)
    (row : Row key params pvs traces events Seal.group j r)
    (sealed : Seal.Block key params pvs d traces events r [e]) :
    Arrays.readArray d traces (cell r.cur 60) = Arrays.readArray d traces (cell r.cur 53) ++
      readExpr d traces (cell e.row.2.cur 166) :: minors d traces e := by
  rw [Decoded.prefix_read sup row, motives_single sealed, minors_single sealed, List.append_assoc]
  rfl

/-! ### The relations at the columns of the block -/

/-- The minor premise that the relations name is the row's entry 209, because
both stand at one position of the array of minor premises. -/
theorem minor_eq (sup : Support key params pvs heights traces events d) {n : Nat}
    (row : Row key params pvs traces events Seal.ctor n k.2) {ctor : Constructor}
    {cl : MutualConstructorLayout} (placed : Constructor.Placed d traces k.2 ctor cl) :
    cl.minor = readExpr d traces (cell k.2.cur 209) := by
  have read := (Seal.ctor_reads sup.tele.store sup.tele.gets sup.levels row).minor_at
  have at_ := placed.minor
  rw [Arrays.readArray, List.getElem?_map] at at_
  exact Option.some.inj (at_.symm.trans (congrArg (Option.map (readExpr d traces)) read))

section Relations
variable (sup : Support key params pvs heights traces events d)
  (sealed : Seal.Block key params pvs d traces events r [e]) (inside : k ∈ e.ctors)
  {b : Block} {m : Families.Member} {ctor : Constructor}
include sup sealed inside

/-- The recursive relation, with the two bits of the row. -/
theorem Constructs.recursive (h : Constructs d traces annotations ΓF ΓR b m k.2 ctor) :
    RecursiveConstructor annotations ΓF ΓR b m ctor (Arrays.readArray d traces (cell r.cur 53))
      (Arrays.readArray d traces (cell r.cur 60)) (readExpr d traces (cell e.row.2.cur 166))
      (readExpr d traces (cell k.2.cur 209)) (d.readLevel (cell r.cur 29))
      (decide (cell k.2.cur 110 = 1)) (decide (cell k.2.cur 160 = 1)) := by
  obtain ⟨n, at_⟩ := List.mem_iff_getElem?.mp inside
  have row := ((sealed.rows.constructors e (List.mem_singleton_self e)).row at_).1
  have same := shared_at sealed (i := 0) rfl inside
  obtain ⟨sorts, walked, _, _, _, placed, built, _⟩ := h
  rw [minor_eq sup row placed, same.params, same.prefixVars, same.motive, same.level] at built
  exact built

/-- The relation without recursive fields, for a row whose recursive bit is not
set. -/
theorem Constructs.indexed (h : Constructs d traces annotations ΓF ΓR b m k.2 ctor)
    (off : ¬ Seal.Recursive k.2) :
    IndexedConstructor annotations ΓF ΓR b m ctor (Arrays.readArray d traces (cell r.cur 53))
      (Arrays.readArray d traces (cell r.cur 60)) (readExpr d traces (cell e.row.2.cur 166))
      (readExpr d traces (cell k.2.cur 209)) (d.readLevel (cell r.cur 29))
      (decide (cell k.2.cur 110 = 1)) := by
  obtain ⟨n, at_⟩ := List.mem_iff_getElem?.mp inside
  have row := ((sealed.rows.constructors e (List.mem_singleton_self e)).row at_).1
  have same := shared_at sealed (i := 0) rfl inside
  obtain ⟨sorts, walked, _, _, bit, placed, _, built⟩ := h
  have clear : (Constructor.layout d traces k.2 sorts walked).recursive = false := decide_eq_false off
  rw [clear] at bit
  have built := built bit
  rw [minor_eq sup row placed, same.params, same.prefixVars, same.motive, same.level] at built
  exact built

end Relations

/-! ### The conclusion of the constructor rule -/

/-- A listed constructor row is an active row of the constructor rule, whose
inventory lists other constraints and requests of the same selector. -/
theorem ctor_active (checked : Constructor.checkInventory key = true)
    (batch : Batch key params pvs heights traces events) {n : Nat} {k : Frame}
    (row : Row key params pvs traces events Seal.ctor n k) :
    Active params events Constructor.ctorRow k := by
  obtain ⟨a, at_⟩ := row.place
  obtain ⟨out, accepted, included⟩ := at_.checked batch.evaluation
  have airAt : key.circuit.airs[212]? = some a := at_.1
  have shape : Constructor.ctorRow.matches a = true := by
    simpa only [airAt, Option.any_some] using (Bool.and_eq_true_iff.mp checked).1
  exact ⟨row.active.live, fun mem => (row_total accepted).1 _ (LevelNorm.Member.zero_mem shape mem),
    fun mem => included _ (L.row_emit accepted (LevelNorm.Member.read_mem shape mem)),
    fun mem gate => (Range.split_of_row batch.bounds accepted included
      (LevelNorm.Member.split_mem shape mem) gate).2⟩

/-- `Constructor.single_constructor` gives `Constructs` at every constructor
row of a sealed block with one member. -/
theorem constructs_of_batch {arena : Nat → Vector F 8} {log : J0.Log} {valid : Entry → Prop}
    {slot : J0.Digest → Nat} (checks : Constructor.Checks key)
    (hashes : LevelHash.checkInventory key = true)
    (batch : Batch key params pvs heights traces events)
    (replay : ExportCore.SetupReplay arena params log) (compress : UnitCompressLogged log events)
    (good : ¬J0.Bad log) (prior : ImportsBacked log valid events)
    (sound : ∀ e, valid e → Fields.LevelMeaning log e)
    (tests : Nested.Occur.SlotTests params events (Judgment.decoder key params events slot traces))
    (sealed : Seal.Block key params pvs (Judgment.decoder key params events slot traces) traces events
      r [e]) (inside : k ∈ e.ctors) :
    let d := Judgment.decoder key params events slot traces
    let b := block d traces labels r [e]
    Constructor.Premises key params pvs traces events d annotations ΓF ΓR b k.2 →
    Constructs d traces annotations ΓF ΓR b (member d traces labels e) k.2
      (constructor d traces labels k.2) := by
  intro d b premises
  obtain ⟨n, at_⟩ := List.mem_iff_getElem?.mp inside
  have row := ((sealed.rows.constructors e (List.mem_singleton_self e)).row at_).1
  refine Constructor.single_constructor checks hashes batch replay compress good prior sound tests
    (ctor_active checks.rows batch row) rfl premises ?_ ⟨rfl, rfl, rfl, rfl⟩
  rw [(shared_at sealed (i := 0) rfl inside).motives, motives_single sealed]
  rfl

end VLean.K.Family.Singleton
