import Proof.K.Family.Assembly.Premises

/-! The staged family rule at a sealed block of a checked batch, docs/rules.md
§9.3. Each constructor row satisfies `MutualConstructor` for the decoded
block, so a block of several members satisfies `MutualFamily`. The same row
gives the constructor relations of a block of one member.

The premises that remain are

* the judgments of the batch at three stages: below the first rank in the
  context before the block, up to `ready` with its types, and below the last
  rank with all its entries. These are the hypotheses of an induction on
  ranks, since each bound lies at or below the rank of the seal;
* the annotation map at the constants of the domains that recorded telescopes
  of rank at most `ready` open;
* an injective slot reader, the meaning of the comparisons that earlier
  batches export, and the checks of the key and of the setup. -/

set_option autoImplicit false
namespace VLean.K.Family.Assembly
open Swirl J0 Core Core.Families
open Expressions hiding childDifference
open Seal (Row)
open Member (Support)
open Constructor (Annotated Placed)
open Decoded (block member constructor layout memberLayout)

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {labels : Nat → ConLeche.Name} {r : Frame} {es : List Seal.Entry} {e : Seal.Entry}
  {i j : Nat} {k : Frame} {rest : Seal.Entry → Nat × Frame → MutualConstructorLayout}
  {annotations : Nat → Option Nat} {roles : Roles} {before ΓF ΓR : Context}
  {arena : Nat → Vector F 8} {log : Log} {valid : Entry → Prop} {slot : Digest → Nat}

/-- The member rows of a checked batch are read by the batch's own decoder. -/
theorem support_of_batch (checks : Checks key) (batch : Batch key params pvs heights traces events)
    (replay : ExportCore.SetupReplay arena params log)
    (injective : Function.Injective (Judgment.decoder key params events slot traces).slot) :
    Support key params pvs heights traces events (Judgment.decoder key params events slot traces) :=
  .of_batch checks.members batch
    (Arrays.agrees batch checks.constructor.judgments.levels checks.constructor.judgments.arrays
      (Judgment.decoder key params events slot traces))
    rfl rfl (Nested.View.annotationNegatives_of_replay replay) fun _ same => injective same

/-- What one constructor row states, with the syntax `cl` that agrees with the
row on the minor premise and on the two flags. -/
structure Relation (d : Decoders) (traces : List (Option Trace)) (annotations : Nat → Option Nat)
    (ΓF ΓR : Context) (labels : Nat → ConLeche.Name)
    (rest : Seal.Entry → Nat × Frame → MutualConstructorLayout) (r : Frame) (es : List Seal.Entry)
    (e : Seal.Entry) (k : Frame) (cl : MutualConstructorLayout) : Prop where
  minor : cl.minor = .fvar (cell k.cur 211).val (readExpr d traces (cell k.cur 212))
  recursive : cl.recursive = decide (cell k.cur 160 = 1)
  erasable : cl.erasable = decide (cell k.cur 110 = 1)
  placed : Placed d traces k (constructor d traces labels k) cl
  built : MutualConstructor annotations ΓF ΓR (block d traces labels r es) (layout d traces rest r es)
    (member d traces labels e) (memberLayout d traces rest e).motive (constructor d traces labels k) cl

/-- **One constructor of a sealed block.** The row satisfies the constructor
relation of the family rule for its member. -/
theorem relation_of_row (checks : Checks key) (batch : Batch key params pvs heights traces events)
    (replay : ExportCore.SetupReplay arena params log) (compress : UnitCompressLogged log events)
    (good : ¬Bad log) (prior : ImportsBacked log valid events)
    (sound : ∀ x, valid x → Fields.LevelMeaning log x)
    (injective : Function.Injective (Judgment.decoder key params events slot traces).slot)
    (h : ConstructorRow key params pvs traces events (Judgment.decoder key params events slot traces)
      annotations ΓF ΓR labels rest r es e i k) :
    ∃ cl, Relation (Judgment.decoder key params events slot traces) traces annotations ΓF ΓR labels
      rest r es e k cl := by
  obtain ⟨m, sorts, walked, found, -, -, placed, built⟩ := Constructor.mutual_constructor
    checks.constructor checks.constructor.judgments.levelHashes batch replay compress good prior sound
    (fun _ same => injective same) h.live h.premises h.declares
  rw [h.position, h.member] at found
  obtain rfl := Option.some.inj found
  have type : cell k.cur 212 = cell k.cur 234 := h.live.column (rhs := .cur 234) (by decide)
  refine ⟨_, by rw [type]; rfl, rfl, rfl, placed, ?_⟩
  rw [← h.motive]
  exact (built _ h.shares).2

/-- **One constructor of a block with one member**: the relation of the single
recursive rule, and that of the indexed rule if the row's recursion bit is zero. -/
theorem single_of_row (checks : Checks key) (batch : Batch key params pvs heights traces events)
    (replay : ExportCore.SetupReplay arena params log) (compress : UnitCompressLogged log events)
    (good : ¬Bad log) (prior : ImportsBacked log valid events)
    (sound : ∀ x, valid x → Fields.LevelMeaning log x)
    (injective : Function.Injective (Judgment.decoder key params events slot traces).slot)
    (one : es = [e])
    (h : ConstructorRow key params pvs traces events (Judgment.decoder key params events slot traces)
      annotations ΓF ΓR labels rest r es e i k) :
    let d := Judgment.decoder key params events slot traces
    let L := layout d traces rest r es
    let motive := (memberLayout d traces rest e).motive
    ∃ cl : MutualConstructorLayout, L.motives = [motive] ∧
      cl.minor = .fvar (cell k.cur 211).val (readExpr d traces (cell k.cur 212)) ∧
      cl.recursive = decide (cell k.cur 160 = 1) ∧ cl.erasable = decide (cell k.cur 110 = 1) ∧
      Placed d traces k (constructor d traces labels k) cl ∧
      RecursiveConstructor annotations ΓF ΓR (block d traces labels r es) (member d traces labels e)
        (constructor d traces labels k) L.params L.prefixVars motive cl.minor L.blockLevel cl.erasable
        cl.recursive ∧
      (cl.recursive = false →
        IndexedConstructor annotations ΓF ΓR (block d traces labels r es) (member d traces labels e)
          (constructor d traces labels k) L.params L.prefixVars motive cl.minor L.blockLevel
          cl.erasable) := by
  intro d L motive
  have single : (block d traces labels r es).members = [member d traces labels e] := by
    rw [one]; rfl
  obtain ⟨sorts, walked, motives, -, recursive, placed, built, indexed⟩ :=
    Constructor.single_constructor checks.constructor checks.constructor.judgments.levelHashes batch
      replay compress good prior sound (fun _ same => injective same) h.live single h.premises
      (h.motives.trans (by rw [single]; rfl)) h.declares
  have type : cell k.cur 212 = cell k.cur 234 := h.live.column (rhs := .cur 234) (by decide)
  rw [← h.shares.motives, h.motive] at motives
  rw [← h.shares.params, ← h.shares.prefixVars, ← h.shares.blockLevel, h.motive] at built indexed
  refine ⟨_, motives, by rw [type]; rfl, rfl, rfl, placed, built, fun off => indexed ?_⟩
  rw [recursive, off]
  rfl

/-! ### The constructors of the block -/

/-- **The constructors of a sealed block**, for a block of any size: the
premise that `Decoded.mutual_family_of_constructors` leaves open. -/
theorem constructors_of_block (checks : Checks key)
    (batch : Batch key params pvs heights traces events)
    (replay : ExportCore.SetupReplay arena params log) (compress : UnitCompressLogged log events)
    (good : ¬Bad log) (prior : ImportsBacked log valid events)
    (sound : ∀ x, valid x → Fields.LevelMeaning log x)
    (injective : Function.Injective (Judgment.decoder key params events slot traces).slot)
    (row : Row key params pvs traces events Seal.group j r) :
    let d := Judgment.decoder key params events slot traces
    Seal.Block key params pvs d traces events r es →
    Annotated params traces events d annotations (cell r.cur 74).val →
    Point.Below key params pvs traces events (d.reading traces) ΓF ((cell r.cur 74).val + 1) →
    Point.Below key params pvs traces events (d.reading traces) ΓR (cell r.cur 90).val →
    ∀ e ∈ es, ∀ x ∈ e.ctors, ∃ cl, Relation d traces annotations ΓF ΓR labels rest r es e x.2 cl := by
  intro d sealed annotated formers entries e mem x inside
  obtain ⟨i, at_⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨n, listed⟩ := List.mem_iff_getElem?.mp inside
  exact relation_of_row checks batch replay compress good prior sound injective
    (listed_row checks (support_of_batch checks batch replay injective) injective row sealed at_
      listed annotated formers entries).1

/-- **A sealed block with several members** satisfies the family rule for
mutual blocks. -/
theorem mutual_family (checks : Checks key) (batch : Batch key params pvs heights traces events)
    (replay : ExportCore.SetupReplay arena params log) (compress : UnitCompressLogged log events)
    (good : ¬Bad log) (prior : ImportsBacked log valid events)
    (sound : ∀ x, valid x → Fields.LevelMeaning log x)
    (injective : Function.Injective (Judgment.decoder key params events slot traces).slot)
    (row : Row key params pvs traces events Seal.group j r) (several : 2 ≤ (cell r.cur 23).val) :
    let d := Judgment.decoder key params events slot traces
    Seal.Block key params pvs d traces events r es →
    Annotated params traces events d annotations (cell r.cur 74).val →
    let b := block d traces labels r es
    Point.Below key params pvs traces events (d.reading traces) before (cell r.cur 26).val →
    Point.Below key params pvs traces events (d.reading traces) (withTypes before b roles b.formers)
      ((cell r.cur 74).val + 1) →
    Point.Below key params pvs traces events (d.reading traces) (withTypes before b roles b.entries)
      (cell r.cur 90).val →
    ∃ rest, MutualFamily roles annotations before b (layout d traces rest r es) := by
  intro d sealed annotated b early formers entries
  have sup := support_of_batch checks batch replay injective
  refine Decoded.mutual_family_of_constructors (rest := fun _ x => Constructor.layout d traces x.2 [] [])
    sup checks.seal_ checks.member checks.constructor.tele row sealed several
    (fun e mem => knownDomains sup checks.member sealed annotated mem) early formers entries ?_
  intro e mem x inside
  obtain ⟨cl, h⟩ := constructors_of_block checks batch replay compress good prior sound injective row
    sealed annotated formers entries e mem x inside
  exact ⟨cl, h.minor, h.recursive, h.built⟩

/-- Every active seal of several members decodes to a block that satisfies the
family rule, under any names of its slots. -/
theorem mutual_family_of_seal (checks : Checks key)
    (batch : Batch key params pvs heights traces events)
    (replay : ExportCore.SetupReplay arena params log) (compress : UnitCompressLogged log events)
    (good : ¬Bad log) (prior : ImportsBacked log valid events)
    (sound : ∀ x, valid x → Fields.LevelMeaning log x)
    (injective : Function.Injective (Judgment.decoder key params events slot traces).slot)
    (row : Row key params pvs traces events Seal.group j r) (several : 2 ≤ (cell r.cur 23).val) :
    let d := Judgment.decoder key params events slot traces
    ∃ es, Seal.Block key params pvs d traces events r es ∧
      ∀ {labels : Nat → ConLeche.Name} {annotations : Nat → Option Nat} {roles : Roles}
        {before : Context}, Annotated params traces events d annotations (cell r.cur 74).val →
      let b := block d traces labels r es
      Point.Below key params pvs traces events (d.reading traces) before (cell r.cur 26).val →
      Point.Below key params pvs traces events (d.reading traces)
        (withTypes before b roles b.formers) ((cell r.cur 74).val + 1) →
      Point.Below key params pvs traces events (d.reading traces)
        (withTypes before b roles b.entries) (cell r.cur 90).val →
      ∃ rest, MutualFamily roles annotations before b (layout d traces rest r es) := by
  intro d
  have sup := support_of_batch checks batch replay injective
  obtain ⟨es, sealed⟩ := Seal.block_of_seal sup.tele.store checks.seal_ sup.tele.gets sup.levelRows
    sup.levels row
  exact ⟨es, sealed, fun annotated => mutual_family checks batch replay compress good prior sound
    injective row several sealed annotated⟩

end VLean.K.Family.Assembly

#print axioms VLean.K.Family.Assembly.keyed
#print axioms VLean.K.Family.Assembly.countsUniverses
#print axioms VLean.K.Family.Assembly.countsIndices
#print axioms VLean.K.Family.Assembly.knownDomains
#print axioms VLean.K.Family.Assembly.premises_of_row
#print axioms VLean.K.Family.Assembly.constructor_row
#print axioms VLean.K.Family.Assembly.listed_row
#print axioms VLean.K.Family.Assembly.relation_of_row
#print axioms VLean.K.Family.Assembly.single_of_row
#print axioms VLean.K.Family.Assembly.constructors_of_block
#print axioms VLean.K.Family.Assembly.mutual_family
#print axioms VLean.K.Family.Assembly.mutual_family_of_seal
