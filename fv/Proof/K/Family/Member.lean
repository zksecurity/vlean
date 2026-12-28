import Proof.K.Family.Member.Recursor

/-! A member of a staged block, docs/rules.md §9.3. A selected row of
`adm-family` gives the premises `former`, `recursor` and `notK` of
`MutualMemberCheck`, and the opening and the recursor shape of the
single-member rules.

The premises that remain say what the decoded block holds. The row's block
columns are the block's data (`ReadsBlockData`) and its member columns the
member's (`ReadsMemberData`), and the seal orders the motives and the minor
premises after the parameters (`ReadsLayout`). The constructors' premises
stay premises here. The judgments of rank at most `ready` are read in the
context with the types of the block, and those below the last rank in the
context with all its entries. As for every telescope, the annotation map must
agree with the committed addresses at the constants of the opened domains. -/

set_option autoImplicit false
namespace VLean.K.Family.Member
open Swirl J0 Core Core.Families
open Expressions hiding childDifference
open Judgment.Normal (Active provider_of_request)
open CoreSoundness.Locality (Kept)
open Nested.Occur (SlotTests)

/-- The checks of the exported key that this interpretation relies on. -/
structure Checks (key : OracleCircuit) : Prop where
  rows : checkInventory key = true
  tele : Tele.checkInventory key = true
  helpers : Direct.checkHelpers key = true
  apps : Judgment.Grouped.checkApps key = true
  levelParams : Nested.HeaderRest.checkLevelParams key = true
  judgments : Judgment.Inventory key

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events out : List Event}
  {d : Decoders} {r : Frame} {a : Air} {annotations : Nat → Option Nat} {Γ before : Context}
  {roles : Roles} {b : Block} {m : Families.Member}

/-- The stores and helper buses are interpreted from the batch itself. -/
theorem Support.of_batch (checks : Checks key) (batch : Batch key params pvs heights traces events)
    (agrees : d.Agrees traces events) (level : d.readLevel = Levels.read traces)
    (levels : d.readLevels = Arrays.readLevels traces) (signed : Tele.SignedPins params)
    (tests : SlotTests params events d) : Support key params pvs heights traces events d := by
  have inv := checks.judgments
  have store : Judgment.Application.Store key params pvs heights traces events d :=
    ⟨batch, inv.expressions, inv.arrays, agrees⟩
  have teleChecks : Tele.Checks key := .of_judgments inv checks.tele
  have maxes : LevelNorm.Maxes traces events :=
    fun sent => LevelMax.readsLMaxS (d := Arrays.withLevels d traces) batch inv.levels inv.levelMax rfl sent
  have imaxes : LevelNorm.IMaxes traces events :=
    LevelMax.readsLIMaxS_withLevels batch inv.levels inv.levelMax d
  exact {
    tele := .of_batch teleChecks batch agrees signed tests
    telescope := teleChecks.parts.1
    level := level
    levels := levels
    levelRows := inv.levels
    concat := Judgment.Stuck.readsConcat store inv.concat
    apps := Judgment.Grouped.readsApps store checks.apps
    shift := Judgment.Projection.readsLInst store (Bool.and_eq_true_iff.mp inv.projection).2 inv.levels
      level (fun i => by rw [level, levels]; rfl)
    norm := fun sent => by
      rw [level]
      exact LevelNorm.levelNorms batch inv.levels inv.arrays inv.get inv.norm maxes imaxes sent
    consecutive := fun {us start} sent => by
      have range := Nested.HeaderRest.levelParams_of_request batch inv.arrays inv.levels
        checks.levelParams sent
      rw [levels]
      simpa only [universes, Nested.HeaderRest.levelRange, Nat.add_comm] using range
    locals := Direct.localsAfter_of_request store checks.helpers
    close := closePi_of_request store (Bool.and_eq_true_iff.mp checks.rows).2
      (Abstraction.readsAbs store inv.abs) }

/-- The support of a checked batch. The setup transcript supplies the negated
annotation addresses. -/
theorem Support.of_checked_batch {p : Equiv.Perm EndToEnd.Block} {seen : Finset EndToEnd.Block}
    {witness : EndToEnd.Witness} {imports exports : EndToEnd.Digest} {trace : Trace}
    {arena : Nat → Vector F 8} {log : Log} (keyChecks : KeyChecks key)
    (stores : Stores.checkInventory key = true) (checks : Checks key)
    (batch : CheckedBatch key params p seen witness imports exports events trace)
    (replay : ExportCore.SetupReplay arena params log) (agrees : d.Agrees witness.traces events)
    (level : d.readLevel = Levels.read witness.traces)
    (levels : d.readLevels = Arrays.readLevels witness.traces) (tests : SlotTests params events d) :
    Support key params witness.publicValues witness.heights witness.traces events d :=
  .of_batch checks (batch.expressionBatch keyChecks stores) agrees level levels
    (Nested.View.annotationNegatives_of_replay replay) tests

/-! ### The selected row -/

/-- A row of AIR 212 whose first selector is set is a member row. -/
theorem active_of_row (checked : checkInventory key = true) (airAt : key.circuit.airs[212]? = some a)
    (bounds : Range.LookupBounds events) (accepted : row a params r = some out)
    (included : ∀ e ∈ out, e ∈ events) (live : cell r.cur 0 = 1) : Active params events member r := by
  have listed := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).1
  have layout := List.all_eq_true.mp (Bool.and_eq_true_iff.mp listed).2 member (List.mem_singleton_self _)
  have shape : member.matches a = true := by
    simpa only [show member.air = 212 from rfl, airAt, Option.any_some] using layout
  exact ⟨live, fun mem => (row_total accepted).1 _ (LevelNorm.Member.zero_mem shape mem),
    fun mem => included _ (L.row_emit accepted (LevelNorm.Member.read_mem shape mem)),
    fun mem gate => (Range.split_of_row bounds accepted included
      (LevelNorm.Member.split_mem shape mem) gate).2⟩

/-- A request for the target of a recursive field is answered by a member row. -/
theorem active_of_target (checked : checkInventory key = true)
    (batch : Batch key params pvs heights traces events) {message : List F}
    (sent : ((74, message), (1 : F)) ∈ events) :
    ∃ r, Active params events member r ∧ member.message.map (total params r) = message := by
  obtain ⟨m, among, r, live, eq⟩ := provider_of_request batch
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).1 (by decide : 74 ≠ 2) sent
  rw [List.mem_singleton] at among
  subst among
  exact ⟨r, live, eq⟩

/-- A constructor's request for its member's context is answered by a member row. -/
theorem active_of_context (checked : checkInventory key = true)
    (batch : Batch key params pvs heights traces events) {message : List F}
    (sent : ((70, message), (1 : F)) ∈ events) :
    ∃ r, Active params events member r ∧ memberContext.message.map (total params r) = message := by
  obtain ⟨m, among, r, live, eq⟩ := provider_of_request batch
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).2 (by decide : 70 ≠ 2) sent
  rw [List.mem_singleton] at among
  subst among
  exact ⟨r, ⟨live.live, live.zero, live.send, live.bound⟩, eq⟩

/-! ### Several members -/

/-- The chosen syntax `L` of the block agrees with the row's block columns,
and the seal has ordered its motives and minor premises. -/
structure ReadsLayout (d : Decoders) (traces : List (Option Trace)) (r : Frame) (L : MutualLayout) :
    Prop where
  params : L.params = Arrays.readArray d traces (cell r.cur 219)
  blockLevel : L.blockLevel = d.readLevel (cell r.cur 117)
  prefixVars : L.prefixVars = Arrays.readArray d traces (cell r.cur 226)
  order : PrefixOrder L.params L.motives L.minors

section Row

variable (sup : Support key params pvs heights traces events d) (live : Active params events member r)
include sup live

/-- The judgments of rank at most `ready`, read with the types of the block. -/
abbrev FormerBelow (key : OracleCircuit) (params : Array F) (pvs : List (Array F))
    (traces : List (Option Trace)) (events : List Event) (d : Decoders) (roles : Roles)
    (before : Context) (b : Block) (r : Frame) : Prop :=
  Point.Below key params pvs traces events (d.reading traces) (withTypes before b roles b.formers)
    ((cell r.cur 257).val + 1)

/-- The judgments below the block's last rank, read with all its entries. -/
abbrev RecursorBelow (key : OracleCircuit) (params : Array F) (pvs : List (Array F))
    (traces : List (Option Trace)) (events : List Event) (d : Decoders) (roles : Roles)
    (before : Context) (b : Block) (r : Frame) : Prop :=
  Point.Below key params pvs traces events (d.reading traces) (withTypes before b roles b.entries)
    (cell r.cur 372).val

/-- The annotation map agrees with the committed addresses at the constants
of the domains that the member opens itself. -/
abbrev KnownDomains (params : Array F) (traces : List (Option Trace)) (events : List Event)
    (d : Decoders) (annotations : Nat → Option Nat) (r : Frame) : Prop :=
  ∀ A ∈ (Arrays.readArray d traces (cell r.cur 69)).drop
    (sharedCount (cell r.cur 89).val (Arrays.readArray d traces (cell r.cur 219)).length),
    Kept (Tele.Known params traces events d annotations) A

/-- The recursor premises of the row over the chosen syntax of the block. -/
theorem layout_shape {L : MutualLayout} (block : ReadsBlockData d traces r b)
    (own : ReadsMemberData d traces r b m) (shared : ReadsLayout d traces r L)
    (ctors : List MutualConstructorLayout)
    (below : Point.Below key params pvs traces events (d.reading traces) Γ (cell r.cur 372).val) :
    IndexedRecursorShape Γ b m L.prefixVars (layout d traces r ctors).indices
      (layout d traces r ctors).motive
      (.fvar (layout d traces r ctors).majorDepth
        (apps (recursiveFamily b m) (L.params ++ (layout d traces r ctors).indices)))
      (apps (recursiveFamily b m) (L.params ++ (layout d traces r ctors).indices))
      (layout d traces r ctors).motiveType := by
  have ordered := shared.order.ordered (shared.params ▸ params_ordered sup live)
  change LocalsAfter L.prefixVars 0 at ordered
  rw [shared.prefixVars] at ordered
  rw [shared.prefixVars, shared.params]
  exact recursor_shape sup live block own ctors ordered below

/-- `adm-family` for a block with several members: the member's checks, given
those of its constructors. -/
theorem member_check {L : MutualLayout} (block : ReadsBlockData d traces r b)
    (own : ReadsMemberData d traces r b m) (shared : ReadsLayout d traces r L)
    (several : 2 ≤ b.members.length) {ctors : List MutualConstructorLayout}
    (count : ctors.length = m.ctors.length)
    (constructors : ∀ (j : Nat) c cl, m.ctors[j]? = some c → ctors[j]? = some cl →
      MutualConstructor annotations (withTypes before b roles b.formers)
        (withTypes before b roles b.entries) b L m (layout d traces r ctors).motive c cl)
    (known : KnownDomains params traces events d annotations r)
    (formers : FormerBelow key params pvs traces events d roles before b r)
    (entries : RecursorBelow key params pvs traces events d roles before b r) :
    MutualMemberCheck annotations (withTypes before b roles b.formers)
      (withTypes before b roles b.entries) b L (cell r.cur 89).val m (layout d traces r ctors) where
  former := by
    rw [shared.params, shared.blockLevel]
    exact former_opening sup live block own ctors formers known
  ctorCount := count
  ctors := constructors
  recursor := layout_shape sup live block own shared ctors entries
  notK := not_k sup live block own several

/-! ### One member -/

/-- `adm-family` for a block with one member: the opening and the recursor
shape that `IndexedMember` and `RecursiveMember` share. The row itself puts
the motive above the parameters, and the seal the minor premises above both. -/
theorem single_member {minors : List VLean.Expr} (block : ReadsBlockData d traces r b)
    (own : ReadsMemberData d traces r b m) (single : b.members = [m])
    (prefixVars : Arrays.readArray d traces (cell r.cur 226) =
      Arrays.readArray d traces (cell r.cur 219) ++ readExpr d traces (cell r.cur 166) :: minors)
    (order : LocalsAfter minors (arrayFvb (Arrays.readArray d traces (cell r.cur 219) ++
      [readExpr d traces (cell r.cur 166)])))
    (known : KnownDomains params traces events d annotations r)
    (formers : FormerBelow key params pvs traces events d roles before b r)
    (entries : RecursorBelow key params pvs traces events d roles before b r) :
    ∃ (result blockLevel : Level) (paramList indices paramDomains indexDomains : List VLean.Expr)
      (motiveDepth majorDepth : Nat) (shifted terminal motiveType : VLean.Expr),
      let majorType := apps (recursiveFamily b m) (paramList ++ indices)
      let motive := VLean.Expr.fvar motiveDepth motiveType
      paramList = Arrays.readArray d traces (cell r.cur 219) ∧
      motive = readExpr d traces (cell r.cur 166) ∧
      blockLevel = d.readLevel (cell r.cur 117) ∧
      IndexedFormerOpening annotations (withTypes before b roles b.formers) b m paramList indices
        paramDomains indexDomains shifted terminal result blockLevel ∧
      IndexedRecursorShape (withTypes before b roles b.entries) b m (paramList ++ motive :: minors)
        indices motive (.fvar majorDepth majorType) majorType motiveType := by
  have first : (cell r.cur 89).val = 0 := by
    have position := (List.getElem?_eq_some_iff.mp own.position).1
    rw [single, List.length_singleton] at position
    omega
  have opening := former_opening sup live block own [] formers known
  rw [first] at opening
  have motiveEq : (layout d traces r []).motive = readExpr d traces (cell r.cur 166) :=
    (motive_read sup live).symm
  have ordered : LocalsAfter (Arrays.readArray d traces (cell r.cur 226)) 0 := by
    rw [prefixVars, ← List.singleton_append, ← List.append_assoc]
    exact PrefixOrder.ordered ⟨motive_above sup live, order⟩ (params_ordered sup live)
  have shape := recursor_shape sup live block own [] ordered entries
  rw [prefixVars, ← motiveEq] at shape
  exact ⟨_, _, _, _, _, _, (layout d traces r []).motiveDepth, _, _, _, _, rfl, motiveEq, rfl,
    indexed_opening opening, shape⟩

/-- The premises on the decoded data hold for a block that the row determines:
every row of a block with one member describes a block and its member, with
any constructors and flag of the block. -/
theorem decoded_single (one : cell r.cur 26 = 1) (names : Nat → ConLeche.Name) (ctors : List Constructor)
    (recursive : Bool) : ∃ b m, b.members = [m] ∧ m.ctors = ctors ∧ b.recursive = recursive ∧
      ReadsBlockData d traces r b ∧ ReadsMemberData d traces r b m := by
  have store := sup.tele.store
  have length := (live.arrayLength store (start := 22) (by decide)).1
  simp only [Nat.reduceAdd, one] at length
  obtain ⟨entry, single⟩ := List.length_eq_one_iff.mp length
  have get := Tele.getElem?_of_get (Arrays.get store.batch store.arrays sup.tele.gets
    (live.request (bus := 8) (message := [.cur 22, .cur 89, .cur 101]) (by decide))
      (readExpr d traces))
  change (Arrays.readArray d traces (cell r.cur 22))[(cell r.cur 89).val]? =
    some (readExpr d traces (cell r.cur 101)) at get
  rw [single] at get
  have position : (cell r.cur 89).val = 0 := by
    have := (List.getElem?_eq_some_iff.mp get).1
    rw [List.length_singleton] at this
    omega
  rw [position] at get
  have constant := Judgment.Normal.const_read store (live.expr (start := 101) (by decide))
    (live.column (rhs := .lit 3) (by decide))
  have empty : d.readLevels (cell r.cur 104) = [] := by
    have view := Arrays.view (b := .level) store.batch store.arrays
      (live.request (bus := 6) (message := [.cur 104, .cur 377, .cur 378, .cur 379, .cur 380, .cur 381])
        (by decide))
    have zero : cell r.cur 380 = 0 := live.poly (e := .cur 380) (by decide)
    rw [sup.levels, ← List.length_eq_zero_iff]
    simpa [Arrays.readLevels, total, zero] using view.length
  simp only [Nat.reduceAdd, empty] at constant
  let m : Families.Member :=
    ⟨⟨d.slot (cell r.cur 103), names 0, readExpr d traces (cell r.cur 32)⟩,
      (Arrays.readArray d traces (cell r.cur 110)).length, ctors,
      ⟨d.slot (cell r.cur 233), names 1, readExpr d traces (cell r.cur 236)⟩,
      decide (cell r.cur 86 = 1)⟩
  refine ⟨⟨(d.readLevels (cell r.cur 348)).length, (Arrays.readArray d traces (cell r.cur 219)).length,
    [m], recursive, decide (cell r.cur 124 = 1)⟩, m, rfl, rfl, rfl, ⟨?_, rfl, rfl, rfl⟩,
    ⟨by rw [position]; rfl, rfl, rfl, rfl, rfl⟩⟩
  simp only [List.getElem?_cons_zero, Option.some.injEq] at get
  rw [Tele.ReadsBlock, single, get, constant]
  rfl

end Row

end VLean.K.Family.Member

#print axioms VLean.K.Family.Member.Support.of_checked_batch
#print axioms VLean.K.Family.Member.active_of_row
#print axioms VLean.K.Family.Member.active_of_target
#print axioms VLean.K.Family.Member.active_of_context
#print axioms VLean.K.Family.Member.former_opening
#print axioms VLean.K.Family.Member.recursor_shape
#print axioms VLean.K.Family.Member.not_k
#print axioms VLean.K.Family.Member.member_check
#print axioms VLean.K.Family.Member.single_member
#print axioms VLean.K.Family.Member.decoded_single
