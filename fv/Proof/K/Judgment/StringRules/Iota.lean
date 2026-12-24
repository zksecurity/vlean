import Proof.K.Judgment.StringRules.Expansion
import Proof.K.Judgment.StringRules.Apps
import Proof.K.Judgment.StringRules.Former
import Proof.K.Judgment.Projection.Stores

/-! The Red register 251 of AIR 233, `red-iota-string`: a recursor applied
to a major premise that is, or reduces to, a string literal. The literal
expands, the expansion is or reduces to a constructor application, and the
recursor fires on it with the rule of that constructor.

The row reads its spines, splits, applications, level instance and type
tail through requests that this directory or `Proof/K` interprets. Its
declaration reads are the premise `ReadsRules` below. The meaning of its
certificate requests is `ReadsCertificate`, which `Certificate.lean` proves
from the rows of their providers. -/

set_option autoImplicit false
namespace VLean.K.Judgment.StringRules
open Swirl Core Expressions JudgmentRouting
open Core.Families (Context Reduces)
open Application (Store)
open LevelNorm (Member Split on eq need natural)
open Normal (Active record)
open Stuck (gated child complement boolPoly OptionalRed)
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

/-- A compression request for the step from `state` to `next` over `block`.
The request carries the difference of the two states, the form that
`UnitCompressLogged` reads. -/
def Absorbs (events : List Event) (state block next : List F) : Prop :=
  ((2, state ++ block ++ List.zipWith (· - ·) next state), (1 : F)) ∈ events

/-- Unit declaration reads of the recursor rows that no module of `Proof/K`
interprets. Each field is about requests that are actually in the batch.

A slot record alone says nothing about the context, since its slot can
belong to a declaration that has yet to be admitted. So the two slot reads
are stated at a slot whose constructor or recursor data is read as well.

* `ctorKind`: a slot record with tag 5 belongs to a constructor, at a slot
  with a CtorData request. `Stuck.ReadsDeclarations.kind` reads the tags 6,
  9 and 10.
* `universes`: the field after the tag of a slot record is the universe
  count, at a slot with a RecData request. `RedProj.ReadsUniverseCount`
  reads the same field at a slot with an IndData request.
* `exprPublic`: an ExprPrivate request with flag zero.
* `ctorOf`: a CtorOf request at any ordinal. `Stuck.ReadsDeclarations.ctorOf`
  reads the requests at ordinal zero.
* `recItem`: a RecItem request for the rule hash that absorbs the tag
  `REC_RULE` (71) with the field count, then the address of the constructor,
  then the hash of the right-hand side. -/
structure ReadsRules (Γ : Context) (d : Decoders) (traces : List (Option Trace))
    (events : List Event) : Prop where
  ctorKind : ∀ {i np nf rank : F} {tail : List F}, ((7, i :: 5 :: tail), (1 : F)) ∈ events →
    ((85, [i, np, nf, rank]), (1 : F)) ∈ events → Γ.1.kind (d.slot i) = .ctorSlot
  universes : ∀ {i kind u : F} {tail fields : List F},
    ((7, i :: kind :: u :: tail), (1 : F)) ∈ events → ((81, i :: fields), (1 : F)) ∈ events →
    Γ.2.universeCount (d.slot i) = u.val
  exprPublic : ∀ {e : F}, ((128, [e, 0]), (1 : F)) ∈ events →
    Γ.2.exprPrivate (readExpr d traces e) = false
  ctorOf : ∀ {i ind j : F}, ((86, [i, ind, j]), (1 : F)) ∈ events →
    Γ.2.ctorOf (d.slot i) (d.slot ind) j.val
  recItem : ∀ {recursor item ctor rhs nf : F} {address digest seed state rule : List F},
    address.length = 8 → digest.length = 8 → seed.length = 8 → state.length = 8 →
    rule.length = 8 →
    ((28, ctor :: address), (1 : F)) ∈ events → ((29, rhs :: digest), (1 : F)) ∈ events →
    ((2, List.replicate 8 0 ++ (71 :: nf :: List.replicate 6 0) ++ seed), (1 : F)) ∈ events →
    Absorbs events seed address state → Absorbs events state digest rule →
    ((82, recursor :: item :: rule), (1 : F)) ∈ events →
    Γ.2.recItem (d.slot recursor) item.val nf.val (d.slot ctor) (readExpr d traces rhs)

/-- What the provider of an IotaCertificate request checks about its first
ten cells, `Rule::iota_certificate` of
`crates/vlean-circuit/src/rule/constructor.rs`: the recursor slot, its
universe arguments, the arguments before the major, the constructor slot,
the family slot, the constructor's universe arguments, its parameters, all
its arguments, the indices and the rank of the constructor's ConstType
premise. These are the clauses of `Core.Recursive.IotaCertificate` that the
certificate row checks. The recursor's type is the type field of its slot
record. -/
def Certified (Γ : Context) (d : Decoders) (traces : List (Option Trace)) (events : List Event)
    (recursor us before ctor family ctorLevels ctorPrefix ctorArgs indices q : F) : Prop :=
  ∃ (recTy : F) (recInstance dom body ct ctorInstance residual head : VLean.Expr)
    (vs : List Level) (ps is residualParams residualIndices : List VLean.Expr),
    (∃ (kind u : F) (tail : List F),
      ((7, recursor :: kind :: u :: recTy :: tail), (1 : F)) ∈ events) ∧
    LInst (readExpr d traces recTy) (d.readLevels us) recInstance ∧
    Recursive.PeelArgs (fun _ _ => True) recInstance (Arrays.readArray d traces before)
      (.pi dom body) ∧
    Spine dom (.const (d.slot family) vs) (ps ++ is) ∧
    ps.length = (Arrays.readArray d traces ctorPrefix).length ∧
    (d.readLevels ctorLevels = vs ∨ LevelEqArray (d.readLevels ctorLevels) vs) ∧
    Recursive.ParameterPairs (fun x y => ∃ mode, DefEq Γ.1 Γ.2 x y mode)
      (Arrays.readArray d traces ctorPrefix) ps ∧
    Γ.1.constType (d.slot ctor) vs.length ct q.val ∧ LInst ct vs ctorInstance ∧
    Recursive.PeelArgs (fun x a => ∃ t, Check Γ.1 Γ.2 x t ∧
      (t ≠ a → ∃ mode, DefEq Γ.1 Γ.2 t a mode)) ctorInstance
      (Arrays.readArray d traces ctorArgs) residual ∧
    (Arrays.readArray d traces indices ≠ [] →
      Spine residual head (residualParams ++ residualIndices) ∧
      residualParams.length = (Arrays.readArray d traces ctorPrefix).length ∧
      Recursive.ParameterPairs (fun x y => ∃ mode, DefEq Γ.1 Γ.2 x y mode) residualIndices
        (Arrays.readArray d traces indices))

/-- The meaning of the IotaCertificate requests, bus 160: a request has a
28-bit rank, and one below the limit means `Certified` once the judgments
below its own rank are interpreted. This is the shape of
`Constants.ReadsConstType`, and it assumes no judgment. `readsCertificate`
of `Certificate.lean` proves it from the rows of AIRs 190 and 191, the
providers of the bus. -/
def ReadsCertificate (key : OracleCircuit) (params : Array F) (pvs : List (Array F))
    (traces : List (Option Trace)) (events : List Event) (d : Decoders) (Γ : Context)
    (limit : Nat) : Prop :=
  ∀ {recursor us before ctor family ctorLevels ctorPrefix ctorArgs indices q rank : F},
    ((160, [recursor, us, before, ctor, family, ctorLevels, ctorPrefix, ctorArgs, indices, q,
      rank]), (1 : F)) ∈ events →
    rank.val < 2 ^ 28 ∧ (rank.val < limit →
      Point.Below key params pvs traces events (d.reading traces) Γ rank.val →
      Certified Γ d traces events recursor us before ctor family ctorLevels ctorPrefix ctorArgs
        indices q)

theorem ReadsCertificate.mono {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
    {traces : List (Option Trace)} {events : List Event} {d : Decoders} {Γ : Context}
    {large small : Nat} (reads : ReadsCertificate key params pvs traces events d Γ large)
    (le : small ≤ large) : ReadsCertificate key params pvs traces events d Γ small :=
  fun sent => ⟨(reads sent).1, fun lt below => (reads sent).2 (lt.trans_le le) below⟩

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {Γ : Context} {r : Frame}

/-- The recursor row that a `red-iota-string` row reads. -/
@[reducible] noncomputable def iotaRow (d : Decoders) (traces : List (Option Trace)) (r : Frame) : RecursorRows.Row where
  recSlot := d.slot (cell r.cur 193)
  ctorSlot := d.slot (cell r.cur 132)
  provider := (cell r.cur 278).val
  item := (cell r.cur 129).val
  levels := d.readLevels (cell r.cur 267)
  ctorLevels := d.readLevels (cell r.cur 33)
  «prefix» := Arrays.readArray d traces (cell r.cur 177)
  indices := Arrays.readArray d traces (cell r.cur 122)
  tail := Arrays.readArray d traces (cell r.cur 253)
  major := readExpr d traces (cell r.cur 156)
  reduced := readExpr d traces (cell r.cur 165)
  ctorPrefix := Arrays.readArray d traces (cell r.cur 39)
  fields := Arrays.readArray d traces (cell r.cur 106)
  rhs := readExpr d traces (cell r.cur 226)
  shifted := readExpr d traces (cell r.cur 235)

local notation "v" => cell r.cur
local notation "term" => readExpr d traces
local notation "list" => Arrays.readArray d traces

/-- The arguments before the major are the prefix and the indices, the
arguments are those, the major and the tail, and the PiTail count is the
position after the major. -/
private theorem arguments (h : Active params events iotaString r)
    (store : Store key params pvs heights traces events d)
    (concat : Stuck.ReadsConcat d traces events) :
    list (v 13) = list (v 177) ++ list (v 122) ∧
    list (v 6) = ((list (v 177) ++ list (v 122)) ++ [term (v 156)]) ++ list (v 253) ∧
    (v 264).val = (list (v 177)).length + (list (v 122)).length + 1 := by
  have before : list (v 13) = list (v 177) ++ list (v 122) :=
    concat (h.request (message := [c 177, c 122, c 13]) (by decide))
  have through := Stuck.array_snoc h store (start := 260) (prior := 13) (entry := 156) (by decide)
    (h.column (rhs := k 1) (by decide)) (h.column (rhs := c 13) (by decide))
    (h.column (rhs := c 156) (by decide))
  have split : list (v 6) = list (v 260) ++ list (v 253) :=
    concat (h.request (message := [c 260, c 253, c 6]) (by decide))
  obtain ⟨length, _⟩ := h.arrayLength store (start := 260) (by decide)
  rw [through, before] at split
  rw [through, before, List.length_append, List.length_append, List.length_singleton] at length
  exact ⟨before, split, length.symm⟩

/-- The universe arguments are as many as the second field of the
recursor's slot record. -/
private theorem levels_length (h : Active params events iotaString r)
    (reads : Reads key params pvs heights traces events d Γ) :
    (d.readLevels (v 267)).length = (v 195).val := by
  have sent : ((6, [v 267, v 268, v 269, v 270, v 271, v 272]), (1 : F)) ∈ events :=
    fields h (start := 268) (width := 5) (by decide)
  have view := Arrays.view (b := .level) reads.store.batch reads.store.arrays sent
  have size : v 271 = v 195 := h.column (rhs := c 195) (by decide)
  have length : (Arrays.Kind.level.read traces (v 267)).length = (v 271).val := view.length
  rw [reads.arrays, List.length_map, length, size]

/-- The slot record of the recursor, with its tag. -/
private theorem recursor_slot (h : Active params events iotaString r) :
    ((7, v 193 :: 6 :: v 195 :: v 196 :: L.cols r.cur 197 20), (1 : F)) ∈ events := by
  have slot := h.record (bus := 7) (start := 193) (width := 24) (by decide)
  change ((7, v 193 :: v 194 :: v 195 :: v 196 :: L.cols r.cur 197 20), (1 : F)) ∈ events at slot
  rwa [show v 194 = 6 from h.column (col := 194) (rhs := k 6) (by decide)] at slot

private theorem prefix_row (h : Active params events iotaString r)
    (reads : Reads key params pvs heights traces events d Γ)
    (spines : Spine.ReadsSpine d traces events) (concat : Stuck.ReadsConcat d traces events)
    (declarations : Stuck.ReadsDeclarations Γ d events) (rules : ReadsRules Γ d traces events) :
    RecursorRows.Prefix Γ.1 Γ.2 (term (v 46)) (iotaRow d traces r) := by
  have store := reads.store
  have spine := h.spine spines (e := 46) (head := 113) (args := 6) (by decide)
  have head : term (v 113) = .const (d.slot (v 115)) (d.readLevels (v 116)) :=
    Normal.const_read store (h.expr (start := 113) (by decide))
      (h.column (col := 114) (rhs := k 3) (by decide))
  rw [show v 115 = v 193 from h.column (rhs := c 193) (by decide),
    show v 116 = v 267 from h.column (rhs := c 267) (by decide)] at head
  rw [head, (arguments h store concat).2.1] at spine
  have slot := recursor_slot h
  have kind := declarations.kind (kind := .recursorSlot) slot (by decide)
  have count := rules.universes slot
    (h.request (message := [c 193, c 181, c 126, c 278]) (by decide))
  obtain ⟨prefixLen, _⟩ := h.arrayLength store (start := 177) (by decide)
  obtain ⟨indexLen, _⟩ := h.arrayLength store (start := 122) (by decide)
  have data : Γ.1.recData (d.slot (v 193)) (v 181).val (v 126).val (v 278).val :=
    declarations.recData (h.request (message := [c 193, c 181, c 126, c 278]) (by decide))
  refine ⟨kind, (levels_length h reads).trans count.symm, spine, ?_⟩
  change Γ.1.recData (d.slot (v 193)) (list (v 177)).length (list (v 122)).length (v 278).val
  rw [prefixLen, indexLen]
  exact data

private theorem public_row (h : Active params events iotaString r)
    (declarations : Stuck.ReadsDeclarations Γ d events) (rules : ReadsRules Γ d traces events) :
    RecursorRows.Public Γ.1 Γ.2 (iotaRow d traces r) := by
  have slot := h.record (bus := 7) (start := 132) (width := 24) (by decide)
  change ((7, v 132 :: v 133 :: L.cols r.cur 134 22), (1 : F)) ∈ events at slot
  rw [show v 133 = 5 from h.column (col := 133) (rhs := k 5) (by decide)] at slot
  have recPublic : Γ.1.slotPrivate (d.slot (v 193)) = false :=
    declarations.publicSlot (h.request (message := [c 193, k 0]) (by decide))
  have ctorPublic : Γ.1.slotPrivate (d.slot (v 132)) = false :=
    declarations.publicSlot (h.request (message := [c 132, k 0]) (by decide))
  have rhsPublic : Γ.2.exprPrivate (term (v 226)) = false :=
    rules.exprPublic (h.request (message := [c 226, k 0]) (by decide))
  exact ⟨rules.ctorKind slot (h.request (message := [c 132, c 43, c 110, c 296]) (by decide)),
    recPublic, ctorPublic, rhsPublic⟩

private theorem ctor_arguments (h : Active params events iotaString r)
    (concat : Stuck.ReadsConcat d traces events) :
    list (v 23) = list (v 39) ++ list (v 106) :=
  concat (h.request (message := [c 39, c 106, c 23]) (by decide))

private theorem ctor_row (h : Active params events iotaString r)
    (store : Store key params pvs heights traces events d)
    (spines : Spine.ReadsSpine d traces events) (concat : Stuck.ReadsConcat d traces events) :
    RecursorRows.CtorSpine (iotaRow d traces r) := by
  have spine := h.spine spines (e := 165) (head := 30) (args := 23) (by decide)
  have head : term (v 30) = .const (d.slot (v 32)) (d.readLevels (v 33)) :=
    Normal.const_read store (h.expr (start := 30) (by decide))
      (h.column (col := 31) (rhs := k 3) (by decide))
  rw [show v 32 = v 132 from h.column (rhs := c 132) (by decide)] at head
  rw [head, ctor_arguments h concat] at spine
  exact spine

/-- The message of a compression request of the rule hash. -/
private theorem absorbs (h : Active params events iotaString r) {state next : Nat}
    {block : List Swirl.Expr} (mem : iotaAbsorb state block next ∈ iotaString.reads) :
    Absorbs events (L.cols r.cur state 8) (block.map (total params r)) (L.cols r.cur next 8) := by
  have sent := h.request mem
  have last : ((List.range 8).map fun i => c (state + i) *ₑ k (-1) +ₑ c (next + i)).map
      (total params r) = List.zipWith (· - ·) (L.cols r.cur next 8) (L.cols r.cur state 8) := by
    apply List.ext_getElem (by simp)
    intro i hi _
    simp only [List.length_map, List.length_range] at hi
    simp only [L.cols, List.getElem_map, List.getElem_range, List.getElem_zipWith,
      List.getElem_range', total, Nat.one_mul]
    grind
  rw [List.map_append, List.map_append, last, List.map_map] at sent
  exact sent

private theorem fire_row (h : Active params events iotaString r)
    (reads : Reads key params pvs heights traces events d Γ)
    (applications : ReadsApps d traces events)
    (levelInst : Constants.ReadsLInstS d traces events) (rules : ReadsRules Γ d traces events) :
    RecursorRows.Fire Γ.2 (iotaRow d traces r) (term (v 55)) := by
  have store := reads.store
  have record := h.expr (start := 226) (by decide)
  have attributes := store.batch.unit_attributes store.expressions store.agrees record.fields
  have lbr : (term (v 226)).lbr = 0 := by
    rw [attributes.1, show v (226+5) = 0 from h.poly (e := c 231) (by decide)]
    rfl
  have fvb : (term (v 226)).fvb = 0 := by
    rw [attributes.2.1, show v (226+6) = 0 from h.poly (e := c 232) (by decide)]
    rfl
  have gap := h.bound (s := ⟨c 5, iotaParamGap, 317, 318⟩) (by decide) h.live
  have params : exprLpb (term (v 226)) ≤ Γ.2.universeCount (d.slot (v 193)) := by
    rw [attributes.2.2.1, rules.universes (recursor_slot h)
      (h.request (message := [c 193, c 181, c 126, c 278]) (by decide))]
    exact Expressions.le28 attributes.2.2.2 gap (by simp only [iotaParamGap, total]; grind)
  obtain ⟨fieldLen, _⟩ := h.arrayLength store (start := 106) (by decide)
  have address : ((28, v 132 :: L.cols r.cur 309 8), (1 : F)) ∈ events :=
    fields h (start := 309) (width := 8) (by decide)
  have digest : ((29, v 226 :: L.cols r.cur 319 8), (1 : F)) ∈ events :=
    fields h (start := 319) (width := 8) (by decide)
  have seed : ((2, List.replicate 8 0 ++ (71 :: v 110 :: List.replicate 6 0) ++
      L.cols r.cur 327 8), (1 : F)) ∈ events := by
    simpa only [iotaRuleSeed, List.map_append, List.map_replicate, List.map_cons, List.map_nil,
      List.map_map, Function.comp_def, total, L.cols, List.append_assoc, List.cons_append,
      List.nil_append] using
      h.request (bus := 2) (message := List.replicate 8 (k 0) ++ [k 71, c 110] ++
        List.replicate 6 (k 0) ++ (List.range' 327 8).map c) (by decide)
  have first := absorbs h (state := 327) (next := 335) (block := (List.range' 309 8).map c)
    (by decide)
  have second := absorbs h (state := 335) (next := 343) (block := (List.range' 319 8).map c)
    (by decide)
  rw [List.map_map] at first second
  have request : ((82, v 193 :: v 129 :: L.cols r.cur 343 8), (1 : F)) ∈ events := by
    simpa only [List.map_cons, L.cols, List.map_map, Function.comp_def, total] using
      h.request (bus := 82) (message := c 193 :: c 129 :: (List.range' 343 8).map c) (by decide)
  have item : Γ.2.recItem (d.slot (v 193)) (v 129).val (v 110).val (d.slot (v 132))
      (term (v 226)) :=
    rules.recItem (L.cols_length _ _ _) (L.cols_length _ _ _) (L.cols_length _ _ _)
      (L.cols_length _ _ _) (L.cols_length _ _ _) address digest seed first second request
  have shifted : LInstS (term (v 226)) (d.readLevels (v 267)) (term (v 235)) :=
    levelInst (h.request (message := [c 226, c 267, c 235]) (by decide))
  have overPrefix : term (v 184) = (list (v 177)).foldl VLean.Expr.app (term (v 235)) :=
    applications (h.request (message := [c 235, c 177, c 184]) (by decide))
  have overFields : term (v 97) = (list (v 106)).foldl VLean.Expr.app (term (v 184)) :=
    applications (h.request (message := [c 184, c 106, c 97]) (by decide))
  have overTail : term (v 55) = (list (v 253)).foldl VLean.Expr.app (term (v 97)) :=
    applications (h.request (message := [c 97, c 253, c 55]) (by decide))
  refine ⟨lbr, fvb, params, ?_, shifted, ?_⟩
  · change Γ.2.recItem (d.slot (v 193)) (v 129).val (list (v 106)).length (d.slot (v 132))
      (term (v 226))
    rw [fieldLen]
    exact item
  · change term (v 55) = (list (v 253)).foldl VLean.Expr.app
      ((list (v 106)).foldl VLean.Expr.app ((list (v 177)).foldl VLean.Expr.app (term (v 235))))
    rw [overTail, overFields, overPrefix]

/-- The firing case: a positive family when the certificate flag is zero,
and a certificate when it is one. Both requests are ranked below the row. -/
private theorem firing_row (h : Active params events iotaString r)
    (reads : Reads key params pvs heights traces events d Γ)
    (concat : Stuck.ReadsConcat d traces events) (tails : Projection.ReadsPiTail d traces events)
    (former : checkFormer key = true)
    (predicates : Levels.Predicates.checkInventory key = true)
    (declarations : Stuck.ReadsDeclarations Γ d events) (rules : ReadsRules Γ d traces events)
    (decl : Constants.ReadsConstType key params pvs traces events d Γ (v 273).val)
    (certificates : ReadsCertificate key params pvs traces events d Γ (v 273).val)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ (v 273).val) :
    Recursive.FiringCase Γ.1 Γ.2 (Recursive.Full Γ.1 Γ.2) (iotaRow d traces r) := by
  have store := reads.store
  have live : v 5 = 1 := h.live
  have ordinal : Γ.2.ctorOf (d.slot (v 132)) (d.slot (v 73)) (v 174).val :=
    rules.ctorOf (h.request (message := [c 132, c 73, c 174]) (by decide))
  obtain ⟨prefixLen, _⟩ := h.arrayLength store (start := 39) (by decide)
  obtain ⟨fieldLen, _⟩ := h.arrayLength store (start := 106) (by decide)
  have ctorData : Γ.2.ctorData (d.slot (v 132)) (list (v 39)).length (list (v 106)).length
      (v 296).val := by
    rw [prefixLen, fieldLen]
    exact declarations.ctorData (h.request (message := [c 132, c 43, c 110, c 296]) (by decide))
  have typeSent : ((24, [v 193, v 195, v 196, v 299]), (1 : F)) ∈ events :=
    h.request (message := [c 193, c 195, c 196, c 299]) (by decide)
  have slot := recursor_slot h
  obtain ⟨_, _, found⟩ := LiteralTyping.slotRow store.batch slot
  obtain ⟨bound, provider⟩ := Constants.declaration_rank store.batch reads.ranks typeSent
  have lt : (v 299).val < (v 273).val :=
    Stuck.smaller h (gate := c 5) (parent := 273) (rank := 299) (by decide) (by decide) h.live bound
  have recType : Γ.1.constType (d.slot (v 193)) (v 195).val (term (v 196)) (v 299).val :=
    decl typeSent found provider lt (below_mono ih lt.le)
  rw [show v 299 = v 278 from h.column (rhs := c 278) (by decide), ← levels_length h reads]
    at recType
  have tail : PiTail (term (v 196)) (v 264).val (term (v 217)) :=
    tails (h.request (message := [c 196, c 264, c 217]) (by decide))
  rw [(arguments h store concat).2.2] at tail
  obtain ⟨flag, value⟩ := Stuck.bit h (col := 20) (by decide)
  cases flag with
  | false =>
    have off : v 20 = 0 := value
    have gate : v 302 = 1 := by
      have z := h.poly (e := complement 20 -ₑ c 302) (by decide)
      simp only [complement, total, off] at z
      grind
    have sent : ((157, [v 73, v 304]), (1 : F)) ∈ events :=
      Stuck.gated_request h (gate := c 302) (bus := 157) (msg := [c 73, c 304]) (by decide) gate
    have enabled : total params r (c 5 *ₑ c 302) = 1 := by
      simp only [total, live, gate, Fin.one_mul]
    have below : (v 304).val < (v 273).val :=
      Stuck.smaller h (gate := c 5 *ₑ c 302) (parent := 273) (rank := 304) (by decide)
        (by decide) enabled (formerRank store.batch former sent)
    obtain ⟨arity, rank, count, ft, u, familyType, familyTail, positive⟩ :=
      positive_of_request former store tails reads.levels predicates reads.reader reads.ranks
        decl ih sent below.le
    exact .inl ⟨d.slot (v 73), (v 174).val, (v 296).val, arity, rank, count, term (v 196),
      term (v 217), ft, u, ordinal, ctorData, recType, tail, familyType, familyTail, positive⟩
  | true =>
    have gate : v 303 = 1 := by
      rw [← show v 20 = v 303 from h.column (rhs := c 303) (by decide)]
      exact value
    have sent : ((160, [v 193, v 267, v 13, v 132, v 73, v 33, v 39, v 23, v 122, v 296,
        v 304]), (1 : F)) ∈ events :=
      Stuck.gated_request h (gate := c 303) (bus := 160)
        (msg := [c 193, c 267, c 13, c 132, c 73, c 33, c 39, c 23, c 122, c 296, c 304])
        (by decide) gate
    obtain ⟨bound, certified⟩ := certificates sent
    have enabled : total params r (c 5 *ₑ c 303) = 1 := by
      simp only [total, live, gate, Fin.one_mul]
    have below : (v 304).val < (v 273).val :=
      (Range.lt28 bound (h.natBound (col := 273) (by decide))
        (h.bound (s := ⟨c 5 *ₑ c 303, Normal.childDifference 273 304, 307, 308⟩) (by decide)
          enabled)
        (Range.strictDifferenceMatches_sound (left := c 304) (right := c 273)
          (by simp [Range.strictDifferenceMatches, Normal.childDifference, Normal.previous]))).1
    obtain ⟨recTy, recInstance, dom, body, ct, ctorInstance, residual, head, vs, ps, is,
      residualParams, residualIndices, ⟨kind, u, rest, stored⟩, recInst, recPeel, domain, same,
      levels, pairs, ctorType, ctorInst, ctorPeel, indexed⟩ := certified below (below_mono ih below.le)
    have record := Projection.slot_unique store.batch stored slot
    simp only [List.cons.injEq] at record
    obtain ⟨_, _, rfl, _⟩ := record
    rw [(arguments h store concat).1] at recPeel
    rw [ctor_arguments h concat] at ctorPeel
    exact .inr ⟨d.slot (v 73), (v 174).val, (v 296).val, term (v 196), term (v 217),
      recInstance, dom, body, ct, ctorInstance, residual, vs, ps, is, residualParams,
      residualIndices, head, ordinal, ctorData, recType, tail, recInst, recPeel, domain, same,
      levels, pairs, ctorType, ctorInst, ctorPeel, indexed⟩

/-- The register 251 case of `Remaining.red` at AIR 233. Its row sends no
Stuck request. -/
theorem red_iota_string_row {route : Route} {a : Air} {trace : Trace} {pv : Array F}
    {j : Nat} {out : List Event} {x y rank : F}
    (inventory : checkInventory key = true) (routing : Routing key params pvs traces events)
    (reads : Reads key params pvs heights traces events d Γ)
    (spines : Spine.checkInventory key = true) (concat : Stuck.checkConcat key = true)
    (apps : checkApps key = true) (former : checkFormer key = true)
    (tails : Projection.ReadsPiTail d traces events)
    (predicates : Levels.Predicates.checkInventory key = true)
    (levelInst : Constants.ReadsLInstS d traces events)
    (declarations : Stuck.ReadsDeclarations Γ d events) (rules : ReadsRules Γ d traces events)
    (decl : Constants.ReadsConstType key params pvs traces events d Γ rank.val)
    (certificates : ReadsCertificate key params pvs traces events d Γ rank.val)
    (provider : ProviderRow key route a params pvs traces trace pv j out events 20 [x, y, rank])
    (selected : route.air = 233) (register : route.register = 251)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ rank.val) :
    Red Γ.1 Γ.2 ((d.reading traces).expr x) ((d.reading traces).expr y) := by
  obtain ⟨h, rfl, rfl, rfl⟩ := iota_of_provider inventory routing provider selected register
  let w := cell (frameAt trace pv j).cur
  have store := reads.store
  have spineReads : Spine.ReadsSpine d traces events := Spine.readsSpine store spines
  have concatReads : Stuck.ReadsConcat d traces events := Stuck.readsConcat store concat
  have expSent : ((117, [w 244, w 64, w 287]), (1 : F)) ∈ events := by
    simpa only [List.map_cons, List.map_nil, total] using
      h.request (bus := 117) (message := [c 244, c 64, c 287]) (by decide)
  have expLt : (w 287).val < (w 273).val :=
    Stuck.smaller h (gate := c 5) (parent := 273) (rank := 287) (by decide) (by decide) h.live
      (expansionRank store.batch inventory expSent)
  obtain ⟨str, expansion⟩ :=
    expansion_of_request inventory routing reads decl ih expSent expLt.le
  have literal : Reduces Γ (readExpr d traces (w 156)) (readExpr d traces (w 244)) :=
    Stuck.optionalRed h routing (site := iotaLiteralRed) (parent := 273) (by decide) (by decide)
      (by decide) (by decide) ih
  have step : Reduces Γ (readExpr d traces (w 64)) (readExpr d traces (w 165)) :=
    Stuck.optionalRed h routing (site := iotaMajorRed) (parent := 273) (by decide) (by decide)
      (by decide) (by decide) ih
  rw [str] at literal
  have closed : closedPair (readExpr d traces (w 46)) (readExpr d traces (w 55)) :=
    ⟨Stuck.closed h store (subject := 46) (by decide) (by decide),
      Stuck.closed h store (subject := 55) (by decide) (by decide)⟩
  change Red Γ.1 Γ.2 (readExpr d traces (w 46)) (readExpr d traces (w 55))
  exact .step _ (.iota (.red_iota_string _ _ _ _ (iotaRow d traces (frameAt trace pv j))
    (prefix_row h reads spineReads concatReads declarations rules) literal expansion step
    (public_row h declarations rules) (ctor_row h store spineReads concatReads)
    (fire_row h reads (readsApps store apps) levelInst rules)
    (firing_row h reads concatReads tails former predicates declarations rules decl certificates
      ih) closed)) (fun _ premise => premise)

/-- The declaration reads are satisfiable with a unit request on each of
their buses, and with every premise of each read met: a constructor at
slot identifier 1 with its data, a recursor with three universe parameters
at slot identifier 2 with its data, the public expression 4, the
constructor as the member at ordinal 2 of the family at slot identifier 7,
and rule 0 of the recursor, whose hash absorbs two fields, the address of
the constructor and the hash of the expression. -/
example (d : Decoders) :
    ∃ (Γ : Context) (events : List Event), ReadsRules Γ d [] events ∧
      ((7, [1, 5, 3, 9]), (1 : F)) ∈ events ∧ ((85, [1, 0, 2, 0]), (1 : F)) ∈ events ∧
      ((7, [2, 6, 3, 9]), (1 : F)) ∈ events ∧ ((81, [2, 0, 0, 0]), (1 : F)) ∈ events ∧
      ((128, [4, 0]), (1 : F)) ∈ events ∧ ((86, [1, 7, 2]), (1 : F)) ∈ events ∧
      ((28, 1 :: List.replicate 8 1), (1 : F)) ∈ events ∧
      ((29, 4 :: List.replicate 8 4), (1 : F)) ∈ events ∧
      ((2, List.replicate 8 0 ++ (71 :: 2 :: List.replicate 6 0) ++ List.replicate 8 2),
        (1 : F)) ∈ events ∧
      Absorbs events (List.replicate 8 2) (List.replicate 8 1) (List.replicate 8 3) ∧
      Absorbs events (List.replicate 8 3) (List.replicate 8 4) (List.replicate 8 5) ∧
      ((82, 2 :: 0 :: List.replicate 8 5), (1 : F)) ∈ events := by
  refine ⟨({ Admission.empty.1 with kind := fun _ => .ctorSlot },
      { RecursorRows.emptyDeclarations with
        universeCount := fun _ => 3
        ctorOf := fun ctor ind ordinal => ctor = d.slot 1 ∧ ind = d.slot 7 ∧ ordinal = 2
        recItem := fun recursor item fields ctor rhs => recursor = d.slot 2 ∧ item = 0 ∧
          fields = 2 ∧ ctor = d.slot 1 ∧ rhs = readExpr d [] 4 }),
    [((7, [1, 5, 3, 9]), 1), ((7, [2, 6, 3, 9]), 1), ((128, [4, 0]), 1), ((86, [1, 7, 2]), 1),
      ((28, 1 :: List.replicate 8 1), 1), ((29, 4 :: List.replicate 8 4), 1),
      ((2, List.replicate 8 0 ++ (71 :: 2 :: List.replicate 6 0) ++ List.replicate 8 2), 1),
      ((2, List.replicate 8 2 ++ List.replicate 8 1 ++
        List.zipWith (· - ·) (List.replicate 8 3) (List.replicate 8 2)), 1),
      ((2, List.replicate 8 3 ++ List.replicate 8 4 ++
        List.zipWith (· - ·) (List.replicate 8 5) (List.replicate 8 3)), 1),
      ((82, 2 :: 0 :: List.replicate 8 5), 1), ((85, [1, 0, 2, 0]), 1), ((81, [2, 0, 0, 0]), 1)],
    ⟨fun _ _ => rfl, ?_, fun _ => rfl, ?_, ?_⟩, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by unfold Absorbs; decide,
    by unfold Absorbs; decide, by decide⟩
  · intro i kind u tail fields sent _
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, List.cons.injEq] at sent
    rcases sent with ⟨⟨-, -, -, rfl, -⟩, -⟩ | ⟨⟨-, -, -, rfl, -⟩, -⟩ | ⟨⟨bad, -⟩, -⟩ |
      ⟨⟨bad, -⟩, -⟩ | ⟨⟨bad, -⟩, -⟩ | ⟨⟨bad, -⟩, -⟩ | ⟨⟨bad, -⟩, -⟩ | ⟨⟨bad, -⟩, -⟩ |
      ⟨⟨bad, -⟩, -⟩ | ⟨⟨bad, -⟩, -⟩ | ⟨⟨bad, -⟩, -⟩ | ⟨⟨bad, -⟩, -⟩
    all_goals first | rfl | exact absurd bad (by decide)
  · intro i ind j sent
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, List.cons.injEq] at sent
    rcases sent with ⟨⟨bad, -⟩, -⟩ | ⟨⟨bad, -⟩, -⟩ | ⟨⟨bad, -⟩, -⟩ |
      ⟨⟨-, rfl, rfl, rfl, -⟩, -⟩ | ⟨⟨bad, -⟩, -⟩ | ⟨⟨bad, -⟩, -⟩ | ⟨⟨bad, -⟩, -⟩ |
      ⟨⟨bad, -⟩, -⟩ | ⟨⟨bad, -⟩, -⟩ | ⟨⟨bad, -⟩, -⟩ | ⟨⟨bad, -⟩, -⟩ | ⟨⟨bad, -⟩, -⟩
    all_goals first | exact ⟨rfl, rfl, rfl⟩ | exact absurd bad (by decide)
  · intro recursor item ctor rhs nf address digest seed state rule _ _ _ _ _ addressSent
      digestSent seedSent _ _ request
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, List.cons.injEq]
      at addressSent digestSent request
    simp only [List.replicate, List.zipWith, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false, Prod.mk.injEq, List.cons.injEq] at seedSent
    obtain rfl : ctor = 1 := by
      rcases addressSent with ⟨⟨bad, -⟩, -⟩ | ⟨⟨bad, -⟩, -⟩ | ⟨⟨bad, -⟩, -⟩ | ⟨⟨bad, -⟩, -⟩ |
        ⟨⟨-, rfl, -⟩, -⟩ | ⟨⟨bad, -⟩, -⟩ | ⟨⟨bad, -⟩, -⟩ | ⟨⟨bad, -⟩, -⟩ | ⟨⟨bad, -⟩, -⟩ |
        ⟨⟨bad, -⟩, -⟩ | ⟨⟨bad, -⟩, -⟩ | ⟨⟨bad, -⟩, -⟩
      all_goals first | rfl | exact absurd bad (by decide)
    obtain rfl : rhs = 4 := by
      rcases digestSent with ⟨⟨bad, -⟩, -⟩ | ⟨⟨bad, -⟩, -⟩ | ⟨⟨bad, -⟩, -⟩ | ⟨⟨bad, -⟩, -⟩ |
        ⟨⟨bad, -⟩, -⟩ | ⟨⟨-, rfl, -⟩, -⟩ | ⟨⟨bad, -⟩, -⟩ | ⟨⟨bad, -⟩, -⟩ | ⟨⟨bad, -⟩, -⟩ |
        ⟨⟨bad, -⟩, -⟩ | ⟨⟨bad, -⟩, -⟩ | ⟨⟨bad, -⟩, -⟩
      all_goals first | rfl | exact absurd bad (by decide)
    obtain ⟨rfl, rfl⟩ : recursor = 2 ∧ item = 0 := by
      rcases request with ⟨⟨bad, -⟩, -⟩ | ⟨⟨bad, -⟩, -⟩ | ⟨⟨bad, -⟩, -⟩ | ⟨⟨bad, -⟩, -⟩ |
        ⟨⟨bad, -⟩, -⟩ | ⟨⟨bad, -⟩, -⟩ | ⟨⟨bad, -⟩, -⟩ | ⟨⟨bad, -⟩, -⟩ | ⟨⟨bad, -⟩, -⟩ |
        ⟨⟨-, rfl, rfl, -⟩, -⟩ | ⟨⟨bad, -⟩, -⟩ | ⟨⟨bad, -⟩, -⟩
      all_goals first | exact ⟨rfl, rfl⟩ | exact absurd bad (by decide)
    obtain rfl : nf = 2 := by
      rcases seedSent with ⟨⟨bad, -⟩, -⟩ | ⟨⟨bad, -⟩, -⟩ | ⟨⟨bad, -⟩, -⟩ | ⟨⟨bad, -⟩, -⟩ |
        ⟨⟨bad, -⟩, -⟩ | ⟨⟨bad, -⟩, -⟩ | ⟨⟨-, -, -, -, -, -, -, -, -, -, rfl, -⟩, -⟩ |
        ⟨⟨-, bad, -⟩, -⟩ | ⟨⟨-, bad, -⟩, -⟩ | ⟨⟨bad, -⟩, -⟩ | ⟨⟨bad, -⟩, -⟩ | ⟨⟨bad, -⟩, -⟩
      all_goals first | rfl | exact absurd bad (by decide)
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩

end VLean.K.Judgment.StringRules
