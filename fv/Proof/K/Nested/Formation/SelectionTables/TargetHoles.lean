import Proof.K.Nested.Formation.ClassTables.Reads
import Proof.K.Nested.SealMembers.Header

/-! The target holes of a header row.

`np-header-hdr` fixes the length of `tHoles` to the number of members, and
`np-header-mem` requests entry `t` of `tHoles` and constrains it to the free variable
`nP + t` at the shifted type of the member. `Header.hdr` and `Header.mem` do not list
these conditions, so they are listed here for the same rows. The array is then
con-leche's `targetHoles` at the former types of the recovered block. The universe
bound of a former type comes from its slot, so no scope of the block is assumed. -/

set_option autoImplicit false
namespace VLean.K.Nested.Formation.SelectionTables
open Swirl Expressions Core.Families Core.Families.Nested Core.Families.Nested.PublicCheck
open LevelNorm (need eq natural)
open Judgment.Normal (Active record)
open Shift (readTerm readTerms)
open Typing (levelNames)
open Header (hdr mem scalars arrays)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add

/-- The part of the header row which fixes the length 206 of `tHoles` 202. -/
def hdrHoles : LevelNorm.Member :=
  { hdr with zeros := [eq 0 206 (c 99)], reads := [record 0 5 202 7], splits := [] }

/-- The part of the member row which fixes the hole 242 of the member: it is entry `t`
239 of `tHoles` 251, with tag 243, index 244 and type 245. Column 148 is `nP`, and
267 is the shifted type. -/
def memHoles : LevelNorm.Member :=
  { mem with
    zeros := [eq 2 243 (k 1), eq 2 244 (c 148 +ₑ c 239), eq 2 245 (c 267)]
    reads := [scalars 2 [65, 86, 180, 163, 148, 117, 114, 151, 133, 157, 136, 145, 154, 160, 189, 232, 111, 199],
      arrays 2 [65, 86, 166, 98, 251, 173, 72, 105, 202, 183, 79, 65, 192, 126],
      record 2 3 242 9, need 2 8 [c 251, c 239, c 242]]
    splits := [natural 2 148, natural 2 239] }

/-- The header and member rows fix the target holes. -/
def checkTargetHoles (key : OracleCircuit) : Bool :=
  (key.circuit.airs[242]?).any fun a => Header.contains hdrHoles a && Header.contains memHoles a

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {r : Frame} {j : Nat} {H : Header.Tables}

/-- A row keeps its selector when it is read with other contents. -/
private theorem reread (batch : Batch key params pvs heights traces events)
    {m m' : LevelNorm.Member} (h : Header.Row key params pvs traces events m j r)
    (checked : (key.circuit.airs[242]?).any (Header.contains m') = true)
    (same : m'.selector = m.selector) : Active params events m' r := by
  obtain ⟨a, at_⟩ := h.place
  rw [at_.1, Option.any_some] at checked
  simp only [Header.contains, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at checked
  obtain ⟨⟨⟨_, zeros⟩, reads⟩, splits⟩ := checked
  obtain ⟨out, accepted, included⟩ := at_.checked batch.evaluation
  exact ⟨same ▸ h.active.live, fun mem => (row_total accepted).1 _ (zeros _ mem),
    fun mem => included _ (L.row_emit accepted (reads _ mem)),
    fun mem gate => (Range.split_of_row batch.bounds accepted included (splits _ mem) gate).2⟩

private theorem layouts (checked : checkTargetHoles key = true) :
    (key.circuit.airs[242]?).any (Header.contains hdrHoles) = true ∧
      (key.circuit.airs[242]?).any (Header.contains memHoles) = true := by
  cases air : key.circuit.airs[242]? with
  | none => simp [checkTargetHoles, air] at checked
  | some a => simpa [checkTargetHoles, air] using checked

/-- The array has one entry for each member. -/
theorem targetHoles_length (store : Judgment.Application.Store key params pvs heights traces events d)
    (checked : checkTargetHoles key = true) (h : Header.Row key params pvs traces events hdr j r) :
    (Arrays.readArray d traces (cell r.cur 202)).length = (cell r.cur 99).val := by
  have live := reread store.batch h (layouts checked).1 rfl
  have view := Arrays.view (b := .expr) (id := cell r.cur 202) (len := cell r.cur 206)
    store.batch store.arrays (live.record (bus := 5) (start := 202) (width := 7) (by decide))
  have count : cell r.cur 206 = cell r.cur 99 := live.column (rhs := c 99) (by decide)
  simpa [Arrays.readArray, count] using view.length

/-- Entry `t` is the free variable `nP + t` at the shifted type of member `t`. -/
theorem targetHole_of_member (store : Judgment.Application.Store key params pvs heights traces events d)
    (checked : checkTargetHoles key = true) (header : Header.checkInventory key = true)
    (get : Arrays.checkGet key = true) (names : CoreSoundness.Names)
    (h : Header.Row key params pvs traces events hdr j r)
    (base : Header.Recovers key params pvs traces events r H) {t : Nat} {x : Header.MemData}
    (at_ : H.members[t]? = some x) :
    (readTerms names d traces (cell r.cur 202))[t]? =
      some (.fvar ((cell r.cur 121).val + t) (readTerm names d traces x.typeR)) := by
  have batch := store.batch
  obtain ⟨_, _, m, among, j', r', row, msg⟩ := (base.members at_).row
  simp only [Header.bus226, List.mem_singleton] at among
  subst among
  simp only [mem, Header.member, Header.MemData.message, List.map_cons, List.map_nil, total,
    List.cons.injEq, and_true] at msg
  obtain ⟨_, first, index, _, _, _, _, typeR⟩ := msg
  have live := reread batch row (layouts checked).2 rfl
  have scalar := Header.header_read batch header h (live.request (bus := 222)
    (message := [c 65, c 86, c 180, c 163, c 148, c 117, c 114, c 151, c 133, c 157, c 136, c 145, c 154, c 160,
      c 189, c 232, c 111, c 199]) (by decide)) first
  have array := Header.header_arrays_read batch header h (live.request (bus := 223)
    (message := [c 65, c 86, c 166, c 98, c 251, c 173, c 72, c 105, c 202, c 183, c 79, c 65, c 192, c 126])
    (by decide)) first
  simp only [hdr, Header.hdrArrays, Header.member, List.map_cons, List.map_nil, total, List.cons.injEq]
    at scalar array
  have numParams : cell r'.cur 148 = cell r.cur 121 := scalar.2.2.2.2.1
  have holes : cell r'.cur 251 = cell r.cur 202 := array.2.2.2.2.1
  have position : (cell r'.cur 239).val = t := by
    rw [index]
    exact Header.val_ofNat (base.members_length ▸ (List.getElem?_eq_some_iff.mp at_).1)
  have entry := SealMembers.get_term store get names
    (live.request (bus := 8) (message := [c 251, c 239, c 242]) (by decide))
  simp only [total] at entry
  rw [holes, position, Tele.fvar_at names store live (start := 242) (type := 267)
    (index := c 148 +ₑ c 239) (by decide) (by decide) (by decide) (by decide), typeR] at entry
  have small := live.natBound (col := 148) (by decide)
  have small' := live.natBound (col := 239) (by decide)
  have sum : (total params r' (c 148 +ₑ c 239)).val = (cell r.cur 121).val + t := by
    simp only [total, Fin.val_add]
    rw [← numParams, ← position]
    omega
  rwa [sum] at entry

/-- The shifted type of a member entry is the type of the former of the block. -/
theorem shifted_former (set : Compare.Setting key params pvs heights traces events d)
    (typing : Typing.Checks key) (layout : SealMembers.HeaderChecks key) (slots : Slot.checkInventory key = true)
    (h : Header.Row key params pvs traces events hdr j r)
    (base : Header.Recovers key params pvs traces events r H)
    (names : Nat → ConLeche.Name) (isK : Nat → Bool) {t : Nat} {x : Header.MemData}
    (at_ : H.members[t]? = some x) :
    let p := H.publicBlock d traces r names isK
    readTerm (levelNames p.original.large) d traces x.typeR =
      encode (formals p.original.numUniverses) (readExpr d traces x.type) := by
  intro p
  have store := set.store
  have facts := Header.member_facts store layout.header typing.inference.get set.readLevels h base at_
  have large : p.original.large.toNat = (cell r.cur 102).val :=
    (Header.publicBlock_represents (w := (⟨[], [], [], []⟩ : HeaderRest.Tables).witness H d traces r p
      fun _ => ([], .bvar 0)) names isK store layout.header typing.inference.get set.readLevels h base rfl).large
  refine SealMembers.shifted_type (ClassTables.slot_closed store slots facts.slot).2.2 ?_
  have same := Typing.withLevels_eq set.readLevel set.readLevels
  have read := Substitution.npLInst_of_request (d := d) (same.symm ▸ store) typing.inference.levels
    typing.inference.get typing.inference.levelConcat typing.inference.levelSubst
    typing.inference.levelArray typing.inference.levelExpr facts.instantiated
  change readExpr (Arrays.withLevels d traces) traces x.typeR =
    Substitution.substExpr _ (readExpr (Arrays.withLevels d traces) traces x.type) at read
  rw [same, (SealMembers.header_levels store.batch store.arrays typing.inference.levels layout h).2,
    ← large] at read
  exact read

/-- The array `tHoles` of the header lists the target holes of the block. -/
theorem header_targetHoles (set : Compare.Setting key params pvs heights traces events d)
    (checked : checkTargetHoles key = true) (typing : Typing.Checks key)
    (layout : SealMembers.HeaderChecks key) (slots : Slot.checkInventory key = true)
    (h : Header.Row key params pvs traces events hdr j r)
    (base : Header.Recovers key params pvs traces events r H)
    (names : Nat → ConLeche.Name) (isK : Nat → Bool) (sort : ConLeche.Level) :
    let p := H.publicBlock d traces r names isK
    readTerms (levelNames p.original.large) d traces (cell r.cur 202) =
      ConLeche.targetHoles ((shape p sort).formers.map (·.type)) (cell r.cur 121).val := by
  intro p
  have store := set.store
  have data := Header.publicBlock_represents (w := (⟨[], [], [], []⟩ : HeaderRest.Tables).witness H d traces r p
    fun _ => ([], .bvar 0)) names isK store layout.header typing.inference.get set.readLevels h base rfl
  have types : (shape p sort).formers.map (·.type) =
      H.members.map fun x => encode (formals p.original.numUniverses) (readExpr d traces x.type) := by
    have same := congrArg (List.map fun x => encode (formals p.original.numUniverses) x.2.2.1) data.members
    simpa [ConLeche.BlockShape.formers, shape, encodeConstant, Header.memberFields, Header.MemData.fields,
      Function.comp_def] using same
  rw [types]
  apply List.ext_getElem?
  intro t
  rcases Nat.lt_or_ge t H.members.length with lt | ge
  · have at_ := List.getElem?_eq_getElem lt
    rw [targetHole_of_member store checked layout.header typing.inference.get _ h base at_,
      shifted_former set typing layout slots h base names isK at_]
    simp [ConLeche.targetHoles, lt, p]
  · rw [List.getElem?_eq_none (by
        rw [List.length_map, targetHoles_length store checked h, ← base.members_length]; exact ge),
      List.getElem?_eq_none (by simpa [ConLeche.targetHoles] using ge)]

end VLean.K.Nested.Formation.SelectionTables
