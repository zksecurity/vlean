import Proof.K.Nested.Classes.Slots

/-! The recursors' eliminated classes (`NpCRRec` and `NpCRRecAll`, buses 338 and 339) and
con-leche's whole pre-pass `classRead` (`NpCRead`, bus 340). -/

set_option autoImplicit false
namespace VLean.K.Nested.Classes
open Swirl Expressions Core.Families.Nested
open Core.Families.Nested.PublicCheck
open Judgment.Application (Store)
open Judgment.Normal (Active provider_of_request)
open LevelNorm (on eq need natural)
open Shift (readTerm readTerms)
open CoreSoundness (Names)
open Tables (blockNames)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {b first : F} {p : PublicBlock} {w : RelaxedWitness} {rows : ClassRows}
  {slotClass : Nat → Nat}

/-- The class which `classRead` reads off one recursor's conclusion. -/
def recursorClass (nP : Nat) (motPos : List Nat) (rc : ConLeche.RecShape) : Option Nat := do
  let (_, concl) ← ConLeche.openPisAtFvars (rc.mI + 1) rc.cvR.type 0
  let .fvar p _ := concl.getAppFn | none
  ConLeche.classOfMotiveVar nP motPos p

theorem shape_recs_length (p : PublicBlock) (sort : ConLeche.Level) :
    (shape p sort).recs.length = p.recursors.length := by simp [shape]

theorem shape_recs_get {p : PublicBlock} {sort : ConLeche.Level} {i : Nat} {x : RecursorRecord}
    (found : p.recursors[i]? = some x) :
    ∃ rc, (shape p sort).recs[i]? = some rc ∧ rc.rP = p.recPrefix ∧
      rc.mI = p.recPrefix + x.numIndices ∧
      rc.cvR.type = encode (recursorFormals p.original) x.constant.type := by
  simp [shape, List.getElem?_map, List.getElem?_zipIdx, found, encodeConstant]

/-- A unit NpCRRec request reads the witness's class of recursor `i` off its type. -/
theorem npCRRec_of_request (store : Store key params pvs heights traces events d)
    (checked : checkInventory key = true) (helpers : HelperChecks key) (sort : ConLeche.Level)
    (reads : HeaderReads events d traces b first p w rows slotClass) {i : F}
    (sent : ((338, [b, first, i]), (1 : F)) ∈ events) :
    ∃ rc cls, (shape p sort).recs[i.val]? = some rc ∧ w.read.recCls[i.val]? = some cls ∧
      recursorClass p.original.numParams (motivePositions w.read.slots w.read.slots.length) rc =
        some cls := by
  let names := blockNames p.original.large
  obtain ⟨m, among, r, live, message⟩ := provider_of_request store.batch
    (checkedBus checked (bus := 338) (rows := [reccls]) (by simp [buses])) (by decide) sent
  obtain rfl := List.mem_singleton.mp among
  change [_, _, _] = _ at message
  simp only [total, List.cons.injEq, and_true] at message
  obtain ⟨rfl, rfl, rfl⟩ := message
  
  have header := reads.counts
    (live.request (bus := 222) (message := header 72 91 110) (by decide))
  have counts : p.original.numParams = (cell r.cur 128).val := header.1
  have pre : p.recPrefix = (cell r.cur 149).val := header.2.2.1
  have slots : w.read.slots.length = (cell r.cur 137).val := header.2.2.2.2.2.1
  obtain ⟨x, found, indices, type, cls⟩ := reads.recursors (live.request (bus := 228)
    (message := [c 72, c 91, c 181, c 187, c 184, c 211, c 178, c 214, c 79,
      c 101]) (by decide))
  obtain ⟨rc, atRec, _, major, stored⟩ := shape_recs_get (sort := sort) found
  have opened := Tele.npOpen_of_request store helpers.openPis helpers.infer.concat helpers.infer.one
    names (live.request (bus := 202) (message := [c 214, (k 1 +ₑ c 149) +ₑ c 184, k 0,
      c 94, c 82]) (by decide))
  obtain ⟨head, _⟩ := spine_row store helpers.spine names
    (live.request (bus := 15) (message := [c 82, c 162, c 65]) (by decide))
  obtain ⟨headVar, _⟩ := fvar_row store names live (start := 162) (by decide) (by decide)
  have listed := npMotPos_of_request store checked reads (live.request (bus := 351)
    (message := [c 72, c 91, c 137, c 171]) (by decide))
  obtain ⟨above, value⟩ := sub_row (left := cell r.cur 128) (right := cell r.cur 164)
    (live.natBound (col := 128) (by decide))
    (live.bound (s := ⟨c 25, (c 128 *ₑ k (-1)) +ₑ c 164, 223, 224⟩) (by decide) live.live)
    (by simp only [total]; grind)
  have find := npFindN_of_request store checked helpers.infer.get (live.request (bus := 337)
    (message := [c 171, (c 128 *ₑ k (-1)) +ₑ c 164, k 0, c 79]) (by decide))
  have len : (positions d traces (cell r.cur 171)).length = (cell r.cur 175).val := by
    simpa [positions] using (Occur.array_length store live (start := 171) (by decide)).1
  have below := Instantiation.lt_of_split (live.natBound (col := 79) (by decide))
    (live.bound (s := ⟨c 25, (k (-1) +ₑ (c 79 *ₑ k (-1))) +ₑ c 175, 225, 226⟩)
      (by decide) live.live) (right := cell r.cur 175) (by simp only [total]; grind)
  have eliminated := classOf_found (counts ▸ above) (counts ▸ value) find
  rw [ite_eq_right (by simp only [len, total]; omega)] at eliminated
  have depth : (total params r ((k 1 +ₑ c 149) +ₑ c 184)).val = rc.mI + 1 := by
    have one := valAddOne (live.natBound (col := 149) (by decide))
    have small := live.natBound (col := 149) (by decide)
    have small' := live.natBound (col := 184) (by decide)
    simp only [total] at indices ⊢
    rw [Fin.val_add, one, major, pre, indices]
    change (_ + _) % 2013265921 = _
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  simp only [total] at found atRec cls type opened head eliminated listed
  rw [slots.symm] at listed
  refine ⟨rc, _, atRec, cls, ?_⟩
  have opened' := opened
  rw [type, ← stored] at opened'
  simp only [total] at depth
  rw [depth] at opened'
  unfold recursorClass
  rw [show (0 : F).val = 0 from rfl] at opened'
  simp only [opened', head, headVar, Option.bind_eq_bind, Option.bind_some]
  rw [← listed]
  exact eliminated

/-- A unit NpCRRecAll request reads every class from recursor `i` on. -/
theorem npCRRecAll_of_request (store : Store key params pvs heights traces events d)
    (checked : checkInventory key = true) (helpers : HelperChecks key) (sort : ConLeche.Level)
    (reads : HeaderReads events d traces b first p w rows slotClass) {i : F}
    (sent : ((339, [b, first, i]), (1 : F)) ∈ events) :
    i.val ≤ (shape p sort).recs.length ∧ ((shape p sort).recs.drop i.val).mapM
      (recursorClass p.original.numParams (motivePositions w.read.slots w.read.slots.length)) =
        some (w.read.recCls.drop i.val) := by
  induction rank : (shape p sort).recs.length - i.val using Nat.strong_induction_on
      generalizing i with
  | ind _ ih =>
    obtain ⟨m, among, r, live, message⟩ := provider_of_request store.batch
      (checkedBus checked (bus := 339) (rows := [crrecallNil, crrecallStep]) (by simp [buses]))
      (by decide) sent
    simp only [List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl
    all_goals
      change [_, _, _] = _ at message
      simp only [total, List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl, rfl⟩ := message
    · have header := reads.counts
        (live.request (bus := 222) (message := header 65 72 75) (by decide))
      have recs : p.recursors.length = (cell r.cur 96).val := header.2.2.2.1
      have classes : w.read.recCls.length = (cell r.cur 96).val := header.2.2.2.2.1
      rw [← recs, ← shape_recs_length p sort] at classes ⊢
      rw [List.drop_length, ← classes, List.drop_length]
      exact ⟨Nat.le_refl _, rfl⟩
    · obtain ⟨rc, cls, atRec, atCls, read⟩ := npCRRec_of_request store checked helpers sort reads
        (live.request (bus := 338) (message := [c 65, c 72, c 75]) (by decide))
      simp only [total] at atRec atCls
      obtain ⟨inside, rec⟩ := List.getElem?_eq_some_iff.mp atRec
      obtain ⟨inside', entry⟩ := List.getElem?_eq_some_iff.mp atCls
      have next := valAddOne (live.natBound (col := 75) (by decide))
      have rest := ih _ (rank ▸ (by simp only [total, next]; omega)) (live.request (bus := 339)
        (message := [c 65, c 72, k 1 +ₑ c 75]) (by decide)) rfl
      simp only [total, next] at rest
      refine ⟨Nat.le_of_lt inside, ?_⟩
      rw [List.drop_eq_getElem_cons inside, List.drop_eq_getElem_cons inside', rec, entry,
        List.mapM_cons, read, rest.2]
      rfl

/-- What a unit NpCRead request says: con-leche's pre-pass reads the witness's layout, and
the class column of every motive is its ordinal. -/
def ReadMeaning (p : PublicBlock) (sort : ConLeche.Level) (env : ConLeche.Env)
    (read : ConLeche.ClassRead) (slotClass : Nat → Nat) : Prop :=
  ConLeche.classRead (shape p sort).nP
      (ConLeche.classNPcOf (shape p sort) (ConLeche.mkFEnv env)) (shape p sort).recs = some read ∧
    ∀ i key, read.slots[i]? = some (.motive key) →
      slotClass i = ((read.slots.take i).filter (fun x => !x.isMinor)).length

theorem npCRead_of_request (store : Store key params pvs heights traces events d)
    (reader : d.readLevels = Arrays.readLevels traces)
    (checked : checkInventory key = true) (helpers : HelperChecks key)
    (injective : Function.Injective d.slot) {env : ConLeche.Env} (sort : ConLeche.Level)
    (reads : HeaderReads events d traces b first p w rows slotClass)
    (source : SourceReads events d traces b first env) (block : BlockArray d traces b p)
    (sent : ((340, [b, first]), (1 : F)) ∈ events) :
    ReadMeaning p sort env w.read slotClass := by
  let names := blockNames p.original.large
  obtain ⟨m, among, r, live, message⟩ := provider_of_request store.batch
    (checkedBus checked (bus := 340) (rows := [cread]) (by simp [buses])) (by decide) sent
  obtain rfl := List.mem_singleton.mp among
  change [_, _] = _ at message
  simp only [total, List.cons.injEq, and_true] at message
  obtain ⟨rfl, rfl⟩ := message
  
  have header := reads.counts
    (live.request (bus := 222) (message := header 65 84 103) (by decide))
  have counts : p.original.numParams = (cell r.cur 121).val := header.1
  have pre : p.recPrefix = (cell r.cur 142).val := header.2.2.1
  obtain ⟨x, found, _, type, _⟩ := reads.recursors (live.request (bus := 228)
    (message := [c 65, c 84, k 0, c 168, c 165, c 192, c 155, c 195, c 81,
      c 94]) (by decide))
  obtain ⟨rc, atRec, prefixAt, _, stored⟩ := shape_recs_get (sort := sort) found
  have opened := Tele.npOpen_of_request store helpers.openPis helpers.infer.concat helpers.infer.one
    names (live.request (bus := 202) (message := [c 195, c 121, k 0, c 87, c 72]) (by decide))
  obtain ⟨_, value⟩ := sub_row (left := cell r.cur 121) (right := cell r.cur 142)
    (live.natBound (col := 121) (by decide))
    (live.bound (s := ⟨c 18, (c 121 *ₑ k (-1)) +ₑ c 142, 204, 205⟩) (by decide)
      live.live) (by simp only [total]; grind)
  obtain ⟨_, slots, classes⟩ := npCRSlots_of_request store reader checked helpers injective sort reads
    source block (live.request (bus := 334) (message := [c 65, c 84,
      (c 121 *ₑ k (-1)) +ₑ c 142, c 158, c 121, c 72, k 0]) (by decide))
  have recs := (npCRRecAll_of_request store checked helpers sort reads
    (live.request (bus := 339) (message := [c 65, c 84, k 0]) (by decide))).2
  have none : positions d traces (cell r.cur 158) = [] := by
    rw [positions, nil_row store live (start := 158) (by decide) (by decide)]
    rfl
  simp only [total] at value type opened slots classes recs atRec
  rw [value, ← counts, ← pre, ← prefixAt, none] at slots
  rw [none] at classes
  rw [type, ← stored, ← counts] at opened
  simp only [show (0 : F).val = 0 from rfl, List.drop_zero, List.length_nil, Nat.zero_add,
    Nat.zero_le, true_implies] at slots classes recs opened atRec
  refine ⟨?_, classes⟩
  have first : (shape p sort).recs.head? = some rc := by rw [List.head?_eq_getElem?, atRec]
  unfold ConLeche.classRead
  subst names
  simp only [first, opened, slots, Option.bind_eq_bind, Option.bind_some,
    show (shape p sort).nP = p.original.numParams from rfl]
  change ((shape p sort).recs.mapM (recursorClass p.original.numParams
    (motivePositions w.read.slots w.read.slots.length))).bind _ = _
  rw [recs]
  rfl

end VLean.K.Nested.Classes
