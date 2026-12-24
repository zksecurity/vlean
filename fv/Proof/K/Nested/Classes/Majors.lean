import Proof.K.Nested.Classes.Canonical
import Proof.K.Nested.Tables.Walk

/-! The scope of a class key (`NpKeyOk`, bus 342) and its literal resolution (`NpMajor`,
bus 343): a member of the block at its own levels and parameters, or a stored outside
family at parameters which mention a member. -/

set_option autoImplicit false
namespace VLean.K.Nested.Classes
open Swirl Expressions Core.Families.Nested
open Core.Families.Nested.PublicCheck
open CoreSoundness (term level declarationNames)
open Judgment.Application (Store)
open Judgment.Normal (Active provider_of_request)
open LevelNorm (on eq need natural)
open Shift (readTerm readTerms)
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

/-- The key of class `c`: that of a motive slot whose class column is `c`. -/
def KeyAt (slots : List ConLeche.ClassSlot) (slotClass : Nat → Nat) (cls : Nat)
    (ck : ConLeche.ClassKey) : Prop :=
  ∃ s, slots[s]? = some (.motive ck) ∧ slotClass s = cls

/-- What a unit NpKeyOk request says: the class's canonical arguments are closed over the
block's parameters. -/
def KeyMeaning (p : PublicBlock) (w : RelaxedWitness) (slotClass : Nat → Nat) (cls : Nat) : Prop :=
  ∃ ck, KeyAt w.read.slots slotClass cls ck ∧
    (ConLeche.classKeyCanon w.params ck).ds.all
      (fun x => x.bvarB == 0 && x.fvarB ≤ p.original.numParams) = true

/-- What a unit NpMajor request says: the class's canonical key resolves literally to the
major recorded by its entries, whose constructor count is the entry's. -/
def MajorMeaning (p : PublicBlock) (w : RelaxedWitness) (env : ConLeche.Env) (rows : ClassRows)
    (slotClass : Nat → Nat) (cls : Nat) : Prop :=
  ∃ ck, KeyAt w.read.slots slotClass cls ck ∧
    MajorLiteral (ConLeche.mkFEnv env) (shape p w.sort) w.params (ConLeche.classKeyCanon w.params ck)
      (rows.major p.original.large env (shape p w.sort) w.params cls) ∧
    (rows.ctors env (shape p w.sort) cls).length = rows.numCtors cls

private theorem scope_all {xs : List ConLeche.Expr} {n : Nat}
    (scope : ∀ x ∈ xs, x.bvarB = 0 ∧ x.fvarB ≤ n) :
    xs.all (fun x => x.bvarB == 0 && x.fvarB ≤ n) = true := by
  rw [List.all_eq_true]
  intro x mem
  simp [scope x mem]

theorem npKeyOk_of_request (store : Store key params pvs heights traces events d)
    (checked : checkInventory key = true) (helpers : HelperChecks key)
    (openers : ∀ x ∈ w.params, x ≠ .bvar 0)
    (reads : HeaderReads events d traces b first p w rows slotClass) {cls : F}
    (sent : ((342, [b, first, cls]), (1 : F)) ∈ events) : KeyMeaning p w slotClass cls.val := by
  let names := blockNames p.original.large
  obtain ⟨m, among, r, live, message⟩ := provider_of_request store.batch
    (checkedBus checked (bus := 342) (rows := [Classes.key]) (by simp [buses])) (by decide) sent
  obtain rfl := List.mem_singleton.mp among
  change [_, _, _] = _ at message
  simp only [total, List.cons.injEq, and_true] at message
  obtain ⟨rfl, rfl, rfl⟩ := message
  
  have counts : p.original.numParams = (cell r.cur 134).val := (reads.counts
    (live.request (bus := 222) (message := header 65 113 116) (by decide))).1
  have opened : readTerms names d traces (cell r.cur 209) = w.params := (reads.arrays
    (live.request (bus := 223) (message := arrays 65 113 168) (by decide))).1
  have entry := reads.slots (live.request (bus := 230) (message := [c 65, c 113, c 288, k 1,
    c 249, c 279, c 99, c 72, c 75, c 285]) (by decide))
  have canon := canonParams_of_request store helpers names (opened.symm ▸ openers) (live.request
      (bus := 175) (message := [k 7, k 0, k 0, k 0, c 209, c 273, c 99, c 106]) (by decide))
  have scope := Occur.npScopeA_of_request store helpers.scope helpers.infer.get names
    (live.request (bus := 196) (message := [c 106, c 134, k 0]) (by decide))
  simp only [total] at entry canon scope
  rcases entry with ⟨_, cls, slot⟩ | ⟨off, _⟩
  swap
  · exact ((by decide : (1 : F) ≠ 0) off).elim
  refine ⟨_, ⟨_, slot, cls⟩, ?_⟩
  rw [opened] at canon
  rw [show (0 : F).val = 0 from rfl, List.drop_zero, canon, ← counts] at scope
  exact scope_all scope

/-- The first position of a name in a list of distinct prefixes. -/
private theorem findIdx_first {slots : List Nat} {t i : Nat} (at_t : slots[t]? = some i)
    (fresh : i ∉ slots.take t) :
    (slots.map indexNames.constant).findIdx? (· == indexNames.constant i) = some t := by
  obtain ⟨inside, entry⟩ := List.getElem?_eq_some_iff.mp at_t
  rw [List.findIdx?_eq_some_iff_getElem]
  refine ⟨by simpa using inside, by simp [entry], ?_⟩
  intro j lt
  simp only [List.getElem_map, beq_iff_eq]
  intro same
  apply fresh
  rw [← indexNames_injective same]
  exact List.mem_take_iff_getElem.mpr ⟨j, by omega, rfl⟩

set_option maxHeartbeats 1000000 in
theorem npMajor_of_request {d : Decoders}
    (store : Store key params pvs heights traces events (Arrays.withLevels d traces))
    (checked : checkInventory key = true) (helpers : HelperChecks key)
    (injective : Function.Injective d.slot) {env : ConLeche.Env}
    (openers : ∀ x ∈ w.params, x ≠ .bvar 0)
    (reads : HeaderReads events (Arrays.withLevels d traces) traces b first p w rows slotClass)
    (source : SourceReads events (Arrays.withLevels d traces) traces b first env)
    (block : BlockArray (Arrays.withLevels d traces) traces b p) {cls : F}
    (sent : ((343, [b, first, cls]), (1 : F)) ∈ events) :
    MajorMeaning p w env rows slotClass cls.val := by
  let names := blockNames p.original.large
  let D := Arrays.withLevels d traces
  have injD : Function.Injective D.slot := injective
  obtain ⟨m, among, r, live, message⟩ := provider_of_request store.batch
    (checkedBus checked (bus := 343) (rows := [majorMember, majorOutside]) (by simp [buses]))
    (by decide) sent
  simp only [List.mem_cons, List.not_mem_nil, or_false] at among
  rcases among with rfl | rfl
  all_goals
    change [_, _, _] = _ at message
    simp only [total, List.cons.injEq, and_true] at message
    obtain ⟨rfl, rfl, rfl⟩ := message
  · have counts : p.original.numParams = (cell r.cur 143).val := (reads.counts
      (live.request (bus := 222) (message := header 65 113 125) (by decide))).1
    obtain ⟨opened, own⟩ := reads.arrays
      (live.request (bus := 223) (message := arrays 65 113 177) (by decide))
    change readTerms names D traces (cell r.cur 218) = w.params at opened
    change (Arrays.readLevels traces (cell r.cur 245)).map (level names) = _ at own
    rw [← show cell r.cur 288 = cell r.cur 245 from
      live.column (col := 288) (rhs := c 245) (by decide)] at own
    have entry := reads.slots (live.request (bus := 230) (message := [c 65, c 113, c 335, k 1,
      c 258, c 288, c 99, c 72, c 75, c 318]) (by decide))
    have canon := canonParams_of_request store helpers names (opened.symm ▸ openers) (live.request
      (bus := 175) (message := [k 7, k 0, k 0, k 0, c 218, c 282, c 99, c 106]) (by decide))
    have take : Shift.TakeReads events (Arrays.readArray D traces) :=
      ArrayOps.takeReads store helpers.infer.take helpers.infer.concat
    have before := take (live.request (bus := 197) (message := [c 65, c 338, c 321]) (by decide))
    have left := take (live.request (bus := 197) (message := [c 106, c 143, c 328]) (by decide))
    have right := take
      (live.request (bus := 197) (message := [c 218, c 143, c 328]) (by decide))
    have fresh := (Occur.membership_of_inventory store helpers.indMember injD (live.request (bus := 46)
      (message := [c 258, c 321, k 0]) (by decide))).1
    obtain ⟨mem, atMember, slotAt, indices, ctors⟩ := reads.members (live.request (bus := 226)
      (message := [c 65, c 113, c 338, c 258, c 297, c 294, c 300, c 309])
      (by decide))
    obtain ⟨ind, lvls, ds, np, ni, member, nc⟩ := reads.classes (live.request (bus := 232)
      (message := [c 65, c 113, c 72, c 258, c 288, c 328, c 143, c 297, k 1 +ₑ c 338,
        c 294, c 116]) (by decide))
    have next := valAddOne (live.natBound (col := 338) (by decide))
    simp only [total] at entry canon before left right fresh atMember slotAt indices ctors
    simp only [total] at ind lvls ds np ni member nc
    rcases entry with ⟨_, cls, slot⟩ | ⟨off, _⟩
    swap
    · exact ((by decide : (1 : F) ≠ 0) off).elim
    rw [opened] at canon
    rw [next] at member
    have atShape : (shape p w.sort).members[(cell r.cur 338).val]? = some (Tables.memberShape p mem) := by
      rw [Tables.shape_members, List.getElem?_map, atMember]
      rfl
    have absent : D.slot (cell r.cur 258) ∉
        (p.original.members.map (·.former.index)).take (cell r.cur 338).val := by
      intro inside
      have inj : ∀ x, (0 : F) = Occur.bit x → x = false := by decide
      have off := inj _ fresh
      rw [Occur.readSlots, before, block, ← List.map_take, Occur.constantSlots, List.filterMap_map]
        at off
      rw [← List.map_take, ← List.filterMap_eq_map] at inside
      exact absurd (List.contains_iff_mem.mpr inside) (by rw [Bool.not_eq_true]; exact off)
    have found := findIdx_first (slots := p.original.members.map (·.former.index))
      (t := (cell r.cur 338).val) (i := D.slot (cell r.cur 258))
      (by rw [List.getElem?_map, atMember]; exact congrArg some slotAt) absent
    rw [← shape_memberNames p w.sort] at found
    have listed : rows.ctors env (shape p w.sort) (cell r.cur 72).val = (Tables.memberShape p mem).ctors := by
      simp only [ClassRows.ctors, member, atShape, Option.map_some, Option.getD_some]
    have pts : readTerms names D traces (cell r.cur 328) = w.params.take p.original.numParams := by
      rw [← opened, readTerms, right, List.map_take, counts]
    have major : rows.major p.original.large env (shape p w.sort) w.params (cell r.cur 72).val =
        { ind := indexNames.constant (D.slot (cell r.cur 258))
          lvls := (Arrays.readLevels traces (cell r.cur 288)).map (level names)
          ds := w.params.take (shape p w.sort).nP, nPc := (shape p w.sort).nP
          nIdx := (Tables.memberShape p mem).nIdx, ctors := (Tables.memberShape p mem).ctors
          member := some (cell r.cur 338).val, pfvs := w.params } := by
      rw [show w.params.take (shape p w.sort).nP = w.params.take p.original.numParams from rfl, ← pts]
      simp only [ClassRows.major, ind, lvls, ds, np, ni, member, listed]
      rw [← indices, ← counts]
      rfl
    refine ⟨_, ⟨_, slot, cls⟩, ?_, ?_⟩
    · rw [major]
      refine MajorLiteral.member _ _ _ _ _ found atShape ?_ ?_
      · rw [Tables.shape_lps atMember]
        exact own
      · change (List.map (ConLeche.targetCanonParams w.params) _).take p.original.numParams =
          w.params.take p.original.numParams
        rw [← canon, ← pts, readTerms, readTerms, left, List.map_take, counts]
    · rw [listed, nc, ← ctors]
      simp [Tables.memberShape]
  · have header := reads.counts
      (live.request (bus := 222) (message := header 75 144 156) (by decide))
    have counts : p.original.numParams = (cell r.cur 174).val := header.1
    have sort : w.sort = level names (Levels.read traces (cell r.cur 201)) := header.2.2.2.2.2.2.2
    have opened : readTerms names D traces (cell r.cur 249) = w.params := (reads.arrays
      (live.request (bus := 223) (message := arrays 75 144 208) (by decide))).1
    have entry := reads.slots (live.request (bus := 230) (message := [c 75, c 144, c 372, k 1,
      c 296, c 335, c 123, c 82, c 92, c 344]) (by decide))
    have canon := canonParams_of_request store helpers names (opened.symm ▸ openers) (live.request
      (bus := 175) (message := [k 7, k 0, k 0, k 0, c 249, c 329, c 123, c 130]) (by decide))
    have fresh := member_of_request (t := false) store helpers injD w.sort block
      (live.request (bus := 46) (message := [c 296, c 75, k 0]) (by decide))
    obtain ⟨ctors, container, names'⟩ := source.container (live.request (bus := 286)
      (message := [c 75, c 144, c 296, c 347, c 85]) (by decide))
    have taken := ArrayOps.takeReads store helpers.infer.take helpers.infer.concat
      (live.request (bus := 197) (message := [c 130, c 347, c 137]) (by decide))
    have scope := Occur.npScopeA_of_request store helpers.scope helpers.infer.get names
      (live.request (bus := 196) (message := [c 137, c 174, k 0]) (by decide))
    have nested := Occur.npOccAny_of_request store helpers.occAny helpers.occ helpers.infer.get
      (Occur.indMemberReads_of_inventory store helpers.indMember injD) names indexNames_injective
      (live.request (bus := 182) (message := [c 137, c 75, k 0, k 0, k 0, k 1]) (by decide))
    obtain ⟨caps, stored, _, bound⟩ := source.ind (live.request (bus := 241) (message := [c 75,
      c 144, k 0, c 296, c 72, c 396, c 350, c 393, c 65, c 116]) (by decide))
    have telescope := (Tele.npPiAll_of_request store helpers.piAll helpers.infer.concat
      (declarationNames indexNames (formals (cell r.cur 72).val))
      (live.request (bus := 201) (message := [c 396, c 360, c 353, c 363]) (by decide))).1
    obtain ⟨u, sorted⟩ := sort_row store (declarationNames indexNames (formals (cell r.cur 72).val))
      live (start := 363) (by decide) (by decide)
    have enough := le28 (live.natBound (col := 72) (by decide)) (live.bound
      (s := ⟨c 28, (c 72 *ₑ k (-1)) +ₑ c 339, 405, 406⟩) (by decide) live.live)
      (right := cell r.cur 339) (by simp only [total]; grind)
    have levels : (Arrays.readLevels traces (cell r.cur 335)).length = (cell r.cur 339).val := by
      simpa [Arrays.readLevels] using (Infer.levelView store live (start := 335) (by decide)).length
    have inst := formerType_of_request store helpers p.original.large (n := (cell r.cur 72).val)
      (by simp only [total, levels]; exact enough) bound
      (live.request (bus := 174) (message := [c 396, c 335, c 384]) (by decide))
    have applied := Tele.npInstPis_of_request store helpers.instPis helpers.infer.concat
      helpers.infer.one names (live.request (bus := 203) (message := [c 137, c 384, c 375]) (by decide))
    obtain ⟨indices, count⟩ := Tele.npPiAll_of_request store helpers.piAll helpers.infer.concat names
      (live.request (bus := 201) (message := [c 375, c 341, c 289, c 320]) (by decide))
    have result := Infer.sort_at names store live (start := 320) (by decide) (by decide)
    have same := Compare.clEq_true store.batch helpers.levelEq (names := names)
      (Compare.bundleNames_injective p.original.large) (live.request (bus := 214)
        (message := [c 322, c 201, k 2]) (by decide))
    obtain ⟨ind, lvls, ds, np, ni, member, nc⟩ := reads.classes (live.request (bus := 232)
      (message := [c 75, c 144, c 82, c 296, c 335, c 137, c 347, c 341, k 0, c 89,
        c 147]) (by decide))
    have dstLen := (Occur.array_length store live (start := 137) (by decide)).1
    rw [show cell r.cur 141 = cell r.cur 347 from
      live.column (col := 141) (rhs := c 347) (by decide)] at dstLen
    have csLen := (Occur.array_length store live (start := 85) (by decide)).1
    simp only [total] at entry canon fresh container names' taken scope nested stored telescope
    simp only [total] at inst applied indices count ind lvls ds np ni member nc
    rcases entry with ⟨_, cls, slot⟩ | ⟨off, _⟩
    swap
    · exact ((by decide : (1 : F) ≠ 0) off).elim
    rw [opened] at canon
    have args : readTerms names D traces (cell r.cur 137) =
        ((readTerms names D traces (cell r.cur 123)).map
          (ConLeche.targetCanonParams w.params)).take (cell r.cur 347).val := by
      rw [← canon, readTerms, readTerms, taken, List.map_take]
    have listed : rows.ctors env (shape p w.sort) (cell r.cur 82).val = ctors := by
      simp only [ClassRows.ctors, member, show (0 : F).val = 0 from rfl, ind]
      rw [container]
      rfl
    have major : rows.major p.original.large env (shape p w.sort) w.params (cell r.cur 82).val =
        { ind := indexNames.constant (D.slot (cell r.cur 296))
          lvls := (Arrays.readLevels traces (cell r.cur 335)).map (level names)
          ds := ((readTerms names D traces (cell r.cur 123)).map
            (ConLeche.targetCanonParams w.params)).take (cell r.cur 347).val
          nPc := (cell r.cur 347).val
          nIdx := (readTerm names D traces (cell r.cur 375)).piBinders.1.length, ctors := ctors
          member := none, pfvs := w.params } := by
      rw [← args, indices, ← count]
      simp only [ClassRows.major, ind, lvls, ds, np, ni, member, listed]
      rfl
    refine ⟨_, ⟨_, slot, cls⟩, ?_, ?_⟩
    · rw [major]
      rw [args] at applied scope nested
      refine MajorLiteral.outside _ _ _ _ _ _ caps _ _ ?_ ?_ container ?_ ?_ ?_
        (by rw [ConLeche.mkFEnv_find?]; exact stored) ?_ (by rw [← inst]; exact applied)
        (by rw [indices]; exact result) (by rw [show (shape p w.sort).resSort = w.sort from rfl, sort]; exact same)
      · rw [List.findIdx?_eq_none_iff]
        intro x mem
        rw [beq_eq_false_iff_ne]
        rintro rfl
        exact Bool.noConfusion ((List.contains_iff_mem.mpr mem).symm.trans fresh)
      · change ConLeche.Name.num .anonymous _ ≠ _
        simp [ConLeche.quotName]
      · change (((readTerms names D traces (cell r.cur 123)).map _).take _).length = _
        rw [← args, List.length_map]
        exact dstLen
      · exact scope_all (fun x mem => by
          have := scope x (by simpa using mem)
          exact ⟨this.1, this.2.trans counts.ge⟩)
      · have inj : ∀ x, (1 : F) = Occur.bit x → x = true := by decide
        have yes := inj _ nested
        rw [show Occur.readNames names D traces (cell r.cur 75) = (shape p w.sort).memberNames by
          rw [Occur.readNames, block.slots, shape_memberNames]
          rfl] at yes
        exact yes
      · rw [ConLeche.formerDefHeaded, ConLeche.formerResSort, piResult_eq]
        change (match (readTerm (declarationNames indexNames (formals (cell r.cur 72).val)) D traces
          (cell r.cur 396)).piBinders.2 with | .sort s => some s | _ => none).isNone = false
        rw [telescope, sorted]
        rfl
    · rw [listed, nc, ← csLen]
      simpa using (congrArg List.length names').symm

end VLean.K.Nested.Classes
