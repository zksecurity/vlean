import Proof.K.Nested.Classes.Ihs

/-! The prefix layout read off the first recursor's type: one minor premise (`NpCRMinor`,
bus 335), an inductive's parameter count (`NpNPc`, bus 341) and the walk over the prefix
binders (`NpCRSlots`, bus 334), con-leche's `classReadMinor`, `classNPcOf` and
`classReadSlots`. -/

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

/-- What a unit NpCRMinor request says at slot `s` of the witness's layout. -/
def MinorMeaning (nP : Nat) (motPos : List Nat) (d : Nat) (dom : ConLeche.Expr)
    (slots : List ConLeche.ClassSlot) (s : Nat) : Prop :=
  ∃ cls C ihs, slots[s]? = some (.minor cls C ihs) ∧
    ConLeche.classReadMinor nP motPos d dom = some (.minor cls C ihs)

theorem npCRMinor_of_request (store : Store key params pvs heights traces events d)
    (reader : d.readLevels = Arrays.readLevels traces)
    (checked : checkInventory key = true) (helpers : HelperChecks key)
    (reads : HeaderReads events d traces b first p w rows slotClass) {mp dep dom s : F}
    (sent : ((335, [b, first, mp, dep, dom, s]), (1 : F)) ∈ events) :
    MinorMeaning p.original.numParams (positions d traces mp) dep.val
      (readTerm (blockNames p.original.large) d traces dom) w.read.slots s.val := by
  let names := blockNames p.original.large
  obtain ⟨m, among, r, live, message⟩ := provider_of_request store.batch
    (checkedBus checked (bus := 335) (rows := [crminor]) (by simp [buses])) (by decide) sent
  obtain rfl := List.mem_singleton.mp among
  change [_, _, _, _, _, _] = _ at message
  simp only [total, List.cons.injEq, and_true] at message
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := message
  
  obtain ⟨binders, count⟩ := Tele.npPiAll_of_request store helpers.piAll helpers.infer.concat names
    (live.request (bus := 201) (message := [c 101, c 234, c 240, c 247]) (by decide))
  have opened := Tele.npOpen_of_request store helpers.openPis helpers.infer.concat helpers.infer.one
    names (live.request (bus := 202) (message := [c 101, c 234, c 98, c 120, c 89]) (by decide))
  obtain ⟨head, args⟩ := spine_row store helpers.spine names
    (live.request (bus := 15) (message := [c 89, c 127, c 65]) (by decide))
  have counts : p.original.numParams = (cell r.cur 163).val := (reads.counts
    (live.request (bus := 222) (message := header 79 117 145) (by decide))).1
  obtain ⟨headVar, _⟩ := fvar_row store names live (start := 127) (by decide) (by decide)
  obtain ⟨above, value⟩ := sub_row (left := cell r.cur 163) (right := cell r.cur 129)
    (live.natBound (col := 163) (by decide))
    (live.bound (s := ⟨c 9, c 129 +ₑ (c 163 *ₑ k (-1)), 259, 260⟩) (by decide) live.live)
    (by simp only [total]; grind)
  have find := npFindN_of_request store checked helpers.infer.get (live.request (bus := 337)
    (message := [c 227, c 129 +ₑ (c 163 *ₑ k (-1)), k 0, c 86]) (by decide))
  have len : (positions d traces (cell r.cur 227)).length = (cell r.cur 231).val := by
    simpa [positions] using (Occur.array_length store live (start := 227) (by decide)).1
  have below := Instantiation.lt_of_split (live.natBound (col := 86) (by decide))
    (live.bound (s := ⟨c 9, (k (-1) +ₑ (c 86 *ₑ k (-1))) +ₑ c 231, 261, 262⟩)
      (by decide) live.live) (right := cell r.cur 231) (by simp only [total]; grind)
  have cls := classOf_found (counts ▸ above) (counts ▸ value) find
  rw [ite_eq_right (by simp only [len, total]; omega)] at cls
  obtain ⟨_, last⟩ := last_row store names live (start := 65) (by decide) (by decide)
  obtain ⟨headLast, _⟩ := spine_row store helpers.spine names
    (live.request (bus := 15) (message := [c 68, c 136, c 72]) (by decide))
  have ctor := const_row store reader names live (start := 136) (by decide) (by decide)
  have entry := reads.slots (live.request (bus := 230) (message := [c 79, c 117, c 256, k 0,
    c 197, c 221, c 110, c 86, c 138, c 237]) (by decide))
  have hyps := npCRIh_of_request store checked helpers reads (live.request (bus := 336)
    (message := [c 79, c 117, c 227, c 98, c 120, k 0, c 256, k 0]) (by decide))
  simp only [total] at binders count opened head args headLast cls entry hyps
  rcases entry with ⟨off, _⟩ | ⟨_, ihs, _, slot⟩
  · exact ((by decide : (0 : F) ≠ 1) off).elim
  refine ⟨_, _, ihs, slot, ?_⟩
  have collected := hyps _ _ _ slot
  simp only [show (0 : F).val = 0 from rfl, ihsFrom, List.drop_zero] at collected
  subst names
  unfold ConLeche.classReadMinor
  simp only [binders, ← count, opened, head, headVar, cls, args, last, headLast, ctor,
    Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  rw [← collected]
  rfl

theorem shape_memberNames (p : PublicBlock) (sort : ConLeche.Level) :
    (shape p sort).memberNames =
      (p.original.members.map (·.former.index)).map indexNames.constant := by
  simp [ConLeche.BlockShape.memberNames, shape, encodeConstant]

theorem indexNames_injective : Function.Injective indexNames.constant :=
  fun _ _ h => (ConLeche.Name.num.inj h).2

/-- A unit membership request against the block key is membership in the block's names. -/
theorem member_of_request (store : Store key params pvs heights traces events d)
    (helpers : HelperChecks key) (injective : Function.Injective d.slot) (sort : ConLeche.Level)
    (block : BlockArray d traces b p) {i : F} {t : Bool}
    (sent : ((46, [i, b, Occur.bit t]), (1 : F)) ∈ events) :
    (shape p sort).memberNames.contains (indexNames.constant (d.slot i)) = t := by
  have read := (Occur.membership_of_inventory store helpers.indMember injective sent).1
  rw [block.slots] at read
  have inj : ∀ x y, Occur.bit x = Occur.bit y → x = y := by decide
  rw [inj _ _ read, shape_memberNames, Bool.eq_iff_iff]
  simp [indexNames_injective.eq_iff]

/-- A unit NpNPc request reads con-leche's `classNPcOf` at the source view. -/
theorem npNPc_of_request (store : Store key params pvs heights traces events d)
    (checked : checkInventory key = true) (helpers : HelperChecks key)
    (injective : Function.Injective d.slot) {env : ConLeche.Env} (sort : ConLeche.Level)
    (reads : HeaderReads events d traces b first p w rows slotClass)
    (source : SourceReads events d traces b first env) (block : BlockArray d traces b p) {i n : F}
    (sent : ((341, [b, first, i, n]), (1 : F)) ∈ events) :
    n.val = ConLeche.classNPcOf (shape p sort) (ConLeche.mkFEnv env)
      (indexNames.constant (d.slot i)) := by
  have members : ∀ {i : F} {t : Bool}, ((46, [i, b, Occur.bit t]), (1 : F)) ∈ events →
      (shape p sort).memberNames.contains (indexNames.constant (d.slot i)) = t :=
    member_of_request store helpers injective sort block
  obtain ⟨m, among, r, live, message⟩ := provider_of_request store.batch
    (checkedBus checked (bus := 341) (rows := [npcMember, npcInd, npcOtherKind]) (by simp [buses]))
    (by decide) sent
  simp only [List.mem_cons, List.not_mem_nil, or_false] at among
  rcases among with rfl | rfl | rfl
  all_goals
    change [_, _, _, _] = _ at message
    simp only [total, List.cons.injEq, and_true] at message
    obtain ⟨rfl, rfl, rfl, rfl⟩ := message
  · have inside := members (t := true) (live.request (bus := 46) (message := [c 127, c 65, k 1])
      (by decide))
    simp only [total] at inside
    have counts : p.original.numParams = (cell r.cur 93).val := (reads.counts
      (live.request (bus := 222) (message := header 65 72 75) (by decide))).1
    rw [ConLeche.classNPcOf, inside, ite_eq_left rfl, ← counts]
    rfl
  · have outside := members (t := false) (live.request (bus := 46) (message := [c 92, c 75, k 0])
      (by decide))
    simp only [total] at outside
    obtain ⟨caps, found, count, _⟩ := source.ind (live.request (bus := 241) (message := [c 75,
      c 89, k 0, c 92, c 72, c 122, c 119, c 116, c 65, c 82]) (by decide))
    simp only [total] at found count
    rw [ConLeche.classNPcOf, outside]
    simp only [ConLeche.mkFEnv_find?, found, count, Bool.false_eq_true, ite_false]
  · have outside := members (t := false) (live.request (bus := 46) (message := [c 75, c 65, k 0])
      (by decide))
    simp only [total] at outside
    have none := source.notInd (live.request (bus := 244)
      (message := [c 65, c 72, c 75, k 0]) (by decide))
    simp only [total] at none
    rw [ConLeche.classNPcOf, outside]
    simp only [ConLeche.mkFEnv_find?, Bool.false_eq_true, ite_false]
    rfl

/-- What a unit NpCRSlots request says from slot `s` on: con-leche reads the remaining `n`
binders as the witness's remaining slots, and the class column of every further motive is
its ordinal, counted from the motives already seen. -/
def SlotsMeaning (nPc : ConLeche.Name → Nat) (nP : Nat) (slotClass : Nat → Nat)
    (slots : List ConLeche.ClassSlot) (n : Nat) (motPos : List Nat) (d : Nat) (e : ConLeche.Expr)
    (s : Nat) : Prop :=
  s + n = slots.length ∧ ConLeche.classReadSlots nPc nP n motPos d e = some (slots.drop s) ∧
    ∀ i key, s ≤ i → slots[i]? = some (.motive key) →
      slotClass i = motPos.length +
        (((slots.take i).drop s).filter (fun x => !x.isMinor)).length

/-- One binder of `classReadSlots`, against the witness's slot `s`. -/
theorem SlotsMeaning.step {nPc : ConLeche.Name → Nat} {nP : Nat} {slotClass : Nat → Nat}
    {slots : List ConLeche.ClassSlot} {n d s : Nat} {motPos motPos' : List Nat}
    {e body : ConLeche.Expr} {slot : ConLeche.ClassSlot} (hit : slots[s]? = some slot)
    (own : ∀ key, slot = .motive key → slotClass s = motPos.length)
    (count : motPos'.length = motPos.length + (!slot.isMinor).toNat)
    (read : ConLeche.classReadSlots nPc nP (n + 1) motPos d e =
      (ConLeche.classReadSlots nPc nP n motPos' (d + 1) body).map (slot :: ·))
    (rest : SlotsMeaning nPc nP slotClass slots n motPos' (d + 1) body (s + 1)) :
    SlotsMeaning nPc nP slotClass slots (n + 1) motPos d e s := by
  obtain ⟨len, reads, classes⟩ := rest
  obtain ⟨inside, entry⟩ := List.getElem?_eq_some_iff.mp hit
  refine ⟨by omega, ?_, ?_⟩
  · rw [read, reads, List.drop_eq_getElem_cons inside, entry]
    rfl
  · intro i key le at_i
    rcases Nat.eq_or_lt_of_le le with rfl | lt
    · rw [hit, Option.some.injEq] at at_i
      simp [own key at_i, List.drop_eq_nil_of_le (List.length_take_le _ _)]
    · have shorter : s < (slots.take i).length := by
        have := (List.getElem?_eq_some_iff.mp at_i).1
        simp only [List.length_take]
        omega
      rw [classes i key lt at_i, count, List.drop_eq_getElem_cons shorter, List.getElem_take, entry,
        List.filter_cons]
      cases slot.isMinor <;> simp [Nat.add_assoc, Nat.add_comm]

set_option maxHeartbeats 1000000 in
/-- A unit NpCRSlots request reads the remaining prefix binders as con-leche does. -/
theorem npCRSlots_of_request (store : Store key params pvs heights traces events d)
    (reader : d.readLevels = Arrays.readLevels traces)
    (checked : checkInventory key = true) (helpers : HelperChecks key)
    (injective : Function.Injective d.slot) {env : ConLeche.Env} (sort : ConLeche.Level)
    (reads : HeaderReads events d traces b first p w rows slotClass)
    (source : SourceReads events d traces b first env) (block : BlockArray d traces b p)
    {n mp dep e s : F} (sent : ((334, [b, first, n, mp, dep, e, s]), (1 : F)) ∈ events) :
    SlotsMeaning (ConLeche.classNPcOf (shape p sort) (ConLeche.mkFEnv env)) p.original.numParams
      slotClass w.read.slots n.val (positions d traces mp) dep.val
      (readTerm (blockNames p.original.large) d traces e) s.val := by
  let names := blockNames p.original.large
  induction rank : n.val using Nat.strong_induction_on generalizing n mp dep e s with
  | ind _ ih =>
    subst rank
    obtain ⟨m, among, r, live, message⟩ := provider_of_request store.batch
      (checkedBus checked (bus := 334) (rows := [crslotsNil, crslotsMotive, crslotsMinor])
        (by simp [buses])) (by decide) sent
    simp only [List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl | rfl
    all_goals
      change [_, _, _, _, _, _, _] = _ at message
      simp only [total, List.cons.injEq, and_true] at message
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := message
    · have len : w.read.slots.length = (cell r.cur 114).val := (reads.counts
        (live.request (bus := 222) (message := header 65 84 87) (by decide))).2.2.2.2.2.1
      rw [← show cell r.cur 146 = cell r.cur 114 from
        live.column (col := 146) (rhs := c 114) (by decide)] at len
      refine ⟨by simp [len], ?_, ?_⟩
      · rw [← len, List.drop_length]
        rfl
      · intro i key le hit
        have := (List.getElem?_eq_some_iff.mp hit).1
        omega
    · have piShape := Infer.forall_at names store live (start := 147) (dom := 131) (body := 79)
        (by decide) (by decide) (by decide) (by decide)
      have binders := (Tele.npPiAll_of_request store helpers.piAll helpers.infer.concat names
        (live.request (bus := 201) (message := [c 131, c 229, c 97, c 255]) (by decide))).1
      have opener := (fvar_row store names live (start := 159) (by decide) (by decide)).1
      rw [show cell r.cur 161 = cell r.cur 128 from
          live.column (col := 161) (rhs := c 128) (by decide),
        show cell r.cur 162 = cell r.cur 131 from
          live.column (col := 162) (rhs := c 131) (by decide)] at opener
      have opened := Shift.npInst1_of_request store helpers.infer.one names
        (live.request (bus := 165) (message := [c 79, c 159, k 0, c 88]) (by decide))
      obtain ⟨u, sorted⟩ := sort_row store names live (start := 255) (by decide) (by decide)
      obtain ⟨_, last⟩ := last_row store names live (start := 97) (by decide) (by decide)
      obtain ⟨headLast, args⟩ := spine_row store helpers.spine names
        (live.request (bus := 15) (message := [c 100, c 168, c 65]) (by decide))
      have head := const_row store reader names live (start := 168) (by decide) (by decide)
      have npc := npNPc_of_request store checked helpers injective sort reads source block
        (live.request (bus := 341) (message := [c 72, c 156, c 170, c 252]) (by decide))
      have taken := ArrayOps.takeReads store helpers.infer.take helpers.infer.concat
        (live.request (bus := 197) (message := [c 65, c 252, c 140]) (by decide))
      have counts : p.original.numParams = (cell r.cur 195).val := (reads.counts
        (live.request (bus := 222) (message := header 72 156 177) (by decide))).1
      have entry := reads.slots (live.request (bus := 230) (message := [c 72, c 156, c 264, k 1,
        c 170, c 171, c 140, c 236, c 104, c 249]) (by decide))
      obtain ⟨_, value⟩ := sub_row (left := cell r.cur 195) (right := cell r.cur 128)
        (live.natBound (col := 195) (by decide))
        (live.bound (s := ⟨c 14, c 128 +ₑ (c 195 *ₑ k (-1)), 278, 279⟩) (by decide) live.live)
        (by simp only [total]; grind)
      obtain ⟨positive, pred⟩ := sub_row (left := 1) (right := cell r.cur 246) (by decide)
        (live.bound (s := ⟨c 14, k (-1) +ₑ c 246, 276, 277⟩) (by decide) live.live)
        (by simp only [total]; grind)
      have len : (positions d traces (cell r.cur 232)).length = (cell r.cur 236).val := by
        simpa [positions] using (Occur.array_length store live (start := 232) (by decide)).1
      have grown : positions d traces (cell r.cur 239) = positions d traces (cell r.cur 232) ++
          [(cell r.cur 128).val - p.original.numParams] := by
        have snoc := snoc_row store live (start := 239) (prior := 232) (entry := 267)
          (by decide) (by decide) (by decide) (by decide)
        rw [bvar_row store live (start := 267) (by decide) (by decide),
          show cell r.cur (269) = total params r (c 128 +ₑ (c 195 *ₑ k (-1))) from
            live.column (col := 269) (rhs := c 128 +ₑ (c 195 *ₑ k (-1))) (by decide)] at snoc
        unfold positions
        rw [snoc, List.map_append, List.map_cons, List.map_nil, positionCode, counts]
        exact congrArg (fun i => _ ++ [i]) value
      have nextS := valAddOne (live.natBound (col := 264) (by decide))
      have nextD := valAddOne (live.natBound (col := 128) (by decide))
      have rest := ih _ (by simp only [total] at pred ⊢; rw [pred]; change 1 ≤ _ at positive; omega)
        (live.request (bus := 334) (message := [c 72, c 156, k (-1) +ₑ c 246, c 239,
          k 1 +ₑ c 128, c 88, k 1 +ₑ c 264]) (by decide)) rfl
      simp only [total] at binders opened headLast args npc taken entry pred rest
      rcases entry with ⟨_, cls, slot⟩ | ⟨off, _⟩
      swap
      · exact ((by decide : (1 : F) ≠ 0) off).elim
      rw [pred, nextS, nextD, grown] at rest
      change 1 ≤ (cell r.cur 246).val at positive
      rw [show (cell r.cur 246).val = (cell r.cur 246).val - 1 + 1 by omega]
      refine rest.step slot (fun _ _ => by rw [cls, len]) (by simp [ConLeche.ClassSlot.isMinor]) ?_
      rw [piShape, ConLeche.classReadSlots]
      subst names
      simp only [piResult_eq, binders, sorted, last, headLast, head, args, opened, opener,
        Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_eq_bind,
        Function.comp_def]
      rw [show readTerms (blockNames p.original.large) d traces (cell r.cur 140) =
        (readTerms (blockNames p.original.large) d traces (cell r.cur 65)).take
          (ConLeche.classNPcOf (shape p sort) (ConLeche.mkFEnv env)
            ((blockNames p.original.large).constant (d.slot (cell r.cur 170)))) by
        rw [readTerms, taken, npc, List.map_take]
        rfl]
      rfl
    · have piShape := Infer.forall_at names store live (start := 109) (dom := 100) (body := 72)
        (by decide) (by decide) (by decide) (by decide)
      have binders := (Tele.npPiAll_of_request store helpers.piAll helpers.infer.concat names
        (live.request (bus := 201) (message := [c 100, c 130, c 90, c 143]) (by decide))).1
      have opener := (fvar_row store names live (start := 121) (by decide) (by decide)).1
      rw [show cell r.cur 123 = cell r.cur 97 from
          live.column (col := 123) (rhs := c 97) (by decide),
        show cell r.cur 124 = cell r.cur 100 from
          live.column (col := 124) (rhs := c 100) (by decide)] at opener
      have opened := Shift.npInst1_of_request store helpers.infer.one names
        (live.request (bus := 165) (message := [c 72, c 121, k 0, c 81]) (by decide))
      have tag := nonzero_row live (value := k (-2) +ₑ c 144) (flag := 157) (inverse := 158)
        (by decide) (by decide)
      have unsorted := not_sort_row store names live (start := 143) (by decide) (by
        intro two
        exact tag (by simp only [total, two]; decide))
      obtain ⟨cls, C, ihs, slot, minor⟩ := npCRMinor_of_request store reader checked helpers reads
        (live.request (bus := 335) (message := [c 65, c 118, c 133, c 97, c 100, c 152])
          (by decide))
      obtain ⟨positive, pred⟩ := sub_row (left := 1) (right := cell r.cur 140) (by decide)
        (live.bound (s := ⟨c 15, k (-1) +ₑ c 140, 155, 156⟩) (by decide) live.live)
        (by simp only [total]; grind)
      have nextS := valAddOne (live.natBound (col := 152) (by decide))
      have nextD := valAddOne (live.natBound (col := 97) (by decide))
      have rest := ih _ (by simp only [total] at pred ⊢; rw [pred]; change 1 ≤ _ at positive; omega)
        (live.request (bus := 334) (message := [c 65, c 118, k (-1) +ₑ c 140, c 133,
          k 1 +ₑ c 97, c 81, k 1 +ₑ c 152]) (by decide)) rfl
      simp only [total] at binders opened minor slot pred rest
      rw [pred, nextS, nextD] at rest
      change 1 ≤ (cell r.cur 140).val at positive
      rw [show (cell r.cur 140).val = (cell r.cur 140).val - 1 + 1 by omega]
      refine rest.step slot (fun _ h => nomatch h) (by simp [ConLeche.ClassSlot.isMinor]) ?_
      rw [piShape, ConLeche.classReadSlots]
      subst names
      simp only [piResult_eq, binders, minor, opened, opener,
        Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_eq_bind,
        Function.comp_def]
      rfl

end VLean.K.Nested.Classes
