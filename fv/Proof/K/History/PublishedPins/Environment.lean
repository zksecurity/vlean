import Proof.K.History.PublishedPins.Names
import Proof.TermAdmission.HistoryNames

/-! Read the literal and quotient columns at a named entry of an admitted
history. Freshness keeps later declarations from replacing these columns. -/

set_option autoImplicit false
namespace VLean.K.History.PublishedPins
open Core Core.Admission Core.Families Core.Families.Nested TermAdmission

structure SlotPins (env : Environment) (i : Nat) (name : ConLeche.Name) : Prop where
  nat : name = ConLeche.natName → env.natAddress i = true
  zero : name = ConLeche.natZeroName → env.natCtorAddress i = some false
  succ : name = ConLeche.natSuccName → env.natCtorAddress i = some true
  boolTrue : name = ConLeche.boolTrueName → env.boolCtorAddress i = some true
  boolFalse : name = ConLeche.boolFalseName → env.boolCtorAddress i = some false
  string : name = ConLeche.stringName → env.stringAddress i = some .stringType
  ofList : name = ConLeche.stringOfListName → env.stringAddress i = some .ofList
  char : name = ConLeche.charName → env.stringAddress i = some .charType
  charOfNat : name = ConLeche.charOfNatName → env.stringAddress i = some .charOfNat
  listNil : name = ConLeche.listNilName → env.stringAddress i = some .listNil
  listCons : name = ConLeche.listConsName → env.stringAddress i = some .listCons
  quotMk : name = ConLeche.quotMkName → env.quotAddress i = some .mk
  quotLift : name = ConLeche.quotLiftName → env.quotAddress i = some .lift
  quotInd : name = ConLeche.quotIndName → env.quotAddress i = some .ind

private theorem SlotPins.of_columns {before after : Environment} {i : Nat} {name : ConLeche.Name}
    (pins : SlotPins before i name)
    (nat : after.natAddress i = before.natAddress i)
    (ctor : after.natCtorAddress i = before.natCtorAddress i)
    (bool : after.boolCtorAddress i = before.boolCtorAddress i)
    (string : after.stringAddress i = before.stringAddress i)
    (quot : after.quotAddress i = before.quotAddress i) : SlotPins after i name := by
  exact ⟨fun h => nat.trans (pins.nat h), fun h => ctor.trans (pins.zero h),
    fun h => ctor.trans (pins.succ h), fun h => bool.trans (pins.boolTrue h),
    fun h => bool.trans (pins.boolFalse h), fun h => string.trans (pins.string h),
    fun h => string.trans (pins.ofList h), fun h => string.trans (pins.char h),
    fun h => string.trans (pins.charOfNat h),
    fun h => string.trans (pins.listNil h), fun h => string.trans (pins.listCons h),
    fun h => quot.trans (pins.quotMk h), fun h => quot.trans (pins.quotLift h),
    fun h => quot.trans (pins.quotInd h)⟩

private theorem absent_pins {env : Environment} {i : Nat} {name : ConLeche.Name}
    (absent : name ∉ familyNames ++ pointNames ++ quotientNames) : SlotPins env i name := by
  constructor <;> (rintro rfl; exact (absent (by decide)).elim)

private theorem fresh_ne_entry {prior : List Declaration} {before : Context}
    (prev : Admits prior before) {i j : Nat} {name : ConLeche.Name}
    (old : (i, name) ∈ historyEntries prior) (fresh : Fresh before j) : i ≠ j := by
  rintro rfl
  obtain ⟨u, t, q, typed⟩ := (typeInHistory prev i).mpr ⟨name, old⟩
  exact fresh u t q typed

private theorem point_pins {prior : List Declaration} {before : Context} {d : Point}
    (auth : d.name ∈ Reserved.protectedNames →
      Reserved.pointMatchesWithAutoParam (nestedBlocks prior) (canonical prior) d = true) :
    SlotPins (publishPoint before d).1 d.index d.name := by
  have excluded := point_name_exclusion auth
  constructor
  case ofList => intro named; simp [publishPoint, publish, named]
  case charOfNat =>
    intro named
    have ne : ConLeche.charOfNatName ≠ ConLeche.stringOfListName := by decide
    simp [publishPoint, publish, named, ne]
  all_goals
    intro named
    exact (excluded (named ▸ (by decide))).elim

private theorem quotient_pins {before : Context} (d : QuotientEntry) :
    SlotPins (publishQuotient before d).1 d.index (QuotientPackage.memberName d.part) := by
  cases part : d.part <;> constructor <;>
    simp [publishQuotient, publish, part, QuotientPackage.memberName, ConLeche.quotName,
      ConLeche.quotMkName, ConLeche.quotLiftName, ConLeche.quotIndName, ConLeche.natName,
      ConLeche.natZeroName, ConLeche.natSuccName, ConLeche.stringName,
      ConLeche.stringOfListName, ConLeche.charOfNatName, ConLeche.charName,
      ConLeche.listNilName, ConLeche.listConsName, ConLeche.listName,
      ConLeche.boolTrueName, ConLeche.boolFalseName, ConLeche.boolName]

private theorem roles_at_entry {h : Reserved.History} {b : Block} {e : Entry}
    (mem : e ∈ b.entries) (matched : Reserved.blockMatches h b = true)
    (protectedName : e.constant.name ∈ Reserved.protectedNames) :
    Reserved.roles h b e.position =
      let n := e.constant.name
      some { natAddress := n == ConLeche.natName
             natCtorAddress := if n == ConLeche.natZeroName then some false else
               if n == ConLeche.natSuccName then some true else none
             natOpClass := if n == ConLeche.natSuccName then 15 else 0
             boolCtorAddress := if n == ConLeche.boolTrueName then some true else
               if n == ConLeche.boolFalseName then some false else none
             stringAddress := [StringPin.stringType, .listNil, .listCons, .charType].find?
               (fun p => n == stringName p) } := by
  simp only [Block.entries, Block.formers, Block.constructors, Block.recursors, List.mem_append,
    List.mem_map, List.mem_flatMap] at mem
  rcases mem with (⟨⟨m, j⟩, hm, rfl⟩ | ⟨⟨m, j⟩, hm, ⟨⟨c, k⟩, hc, rfl⟩⟩) | ⟨⟨m, j⟩, hm, rfl⟩
  · simp [Reserved.roles, List.mk_mem_zipIdx_iff_getElem?.mp hm, matched, protectedName]
  · simp [Reserved.roles, List.mk_mem_zipIdx_iff_getElem?.mp hm,
      List.mk_mem_zipIdx_iff_getElem?.mp hc, matched, protectedName]
  · simp [Reserved.roles, List.mk_mem_zipIdx_iff_getElem?.mp hm, matched, protectedName]

private theorem family_pins {prior : List Declaration} {before after : Context} {b : Block}
    (auth : ∀ e ∈ b.entries, e.constant.name ∈ Reserved.protectedNames →
      Reserved.blockMatches (canonical prior) b = true)
    (step : FamilyStep (Reserved.roles (canonical prior)) (Reserved.annotations (canonical prior))
      before b after) {i : Nat} {e : Entry} (found : b.entries.find? (fun v => v.constant.index == i) = some e) :
    SlotPins (published (Reserved.roles (canonical prior)) before b).1 i e.constant.name := by
  have mem := List.mem_of_find?_eq_some found
  constructor
  all_goals
    intro named
    have reserved : e.constant.name ∈ Reserved.protectedNames := named ▸ (by decide)
    have matched := auth e mem reserved
    first
      | exact (family_name_exclusion step matched mem (named ▸ (by decide))).elim
      | have roles := roles_at_entry mem matched reserved
        simp only [published, withTypes, found, Option.map_some, Option.getD_some]
        rw [roles, named]
        rfl

theorem slotPins_of_history {ds : List Declaration} {Γ : Context} (ok : Admits ds Γ)
    {i : Nat} {name : ConLeche.Name} (present : (i, name) ∈ historyEntries ds) :
    SlotPins Γ.1 i name := by
  induction ok with
  | empty => contradiction
  | @point prior before after d prev _ step ih =>
    cases step with
    | admit fresh auth =>
      rcases List.mem_append.mp present with now | old
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp now)
        exact point_pins auth
      · have off := fresh_ne_entry prev old fresh
        apply (ih old).of_columns <;> simp [publishPoint, publish, off]
  | @quotient prior before after d prev _ step ih =>
    cases step with
    | admit fresh =>
      rcases List.mem_append.mp present with now | old
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp now)
        exact quotient_pins d
      · have off := fresh_ne_entry prev old fresh
        cases part : d.part <;> apply (ih old).of_columns <;> simp [publishQuotient, publish, part, off]
  | @family prior before after b prev fresh names auth step ih =>
    rw [familyResult step]
    rcases List.mem_append.mp present with now | old
    · obtain ⟨e, mem, named⟩ := List.mem_map.mp now
      have atIndex : e.constant.index = i := congrArg Prod.fst named
      cases found : b.entries.find? (fun v => v.constant.index == i) with
      | none => exact (List.find?_eq_none.mp found e mem (beq_iff_eq.mpr atIndex)).elim
      | some v =>
        have vMem := List.mem_of_find?_eq_some found
        have vIndex : v.constant.index = i :=
          beq_iff_eq.mp (List.find?_some (p := fun c : Entry => c.constant.index == i) found)
        have run := Admits.family prev fresh names auth step
        have vEntry : (i, v.constant.name) ∈ historyEntries (.family b :: prior) :=
          List.mem_append_left _ (List.mem_map.mpr ⟨v, vMem, Prod.ext vIndex rfl⟩)
        have vName := (inputNameAt run vEntry).symm.trans (inputNameAt run present)
        exact vName ▸ family_pins auth step found
    · have off : b.entries.find? (fun e => e.constant.index == i) = none :=
        List.find?_eq_none.mpr fun e mem hit =>
          fresh_ne_entry prev old (fresh e mem) (beq_iff_eq.mp hit).symm
      apply (ih old).of_columns <;> simp [published, withTypes, off]
  | @nested prior before after p src w prev _ unprotected step ih =>
    rw [step.publication]
    rcases List.mem_append.mp present with now | old
    · obtain ⟨c, mem, named⟩ := List.mem_map.mp now
      have cName : c.name = name := congrArg Prod.snd named
      exact absent_pins (fun reserved => unprotected c mem (cName ▸ protectedName reserved))
    · have off : ∀ c ∈ p.constants, i ≠ c.index :=
        fun c mem => fresh_ne_entry prev old (nestedFresh step mem)
      have aux : p.auxiliary.find? (fun r => r.constant.index == i) = none :=
        List.find?_eq_none.mpr fun r mem hit =>
          off r.constant (List.mem_append_right _ (List.mem_map_of_mem mem)) (beq_iff_eq.mp hit).symm
      have original : p.original.entries.find? (fun e => e.constant.index == i) = none :=
        List.find?_eq_none.mpr fun e mem hit =>
          off e.constant (List.mem_append_left _ (List.mem_map_of_mem mem)) (beq_iff_eq.mp hit).symm
      apply (ih old).of_columns <;>
        simp [PublicBlock.published, PublicBlock.auxTypes, published, withTypes, aux, original]

end VLean.K.History.PublishedPins
