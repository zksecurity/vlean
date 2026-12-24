import Proof.K.Judgment.LiteralTyping.Reads

/-! The natural and string literal cases of the simultaneous K judgment
induction. A literal row types its subject at the pinned constant `Nat` or
`String`. The constructors that the literal can expand to are declared at
smaller ranks, at the addresses of their own signed setup digests. -/

set_option autoImplicit false
namespace VLean.K.Judgment.LiteralTyping
open Swirl Core Core.Families Expressions JudgmentRouting
open Application (Store)
local notation "c" => Swirl.Expr.cur

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {Γ : Context} {r : Frame} {air : Nat}
  {route : Route} {a : Air} {trace : Trace} {pv : Array F} {j : Nat} {out : List Event}
  {x y rank : F}

private theorem natTyping (h : Rule.Active (natShape.layout air) params events r)
    (ranks : Constants.checkDeclarationRanks key = true)
    (store : Store key params pvs heights traces events d)
    (levels : ∀ i, d.readLevels i = (Arrays.Kind.level.read traces i).map d.readLevel)
    (bounded : ReadsNatBounded d traces events)
    (nat : ReadsNatPin params d Γ.1 events)
    (ctors : ReadsNatCtorPins params d Γ.1 events)
    (decl : Constants.ReadsConstType key params pvs traces events d Γ (cell r.cur 106).val)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ (cell r.cur 106).val) :
    Check Γ.1 Γ.2 (readExpr d traces (cell r.cur 34)) (readExpr d traces (cell r.cur 1)) ∧
    Infer Γ.1 Γ.2 (readExpr d traces (cell r.cur 34)) (readExpr d traces (cell r.cur 1)) := by
  obtain ⟨n, literal⟩ : ∃ n, readExpr d traces (cell r.cur 34) = .natLit n :=
    Shape.natLiteral h store rfl
  have result : readExpr d traces (cell r.cur 1) = .const (d.slot (cell r.cur 10)) [] :=
    Shape.result h store levels
  have closed : closedPair (readExpr d traces (cell r.cur 34)) (readExpr d traces (cell r.cur 1)) :=
    h.closed store
  have request : ((102, [cell r.cur 34]), (1 : F)) ∈ events :=
    h.checked.requestAt (bus := 102) (cols := [34]) (gate := c 0)
      (by simp [Shape.layout, Rule.Layout.reqs, natShape]) h.checked.live
  have valid := bounded request literal
  have type := Shape.member h (m := natType) (by simp [Shape.members, natShape])
  have zero := Shape.member h (m := natZero) (by simp [Shape.members, natShape])
  have succ := Shape.member h (m := natSucc) (by simp [Shape.members, natShape])
  have declared : Γ.1.constType (d.slot (cell r.cur 10)) 0 (readExpr d traces (cell r.cur 91))
      (cell r.cur 121).val := type.constType store.batch ranks decl ih
  have address : Γ.1.natAddress (d.slot (cell r.cur 10)) = true := nat.read type.address declared
  have support : NatSlots Γ.1 :=
    ⟨zero.natCtorSlot store.batch ranks decl ih rfl ctors.zero,
      succ.natCtorSlot store.batch ranks decl ih rfl ctors.succ⟩
  rw [literal, result] at closed ⊢
  exact ⟨Recursive.baseFull (.check_nat n _ _ _ valid address declared support closed),
    Recursive.baseFull (.infer_nat n _ _ _ valid address declared support closed)⟩

private theorem stringTyping (h : Rule.Active (stringShape.layout air) params events r)
    (ranks : Constants.checkDeclarationRanks key = true)
    (store : Store key params pvs heights traces events d)
    (levels : ∀ i, d.readLevels i = (Arrays.Kind.level.read traces i).map d.readLevel)
    (ctors : ReadsNatCtorPins params d Γ.1 events)
    (pins : ReadsStringPins params d Γ.1 events)
    (types : ReadsSlotType Γ.1 d traces events)
    (decl : Constants.ReadsConstType key params pvs traces events d Γ (cell r.cur 202).val)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ (cell r.cur 202).val) :
    Check Γ.1 Γ.2 (readExpr d traces (cell r.cur 58)) (readExpr d traces (cell r.cur 1)) ∧
    Infer Γ.1 Γ.2 (readExpr d traces (cell r.cur 58)) (readExpr d traces (cell r.cur 1)) := by
  obtain ⟨str, literal⟩ : ∃ str, readExpr d traces (cell r.cur 58) = .strLit str :=
    Shape.strLiteral h store rfl
  have result : readExpr d traces (cell r.cur 1) = .const (d.slot (cell r.cur 10)) [] :=
    Shape.result h store levels
  have closed : closedPair (readExpr d traces (cell r.cur 58)) (readExpr d traces (cell r.cur 1)) :=
    h.closed store
  have type := Shape.member h (m := stringType) (by simp [Shape.members, stringShape])
  have zero := Shape.member h (m := stringZero) (by simp [Shape.members, stringShape])
  have succ := Shape.member h (m := stringSucc) (by simp [Shape.members, stringShape])
  have ofList := Shape.member h (m := stringOfList) (by simp [Shape.members, stringShape])
  have listNil := Shape.member h (m := stringListNil) (by simp [Shape.members, stringShape])
  have listCons := Shape.member h (m := stringListCons) (by simp [Shape.members, stringShape])
  have charOfNat := Shape.member h (m := stringCharOfNat) (by simp [Shape.members, stringShape])
  have declared : Γ.1.constType (d.slot (cell r.cur 10)) 0 (readExpr d traces (cell r.cur 187))
      (cell r.cur 217).val := type.constType store.batch ranks decl ih
  have address : Γ.1.stringAddress (d.slot (cell r.cur 10)) = some .stringType :=
    pins.string.read type.address declared
  have support : StringSlots Γ.1 :=
    ⟨⟨zero.natCtorSlot store.batch ranks decl ih rfl ctors.zero,
        succ.natCtorSlot store.batch ranks decl ih rfl ctors.succ⟩,
      ofList.stringSlot store.batch ranks decl ih types rfl pins.ofList,
      listNil.stringSlot store.batch ranks decl ih types rfl pins.listNil,
      listCons.stringSlot store.batch ranks decl ih types rfl pins.listCons,
      charOfNat.stringSlot store.batch ranks decl ih types rfl pins.charOfNat⟩
  rw [literal, result] at closed ⊢
  exact ⟨Recursive.baseFull (.check_string str _ _ _ address declared support closed),
    Recursive.baseFull (.infer_string str _ _ _ address declared support closed)⟩

private theorem listed_134 :
    ∀ t ∈ routes, t.air = 134 → t = stringShape.route 134 51 18 298 := by
  intro t mem selected
  have member : t ∈ routes.filter (fun u => u.air == 134) :=
    List.mem_filter.mpr ⟨mem, by simpa using selected⟩
  change t ∈ [_] at member
  exact List.mem_singleton.mp member

private theorem listed_135 :
    ∀ t ∈ routes, t.air = 135 → t = natShape.route 135 27 18 150 := by
  intro t mem selected
  have member : t ∈ routes.filter (fun u => u.air == 135) :=
    List.mem_filter.mpr ⟨mem, by simpa using selected⟩
  change t ∈ [_] at member
  exact List.mem_singleton.mp member

private theorem listed_144 :
    ∀ t ∈ routes, t.air = 144 → t = stringShape.route 144 51 19 298 := by
  intro t mem selected
  have member : t ∈ routes.filter (fun u => u.air == 144) :=
    List.mem_filter.mpr ⟨mem, by simpa using selected⟩
  change t ∈ [_] at member
  exact List.mem_singleton.mp member

private theorem listed_145 :
    ∀ t ∈ routes, t.air = 145 → t = natShape.route 145 27 19 150 := by
  intro t mem selected
  have member : t ∈ routes.filter (fun u => u.air == 145) :=
    List.mem_filter.mpr ⟨mem, by simpa using selected⟩
  change t ∈ [_] at member
  exact List.mem_singleton.mp member

/-- AIR 134 checks a string literal at the pinned constant `String`. -/
theorem check_string_row (inventory : checkInventory key = true)
    (ranks : Constants.checkDeclarationRanks key = true)
    (routing : Routing key params pvs traces events)
    (store : Store key params pvs heights traces events d)
    (levels : ∀ i, d.readLevels i = (Arrays.Kind.level.read traces i).map d.readLevel)
    (ctors : ReadsNatCtorPins params d Γ.1 events)
    (pins : ReadsStringPins params d Γ.1 events)
    (types : ReadsSlotType Γ.1 d traces events)
    (decl : Constants.ReadsConstType key params pvs traces events d Γ rank.val)
    (provider : ProviderRow key route a params pvs traces trace pv j out events 18 [x,y,rank])
    (selected : route.air = 134)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ rank.val) :
    Check Γ.1 Γ.2 ((d.reading traces).expr x) ((d.reading traces).expr y) := by
  simp only [checkInventory, Bool.and_eq_true] at inventory
  obtain ⟨h, rfl, rfl, rfl⟩ :=
    of_provider inventory.1.1.1 routing provider selected (by decide) listed_134
  exact (stringTyping h ranks store levels ctors pins types decl ih).1

/-- AIR 135 checks a natural literal at the pinned constant `Nat`. -/
theorem check_nat_row (inventory : checkInventory key = true)
    (ranks : Constants.checkDeclarationRanks key = true)
    (routing : Routing key params pvs traces events)
    (store : Store key params pvs heights traces events d)
    (levels : ∀ i, d.readLevels i = (Arrays.Kind.level.read traces i).map d.readLevel)
    (bounded : ReadsNatBounded d traces events)
    (nat : ReadsNatPin params d Γ.1 events)
    (ctors : ReadsNatCtorPins params d Γ.1 events)
    (decl : Constants.ReadsConstType key params pvs traces events d Γ rank.val)
    (provider : ProviderRow key route a params pvs traces trace pv j out events 18 [x,y,rank])
    (selected : route.air = 135)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ rank.val) :
    Check Γ.1 Γ.2 ((d.reading traces).expr x) ((d.reading traces).expr y) := by
  simp only [checkInventory, Bool.and_eq_true] at inventory
  obtain ⟨h, rfl, rfl, rfl⟩ :=
    of_provider inventory.1.1.2 routing provider selected (by decide) listed_135
  exact (natTyping h ranks store levels bounded nat ctors decl ih).1

/-- AIR 144 infers the pinned constant `String` for a string literal. -/
theorem infer_string_row (inventory : checkInventory key = true)
    (ranks : Constants.checkDeclarationRanks key = true)
    (routing : Routing key params pvs traces events)
    (store : Store key params pvs heights traces events d)
    (levels : ∀ i, d.readLevels i = (Arrays.Kind.level.read traces i).map d.readLevel)
    (ctors : ReadsNatCtorPins params d Γ.1 events)
    (pins : ReadsStringPins params d Γ.1 events)
    (types : ReadsSlotType Γ.1 d traces events)
    (decl : Constants.ReadsConstType key params pvs traces events d Γ rank.val)
    (provider : ProviderRow key route a params pvs traces trace pv j out events 19 [x,y,rank])
    (selected : route.air = 144)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ rank.val) :
    Infer Γ.1 Γ.2 ((d.reading traces).expr x) ((d.reading traces).expr y) := by
  simp only [checkInventory, Bool.and_eq_true] at inventory
  obtain ⟨h, rfl, rfl, rfl⟩ :=
    of_provider inventory.1.2 routing provider selected (by decide) listed_144
  exact (stringTyping h ranks store levels ctors pins types decl ih).2

/-- AIR 145 infers the pinned constant `Nat` for a natural literal. -/
theorem infer_nat_row (inventory : checkInventory key = true)
    (ranks : Constants.checkDeclarationRanks key = true)
    (routing : Routing key params pvs traces events)
    (store : Store key params pvs heights traces events d)
    (levels : ∀ i, d.readLevels i = (Arrays.Kind.level.read traces i).map d.readLevel)
    (bounded : ReadsNatBounded d traces events)
    (nat : ReadsNatPin params d Γ.1 events)
    (ctors : ReadsNatCtorPins params d Γ.1 events)
    (decl : Constants.ReadsConstType key params pvs traces events d Γ rank.val)
    (provider : ProviderRow key route a params pvs traces trace pv j out events 19 [x,y,rank])
    (selected : route.air = 145)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ rank.val) :
    Infer Γ.1 Γ.2 ((d.reading traces).expr x) ((d.reading traces).expr y) := by
  simp only [checkInventory, Bool.and_eq_true] at inventory
  obtain ⟨h, rfl, rfl, rfl⟩ :=
    of_provider inventory.2 routing provider selected (by decide) listed_145
  exact (natTyping h ranks store levels bounded nat ctors decl ih).2

/-- AIRs 134 and 135 on the Check bus. -/
theorem check_literal_row (inventory : checkInventory key = true)
    (ranks : Constants.checkDeclarationRanks key = true)
    (routing : Routing key params pvs traces events)
    (store : Store key params pvs heights traces events d)
    (levels : ∀ i, d.readLevels i = (Arrays.Kind.level.read traces i).map d.readLevel)
    (reads : Reads params d Γ.1 traces events)
    (decl : Constants.ReadsConstType key params pvs traces events d Γ rank.val)
    (provider : ProviderRow key route a params pvs traces trace pv j out events 18 [x,y,rank])
    (selected : route.air = 134 ∨ route.air = 135)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ rank.val) :
    Check Γ.1 Γ.2 ((d.reading traces).expr x) ((d.reading traces).expr y) := by
  rcases selected with string | nat
  · exact check_string_row inventory ranks routing store levels reads.ctors reads.strings
      reads.types decl provider string ih
  · exact check_nat_row inventory ranks routing store levels reads.bounded reads.nat
      reads.ctors decl provider nat ih

/-- AIRs 144 and 145 on the Infer bus. -/
theorem infer_literal_row (inventory : checkInventory key = true)
    (ranks : Constants.checkDeclarationRanks key = true)
    (routing : Routing key params pvs traces events)
    (store : Store key params pvs heights traces events d)
    (levels : ∀ i, d.readLevels i = (Arrays.Kind.level.read traces i).map d.readLevel)
    (reads : Reads params d Γ.1 traces events)
    (decl : Constants.ReadsConstType key params pvs traces events d Γ rank.val)
    (provider : ProviderRow key route a params pvs traces trace pv j out events 19 [x,y,rank])
    (selected : route.air = 144 ∨ route.air = 145)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ rank.val) :
    Infer Γ.1 Γ.2 ((d.reading traces).expr x) ((d.reading traces).expr y) := by
  rcases selected with string | nat
  · exact infer_string_row inventory ranks routing store levels reads.ctors reads.strings
      reads.types decl provider string ih
  · exact infer_nat_row inventory ranks routing store levels reads.bounded reads.nat
      reads.ctors decl provider nat ih

end VLean.K.Judgment.LiteralTyping
