import Proof.K.Slot.Kind.Address

/-! Any slot at a point address carries the kind committed by that
address, independently of whether that slot was admitted or imported. -/

set_option autoImplicit false
namespace VLean.K.Slot.Kind
open Swirl J0 Expressions ExportCore

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events out : List Event}
  {a : Air} {r : Frame} {route : Route} {id kind : F} {tail : List F}
  {log : Log} {arena : Nat → Vector F 8}

theorem owner (batch : Batch key params pvs heights traces events)
    (inv : checkOwner key = true)
    (slot : ((7, id :: kind :: tail), (1 : F)) ∈ events) :
    ∃ arity rank, Owner events id kind arity rank := by
  obtain ⟨_, balance, ext⟩ := batch.balance
  obtain ⟨s, t, j, bus, found⟩ := Stores.lookup_of_evaluate batch.decoded batch.stores
    batch.evaluation balance ext (by decide : 7 ∈ Stores.storeBuses) slot
  have eq : s = .slot := by cases s <;> simp [Stores.Store.bus] at bus ⊢
  subst s
  have same := (List.cons.inj found.fieldsEq).2
  rw [same] at found
  exact ⟨_, _, owner_of_read batch inv found⟩

private theorem not_fact {route : Route} (listed : route ∈ sources 26) :
    route.air ∉ [37,39,41,43,45] := by
  have inv : (sources 26).all (fun t => decide (t.air ∉ [37,39,41,43,45])) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp inv route listed)

theorem point_kind (batch : Batch key params pvs heights traces events)
    (checks : Point.Checks key) (inv : Judgment.DeclarationInventory key)
    (importChecks : checkImports key = true) (grouped : checkBlockAddresses key = true)
    (addresses : Point.checkAddresses key = true)
    (replay : SetupReplay arena params log) (compress : UnitCompressLogged log events)
    (good : ¬Bad log) (imports : ImportsBacked log (Produced key params log) events)
    (slot : ((7, id :: kind :: tail), (1 : F)) ∈ events)
    (point : tag log (Address.read traces id) ∈ ([48,49,50,51] : List F)) :
    tag log (Address.read traces id) = kind + 48 := by
  obtain ⟨_, _, declared⟩ := owner batch inv.owner slot
  obtain ⟨route, a, r, out, addr, _, origin⟩ :=
    declared.source batch inv.sources replay compress good imports
  rw [addr] at point ⊢
  rcases origin with ⟨_, src, producer⟩ | ⟨_, src⟩
  · have link := point_interface replay good grouped addresses checks.theoremRow producer point
    rcases import_kind batch importChecks inv.interfaces compress good
        (RecChain.recChain batch inv.chains compress) src slot with
      ⟨small, info⟩ | ⟨i, pin, _⟩
    · rcases link with matchTag | fact
      · rw [info] at matchTag
        exact add_right_cancel (matchTag.symm.trans
          (show kind + 64 = kind + 48 + 16 by rw [add_assoc]; rfl))
      · rw [info] at fact
        have eq : kind = 9 := add_right_cancel (b := (64 : F)) fact
        rw [eq] at small
        exact absurd small (by decide)
    · rw [pin, quotient_tag replay good] at point
      exact absurd point (by decide)
  · have single := (point_or_fact replay good compress grouped src.member src.active point).resolve_right
      (not_fact src.listed)
    obtain ⟨_, _, _, _, _, read, value, _⟩ :=
      (Point.slot_fields checks batch src.member src.active single).record
    rw [src.slot] at read
    obtain ⟨_, balance, ext⟩ := batch.balance
    have same := Stores.lookup_agree batch.decoded batch.stores batch.evaluation balance ext
      (by decide) slot read
    rw [(List.cons.inj same).1, value]
    exact point_address_tag compress good addresses src.member src.active single

end VLean.K.Slot.Kind
