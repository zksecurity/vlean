import Proof.K.Nested.Formation.Admission
import Proof.K.History.Members

/-! Each published nested member uses the type of the declaration which
the header installs. This applies also to the auxiliary recursors and to
rows with no external consumer. -/

set_option autoImplicit false
namespace VLean.K.Nested.Formation
open Swirl J0 Expressions ExportCore Core.Admission Core.Families Core.Families.Nested
open GroupedExport (Declared)
open Header (memberOf constructorOf)
variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {log : Log} {d : Decoders} {role i n kind id arity ty : F}
  {j : Nat} {r : Frame} {H : Header.Tables} {ds : List Declaration}

theorem address_width (route : Route) (params : Array F) (r : Frame) :
    (route.entry params r).address.length = 8 := by
  unfold Route.entry
  split
  · next _ address _ _ _ _ => cases address <;> simp [Limbs.read, Limbs.exprs]
  · simp [paramDigest]

private theorem placed {α : Type} {xs : List α} {i : Nat} {x : α}
    (mem : xs[i]? = some x) : (x, i) ∈ xs.zipIdx := List.mem_zipIdx_iff_getElem?.mpr mem

/-- At each entry in the publication table, identify the corresponding
original declaration or auxiliary and read off its arity and type. -/
theorem declared_entry (set : Compare.Setting key params pvs heights traces events d)
    (inv : Checks key) (row : Header.Row key params pvs traces events Header.hdr j r)
    (base : Header.Recovers key params pvs traces events r H)
    (entry : Publication.Entry r H role i n kind id arity ty)
    (labels : Nat → ConLeche.Name) (isK : Nat → Bool)
    (issued : Declaration.nested (H.publicBlock d traces r labels isK) ∈ ds) :
    Declared ds (d.slot id) arity.val (readExpr d traces ty) := by
  let p := H.publicBlock d traces r labels isK
  have full := Publication.members_le row base
  have member : ∀ {i : Nat} {x : Header.MemData}, H.members[i]? = some x →
      ∃ y, H.recs[i]? = some y ∧
        p.original.members[i]? = some (memberOf d traces labels isK x y) := by
    intro i x at_
    have lt := (List.getElem?_eq_some_iff.mp at_).1.trans_le full
    refine ⟨_, List.getElem?_eq_getElem lt, ?_⟩
    exact List.getElem?_zipWith_eq_some.mpr ⟨_, _, at_, List.getElem?_eq_getElem lt, rfl⟩
  have checked := HeaderRest.base_check inv.tables.header
  cases entry with
  | @former i x at_ =>
    obtain ⟨y, _, mem⟩ := member at_
    have listed := placed mem
    exact .nested p _ issued
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem listed))) rfl rfl rfl
  | @ctor i n x z at_ atCtor =>
    obtain ⟨y, recAt, mem⟩ := member at_
    have small : i.val < (cell r.cur 99).val :=
      base.members_length ▸ (List.getElem?_eq_some_iff.mp at_).1
    obtain ⟨x', memAt, _, count⟩ :=
      (Header.rec_facts set.store checked inv.tables.get set.readLevels row base recAt).original small
    rw [at_] at memAt
    cases memAt
    have lt : n.val < y.rules.length := by
      rw [count]
      exact (List.getElem?_eq_some_iff.mp atCtor).1
    have kth : (memberOf d traces labels isK x y).ctors[n.val]? =
        some (constructorOf d traces labels z y.rules[n.val]) :=
      List.getElem?_zipWith_eq_some.mpr ⟨_, _, atCtor, List.getElem?_eq_getElem lt, rfl⟩
    exact .nested p _ issued (List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨_, placed mem,
        List.mem_map_of_mem (placed kth)⟩))) rfl rfl rfl
  | @recursor i y at_ =>
    have arity := (Syntax.recursor_arity (H := H) set.store labels isK row).2.symm
    have stored : y.record d traces labels ∈ p.recursors := by
      rw [Header.publicBlock_recursors labels isK set.store checked inv.tables.get set.readLevels row base]
      exact List.mem_map_of_mem (List.mem_of_getElem? at_)
    rcases List.mem_append.mp stored with original | aux
    · obtain ⟨m, hm, eq⟩ := List.mem_map.mp original
      have same := congrArg RecursorRecord.constant eq
      obtain ⟨i, mem⟩ := List.getElem?_of_mem hm
      exact .nested p _ issued (List.mem_append_right _
        (List.mem_map_of_mem (placed mem)))
        (congrArg Constant.index same) arity (congrArg Constant.type same)
    · exact .auxiliary p _ issued aux rfl arity rfl

end VLean.K.Nested.Formation

namespace VLean.K.History.Batch
open Swirl J0 Expressions ExportCore Core.Admission Nested Nested.Formation
open GroupedExport (Declared)
variable {key : OracleCircuit} {params : Array F} {log : Log} (b : Batch key params log)
  (ids : Assignment) {route : Route} {a : Air} {out : List Event} {r : Frame}
  {kind arity ty : F} {rest : List F}

/-- The checked publication fixes the entire nested block at one rank.
The actual slot read is a member of this block in any history containing it. -/
theorem nested_publication (layout : Layout key) (setup : Setup params log)
    (inv : Formation.Checks key) (checked : Publication.checkInventory key = true)
    (member : a ∈ key.circuit.airs) (active : ActiveRow route a params r out b.events)
    (air : route.air = 242)
    (read : ((7, cell r.cur route.occurrence :: kind :: arity :: ty :: rest), (1 : F)) ∈ b.events) :
    ∃ j h H T,
      Header.Row key params b.w.publicValues b.w.traces b.events Header.hdr j h ∧
      Header.Recovers key params b.w.publicValues b.w.traces b.events h H ∧
      HeaderRest.Recovers key params b.w.publicValues b.w.traces b.events h T ∧
      Publication.Certified b.events h ∧
      cell r.cur (Publication.rankOf route) = cell h.cur 167 ∧
      (∀ {ds : List Declaration}, Declaration.nested (b.nestedBlock ids H h) ∈ ds →
        Declared ds (ids.slot (route.entry params r).address) arity.val
          (readExpr (b.localReader ids) b.w.traces ty)) := by
  obtain ⟨_, replay⟩ := setup.replay
  obtain ⟨j, h, H, i, n, row, base, rank, issued, _⟩ :=
    Publication.active_published b.evaluated checked layout.judgments.arrays layout.judgments.get
      b.logged replay member active air
  obtain ⟨T, tables⟩ := HeaderRest.tables_of_header b.evaluated inv.tables.header row
  refine ⟨j, h, H, T, row, base, tables, issued.certified, rank, ?_⟩
  intro ds belongs
  have set := Typing.setting_of_batch layout.judgments inv.members.typing b.evaluated
    (b.store ids layout setup)
  have addr := (published_opens b.evaluated (b.local_addresses ids)
    (address_width route params r) issued).1
  obtain ⟨_, _, _, _, entry, ⟨_, _, _, sent⟩, _⟩ := issued.entry
  have eq := Slot.PointNames.slot_agrees b.evaluated read sent
  simp only [List.cons.injEq] at eq
  obtain ⟨_, rfl, rfl, _⟩ := eq
  rw [← addr]
  exact declared_entry set inv row base entry ids.name (fun _ => false) belongs

end VLean.K.History.Batch
