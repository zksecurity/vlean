import Proof.K.Judgment.Fact
import Proof.Families.NestedPublicContextFold

/-! A point export supplies the type of the declaration, and only a
transparent definition supplies a value. Imports check these fields
against their own store indices via the common INFO digest. -/

set_option autoImplicit false
namespace VLean.K.Point
open Swirl J0 Expressions ExportCore Core.Families
open private point_routes header_logged row_logged preimages_eq from Proof.K.Point.Opening

variable {key : OracleCircuit} {a : Air} {params : Array F} {r : Frame}
  {events out : List Event} {log : Log} {entry : Entry}
  {route : Route} {bus : Nat} {index : F} {core : Digest}
  {traces : List (Option Trace)} {d : Decoders} {refs : References} {Γ : Context}

/-- The four point rules use just two layouts for the arity, the
type index and its digest. Only AIR 202 can export a value. -/
def arityCol (id : Nat) : Nat := if id = 201 then 23 else 32
def typeCol (id : Nat) : Nat := if id = 201 then 24 else 33
def digestCol (id : Nat) : Nat := if id = 201 then 95 else 113

def termReads (id : Nat) : List Interaction :=
  let ty := (⟨29, .cur (typeCol id) :: (Limbs.row (digestCol id)).exprs, .cur 0, 1⟩ : Interaction)
  if id = 202 ∨ id = 204 then [ty, ⟨29, .cur 34 :: (Limbs.row 121).exprs, .cur 0, 1⟩] else [ty]

def checkTermReads (key : OracleCircuit) : Bool :=
  key.circuit.airs.all fun a =>
    if [201,202,203,204].contains a.id then (termReads a.id).all a.interactions.contains else true

private theorem requested (airMem : a ∈ key.circuit.airs)
    (provider : ActiveRow route a params r out events)
    (point : route.air ∈ [201, 202, 203, 204])
    (terms : checkTermReads key = true)
    (id col : Nat) (req : (⟨29, .cur id :: (Limbs.row col).exprs, .cur 0, 1⟩ : Interaction)
      ∈ termReads route.air) : ((29, cell r.cur id :: digest r col), (1 : F)) ∈ events := by
  have inv := List.all_eq_true.mp terms a airMem
  rw [provider.airId, ite_eq_left (List.contains_iff_mem.mpr point)] at inv
  have present := List.contains_iff_mem.mp (List.all_eq_true.mp inv _ req)
  have live : cell r.cur 0 = 1 := by
    rcases point_routes provider.listed point with rfl | rfl | rfl | rfl <;> exact provider.live
  have read := provider.included _ (L.row_emit provider.accepted present)
  simpa only [emit, List.map_cons, total, live, Limbs.exprs, List.map_map,
    Function.comp_def, digest] using read

/-- This records the actual opening and classifies any later value read. -/
structure Fields (log : Log) (id : Nat) (r : Frame) (info : Digest) : Prop where
  type : Slot.TypeOpening log info (cell r.cur (arityCol id)) (digest r (digestCol id))
  value : ∀ {arity ty value}, Slot.ValueOpening log info arity ty value →
    id = 202 ∧ value = digest r 121

private theorem fields_of_opening {id : Nat} {info : Digest} {tag : F} {payload : List Digest}
    (good : ¬Bad log)
    (opened : Absorb log zero (header tag (cell r.cur (arityCol id)) :: payload) info)
    (ty : payload[Slot.typeIndex tag]? = some (digest r (digestCol id)))
    (transparent : tag = 65 → id = 202 ∧ payload = [digest r (digestCol id), digest r 121]) :
    Fields log id r info := by
  refine ⟨⟨_, _, _, opened, ty⟩, ?_⟩
  intro arity type value val
  have same := preimages_eq good opened val
  simp only [header, List.cons.injEq] at same
  obtain ⟨isDef, eq⟩ := transparent same.1.1
  exact ⟨isDef, (List.cons.inj (List.cons.inj (same.2.symm.trans eq)).2).1⟩

theorem fields_of_provider (checked : checkInventory key = true)
    (member : a ∈ key.circuit.airs)
    (provider : ProviderRow route a params r out events bus index core)
    (point : route.air ∈ [201, 202, 203, 204])
    (compress : UnitCompressLogged log events) (good : ¬Bad log) :
    Fields log route.air r (route.entry params r).info := by
  have sent := emit_checked checked member provider.active
  rcases point_routes provider.listed point with rfl | rfl | rfl | rfl
  · exact fields_of_opening (tag := 64) (payload := [digest r 95]) good (.step
      (header_logged 64 23 127 compress provider.live (sent 24 _ (by decide))) (.step
      (row_logged 127 95 compress provider.live (sent 25 _ (by decide))) .done)) rfl (by intro impossible; contradiction)
  · exact fields_of_opening (tag := 65) (payload := [digest r 113, digest r 121]) good (.step
      (header_logged 65 32 161 compress provider.live (sent 28 _ (by decide))) (.step
      (row_logged 161 113 compress provider.live (sent 29 _ (by decide))) (.step
      (row_logged 169 121 compress provider.live (sent 30 _ (by decide))) .done))) rfl
        (fun _ => ⟨rfl, rfl⟩)
  · exact fields_of_opening (tag := 66) (payload := [digest r 113]) good (.step
      (header_logged 66 32 145 compress provider.live (sent 26 _ (by decide))) (.step
      (row_logged 145 113 compress provider.live (sent 27 _ (by decide))) .done)) rfl (by intro impossible; contradiction)
  · exact fields_of_opening (tag := 67) (payload := [digest r 38, digest r 113]) good (.step
      (header_logged 67 32 161 compress provider.live (sent 28 _ (by decide))) (.step
      (row_logged 161 38 compress provider.live (sent 29 _ (by decide))) (.step
      (row_logged 169 113 compress provider.live (sent 30 _ (by decide))) .done))) rfl (by intro impossible; contradiction)

/-- The hypotheses about publication concern local syntax. The
conclusion is about the same declaration in any importing batch. -/
theorem entryMeaning_of_point (checked : checkInventory key = true)
    (terms : checkTermReads key = true) (member : a ∈ key.circuit.airs)
    (provider : ProviderRow route a params r out events bus index core)
    (point : route.air ∈ [201, 202, 203, 204])
    (compress : UnitCompressLogged log events) (good : ¬Bad log)
    (external : OpenExpr.ExternalReads d refs log traces events)
    (ty : Γ.1.constType (refs.slot (route.entry params r).address)
      (cell r.cur (arityCol route.air)).val (readExpr d traces (cell r.cur (typeCol route.air))) 0)
    (value : route.air = 202 → Γ.1.constValue (refs.slot (route.entry params r).address)
      (readExpr d traces (cell r.cur 34)) 0) :
    Judgment.EntryMeaning Γ refs log (route.entry params r) := by
  have fields := fields_of_provider checked member provider point compress good
  have requests := requested member provider.active point terms
  constructor
  · intro header
    exact (Judgment.fact_has_no_type good header fields.type).elim
  · intro arity digest' opened
    obtain ⟨rfl, rfl⟩ := (opened.unique good fields.type)
    have req := requests (typeCol route.air) (digestCol route.air)
      (by unfold termReads; split <;> exact List.mem_cons_self)
    rw [(external.closed req).eq]
    exact ty
  · intro arity ty' digest' opened
    obtain ⟨defn, rfl⟩ := fields.value opened
    have req := requests 34 121 (by rw [defn]; decide)
    rw [(external.closed req).eq]
    exact value defn

open Core.Admission FamilySoundness.NestedPublicContextFold
open FamilySoundness.NestedPublicSourceCertificate (Fact)

/-- Reuse the published facts of the whole admitted history. The point
declaration may have been published many steps before this export. -/
theorem point_facts {prior : List Declaration} {p : Core.Admission.Point} {f : Fact}
    (mem : Declaration.point p ∈ prior) (fact : f ∈ pointFacts p) : f ∈ foldFacts prior := by
  induction prior with
  | nil => contradiction
  | cons head tail ih =>
    rw [foldFacts]
    rcases List.mem_cons.mp mem with rfl | old
    · exact List.mem_append_left _ fact
    · exact List.mem_append_right _ (ih old)

theorem entryMeaning_of_admits {prior : List Declaration} {p : Core.Admission.Point}
    (checked : checkInventory key = true)
    (terms : checkTermReads key = true) (member : a ∈ key.circuit.airs)
    (provider : ProviderRow route a params r out events bus index core)
    (point : route.air ∈ [201, 202, 203, 204])
    (compress : UnitCompressLogged log events) (good : ¬Bad log)
    (external : OpenExpr.ExternalReads d refs log traces events)
    (history : Admits prior Γ) (declared : Declaration.point p ∈ prior)
    (address : p.index = refs.slot (route.entry params r).address)
    (arity : p.universes = (cell r.cur (arityCol route.air)).val)
    (type : p.type = readExpr d traces (cell r.cur (typeCol route.air)))
    (definition : route.air = 202 → p.value = .definition (readExpr d traces (cell r.cur 34))) :
    Judgment.EntryMeaning Γ refs log (route.entry params r) := by
  have facts := (admits_inv history).1
  apply entryMeaning_of_point checked terms member provider point compress good external
  · rw [← address, ← arity, ← type]
    exact facts (.type p.index p.universes p.type 0) (point_facts declared (by
      simp only [pointFacts, publishFacts]
      exact List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self)))
  · intro isDef
    rw [← address]
    exact facts (.value p.index (readExpr d traces (cell r.cur 34)) 0)
      (point_facts declared (by
        simp only [pointFacts, publishFacts, definition isDef, PointValue.published?]
        exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)))

end VLean.K.Point
