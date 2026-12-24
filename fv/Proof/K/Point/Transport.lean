import Proof.K.Point.Extend

/-! A point export can be used after further declarations have been added.
A later batch may use its own slot and expression indices. Its rank-zero
lookups use just the exported INFO digest and the common log. -/

set_option autoImplicit false
namespace VLean.K.Point
open Swirl J0 Expressions ExportCore Core Core.Families Core.Admission

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {log : Log} {name : Nat → ConLeche.Name}
  {prior : List Declaration} {Γ : Context} {slot : Digest → Nat}
  {route : Route} {a : Air} {r : Frame} {out : List Event}
  {bus : Nat} {index : F} {core : Digest} {q : Core.Admission.Point}

theorem Reading.point_name (d : Reading) (air : Nat) (r : Frame) (n : ConLeche.Name) :
    (d.point air r n).name = n := by
  simp only [Reading.point, Reading.axiomPoint, Reading.theoremDecl, Reading.definitionPoint]
  split <;> first | rfl | split <;> rfl

/-- Publish this row if its index is new. Otherwise the address
determines all the fields that can be imported. -/
theorem Recorded.publish (history : Admits prior Γ)
    (recorded : Recorded log (Judgment.references log slot) name prior)
    (distinct : Function.Injective slot) (labels : Function.Injective name)
    (good : ¬Bad log)
    (checks : Checks key) (batch : Batch key params pvs heights traces events)
    (member : a ∈ key.circuit.airs) (h : ActiveRow route a params r out events)
    (point : route.air ∈ [201,202,203,204])
    (row : q = ((Judgment.decoder key params events slot traces).reading traces).point
      route.air r (name (slot (route.entry params r).address)))
    (binding : Binding log (Judgment.references log slot) (route.entry params r).address q)
    (new : Fresh Γ q.index →
      (q.name ∈ Reserved.protectedNames →
        Reserved.pointMatchesWithAutoParam (nestedBlocks prior) (canonical prior) q = true) ∧
      JudgmentsBefore key params pvs traces events
        ((Judgment.decoder key params events slot traces).reading traces) Γ (rank route.air r).val) :
    ∃ later Δ, ((later = prior ∧ Δ = Γ) ∨
      (later = .point q :: prior ∧ Δ = publishPoint Γ q ∧ Fresh Γ q.index)) ∧ Admits later Δ ∧
      Recorded log (Judgment.references log slot) name later ∧
      (∀ {ds ctx}, Admits ds ctx → later ⊆ ds → Published ctx q) := by
  by_cases fresh : Fresh Γ q.index
  · have label : name q.index = q.name := by
      rw [binding.index, row, Reading.point_name]
      rfl
    have names := recorded.newNames history labels label fresh
    have next := recorded.point binding label
    obtain ⟨auth, Δ, ih, liftFresh, replay⟩ := new fresh
    have unused := fresh
    rw [binding.index] at fresh
    subst q
    have step := replay (h.pointStep (reserved := fun p => p.name ∈ Reserved.protectedNames →
      Reserved.pointMatchesWithAutoParam (nestedBlocks prior) (canonical prior) p = true)
      (name := name (slot (route.entry params r).address)) checks batch member point ih (liftFresh _ fresh) auth)
    exact ⟨_, _, .inr ⟨rfl, rfl, unused⟩, .point history names step, next,
      fun run inc => published_of_mem run (inc List.mem_cons_self)⟩
  · obtain ⟨old, mem, _, same, u, ty, _, pub, _⟩ :=
      recorded.reuse history distinct good binding fresh
    exact ⟨_, _, .inl ⟨rfl, rfl⟩, history, recorded, fun run inc =>
      (published_of_mem run (inc mem)).of_same_fields same u ty pub⟩

theorem exported_fields {d : Reading} {n : ConLeche.Name} {id : Nat}
    (pub : Published Γ (d.point id r n)) :
    Γ.1.constType (d.point id r n).index (cell r.cur (arityCol id)).val
      (d.expr (cell r.cur (typeCol id))) 0 ∧
    (id = 202 → Γ.1.constValue (d.point id r n).index (d.expr (cell r.cur 34)) 0) := by
  constructor
  · have ty := pub.type 0
    simp only [Reading.point, Reading.axiomPoint, Reading.definitionPoint, Reading.theoremDecl,
      arityCol, typeCol] at ty ⊢
    split at ty <;> simp_all only [ite_true, ite_false]
    split at ty <;> simp_all only [ite_true, ite_false]
  · rintro rfl
    exact pub.value _ rfl 0

/-- Produce one history and serve any later consumer of this particular
export, with no stability assumption on the judgments of that consumer. -/
theorem Recorded.transport (history : Admits prior Γ)
    (recorded : Recorded log (Judgment.references log slot) name prior)
    (distinct : Function.Injective slot) (labels : Function.Injective name)
    (good : ¬Bad log) (checks : Checks key) (batch : Batch key params pvs heights traces events)
    (terms : checkTermReads key = true) (addresses : checkAddresses key = true)
    (compress : UnitCompressLogged log events)
    (store : Judgment.StoreFacts (Judgment.decoder key params events slot traces)
      (Judgment.references log slot) log traces events)
    (member : a ∈ key.circuit.airs) (h : ProviderRow route a params r out events bus index core)
    (point : route.air ∈ [201,202,203,204])
    (row : q = ((Judgment.decoder key params events slot traces).reading traces).point
      route.air r (name (slot (route.entry params r).address)))
    (new : Fresh Γ q.index →
      (q.name ∈ Reserved.protectedNames →
        Reserved.pointMatchesWithAutoParam (nestedBlocks prior) (canonical prior) q = true) ∧
      JudgmentsBefore key params pvs traces events
        ((Judgment.decoder key params events slot traces).reading traces) Γ (rank route.air r).val) :
    ∃ later Δ, ((later = prior ∧ Δ = Γ) ∨
      (later = .point q :: prior ∧ Δ = publishPoint Γ q ∧ Fresh Γ q.index)) ∧ Admits later Δ ∧
      Recorded log (Judgment.references log slot) name later ∧
      ¬Fresh Δ (slot (route.entry params r).address) ∧
      ∀ {ds ctx}, Admits ds ctx → later ⊆ ds →
        Judgment.EntryMeaning ctx (Judgment.references log slot) log (route.entry params r) := by
  subst q
  have binding := binding_of_row checks batch terms addresses compress store member h.active point
    (name (slot (route.entry params r).address))
  obtain ⟨later, Δ, same, ok, recd, published⟩ :=
    recorded.publish history distinct labels good checks batch member h.active point rfl binding new
  refine ⟨later, Δ, same, ok, recd, ?_, ?_⟩
  · intro fresh
    have ty := (published ok (List.Subset.refl _)).type 0
    rw [binding.index] at ty
    exact fresh _ _ 0 ty
  · intro ds ctx admitted inc
    have facts := exported_fields (published admitted inc)
    rw [binding.index] at facts
    exact entryMeaning_of_point checks.theoremRow terms member h point compress good
      store.external facts.1 facts.2

end VLean.K.Point
