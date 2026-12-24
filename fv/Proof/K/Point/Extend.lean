import Proof.K.Point.History

/-! Build the earlier declarations of a checked batch from one recorded
history. The caller supplies judgment and reserved-name evidence only
for genuinely new declarations. Repeated addresses reuse the earlier
publication, even when its proof term was different. -/

set_option autoImplicit false
namespace VLean.K.Point
open Swirl J0 Expressions Core Core.Families Core.Admission

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {log : Log} {refs : References} {name : Nat → ConLeche.Name}
  {prior : List Declaration} {Γ : Context} {d : Reading} {limit : Nat}
  {slot : Digest → Nat} {keep : List Declaration → Context → Prop}

theorem Occurrence.decl_name (x : Occurrence key params events) (d : Reading) (n : ConLeche.Name) :
    (x.decl d n).name = n := by
  simp only [Occurrence.decl, Reading.point, Reading.axiomPoint,
    Reading.theoremDecl, Reading.definitionPoint]
  split <;> first | rfl | split <;> rfl

theorem Recorded.ready (recorder : Recorded log refs name prior)
    (history : Admits prior Γ) (distinct : Function.Injective refs.slot)
    (labels : Function.Injective name) (good : ¬Bad log)
    (x : Occurrence key params events)
    (bindings : ∀ n, Binding log refs (x.route.entry params x.frame).address (x.decl d n))
    (step : let p := x.decl d (name (refs.slot (x.route.entry params x.frame).address))
            Fresh Γ p.index →
              (p.name ∈ Reserved.protectedNames →
                Reserved.pointMatchesWithAutoParam (nestedBlocks prior) (canonical prior) p = true) ∧
              JudgmentsBefore key params pvs traces events d Γ x.time ∧
              keep (.point p :: prior) (publishPoint Γ p)) :
    Ready x d pvs traces prior Γ (fun ds Δ => Recorded log refs name ds ∧ keep ds Δ) := by
  let addr := (x.route.entry params x.frame).address
  let label := name (refs.slot addr)
  let p := x.decl d label
  have bound : Binding log refs addr p := bindings _
  by_cases fresh : Fresh Γ p.index
  · have tag : name p.index = p.name :=
      (congrArg name bound.index).trans (x.decl_name d label).symm
    obtain ⟨auth, judgments, inv⟩ := step fresh
    exact .inr ⟨label, fresh, recorder.newNames history labels tag fresh,
      auth, judgments, recorder.point bound tag, inv⟩
  · obtain ⟨q, mem, bq, _⟩ := recorder.reuse history distinct good bound fresh
    have facts := bq.agree good (bindings q.name)
    exact .inl ⟨q, mem, facts.1, facts.2.1, facts.2.2.1, facts.2.2.2.2.1⟩

theorem Recorded.extendPrefix (checks : Checks key) (batch : Batch key params pvs heights traces events)
    (terms : checkTermReads key = true) (addresses : checkAddresses key = true)
    (compress : UnitCompressLogged log events)
    (store : Judgment.StoreFacts (Judgment.decoder key params events slot traces)
      (Judgment.references log slot) log traces events)
    (good : ¬Bad log) (distinct : Function.Injective slot) (labels : Function.Injective name)
    (dEq : d = (Judgment.decoder key params events slot traces).reading traces)
    (recorder : Recorded log (Judgment.references log slot) name prior)
    (history : Admits prior Γ) (inv : keep prior Γ)
    (step : ∀ {ds Δ}, Admits ds Δ → Recorded log (Judgment.references log slot) name ds →
      keep ds Δ → ∀ x : Occurrence key params events, x.time < limit →
      InPrefix key params events d ds x.time →
      let p := x.decl d (name (slot (x.route.entry params x.frame).address))
      Fresh Δ p.index →
        (p.name ∈ Reserved.protectedNames →
          Reserved.pointMatchesWithAutoParam (nestedBlocks ds) (canonical ds) p = true) ∧
        Below key params pvs traces events d Δ x.time ∧
        keep (.point p :: ds) (publishPoint Δ p)) :
    ∃ later Δ, List.IsSuffix prior later ∧ Admits later Δ ∧
      Recorded log (Judgment.references log slot) name later ∧ keep later Δ ∧
      InPrefix key params events d later limit := by
  subst d
  let inv' := fun ds Δ => Recorded log (Judgment.references log slot) name ds ∧ keep ds Δ
  obtain ⟨later, Δ, inc, h, ⟨b, k⟩, pre⟩ :=
    build (keep := inv') (limit := limit) (slot := slot) checks batch rfl history
      ⟨recorder, inv⟩ (fun ok active x lt before =>
        active.1.ready ok distinct labels good x
          (binding_of_row checks batch terms addresses compress store x.member x.active x.point)
          (fun fresh => by
            obtain ⟨auth, rows, next⟩ := step ok active.1 active.2 x lt before fresh
            exact ⟨auth, rows.before, next⟩))
  exact ⟨later, Δ, inc, h, b, k, pre⟩

end VLean.K.Point
