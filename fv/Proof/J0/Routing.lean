import Proof.J0.Ports
import Proof.J0.Range
import Proof.Swirl.Balance

set_option autoImplicit false
namespace VLean.J0
open Swirl

/-- The inputs and output of a successful table in this circuit evaluation. -/
private structure EvaluatedTable (params : Array F) (pvs : List (Array F))
    (heights : List (Option Nat)) (events : List Event) (a : Air) where
  shape : AirShape
  pv : Array F
  height : Option Nat
  trace : Option Trace
  out : List Event
  shape_eq : Generated.circuit.shapes[a.id]? = some shape
  pv_eq : pvs[a.id]? = some pv
  height_eq : heights[a.id]? = some height
  success : table a shape params pv height trace = some out
  included : ∀ e ∈ out, e ∈ events

private theorem tableCall_certificate {params : Array F} {pvs : List (Array F)}
    {heights : List (Option Nat)} {events out : List Event} {a : Air} {t : Option Trace}
    (h : tableCall Generated.circuit params pvs heights (a, t) = some out)
    (sub : ∀ e ∈ out, e ∈ events) :
    ∃ c : EvaluatedTable params pvs heights events a, c.out = out := by
  simp only [tableCall, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨shape, hs, pv, hp, height, hh, ht⟩ := h
  exact ⟨⟨shape, pv, height, t, out, hs, hp, hh, ht, sub⟩, rfl⟩

private theorem evaluate_shape {params : Array F} {pvs : List (Array F)}
    {heights : List (Option Nat)} {witness : List (Option Trace)} {events : List Event}
    (h : evaluate Generated.circuit params pvs heights witness = some events) :
    checkShape Generated.circuit pvs heights = true ∧ witness.length = 8 := by
  simp only [evaluate, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨u, hu, _⟩ := h
  have hh := guard_some hu
  rw [Bool.and_eq_true] at hh
  obtain ⟨hs, hl⟩ := hh
  exact ⟨hs, (beq_iff_eq.mp hl).symm⟩

private theorem evaluate_height {pvs : List (Array F)} {heights : List (Option Nat)}
    (hs : checkShape Generated.circuit pvs heights = true) {i k : Nat}
    (hi : heights[i]? = some (some k)) : k ≤ 19 := by
  simp only [checkShape, Bool.and_eq_true, beq_iff_eq] at hs
  have hshapes := hs.1.1.1.1.2
  have hpvs := hs.1.1.1.2
  have hentries := hs.1.2
  obtain ⟨hi', hk⟩ := List.getElem?_eq_some_iff.mp hi
  have hsi : i < Generated.circuit.shapes.length := by omega
  have hpi : i < pvs.length := by omega
  let entry := (Generated.circuit.shapes[i], some k, pvs[i])
  have he : entry ∈ Generated.circuit.shapes.zip (heights.zip pvs) := by
    apply List.mem_of_getElem? (i := i)
    simp [entry, List.zip_eq_zipWith, List.getElem?_zipWith, hi,
      List.getElem?_eq_getElem hsi, List.getElem?_eq_getElem hpi]
  have h := List.all_eq_true.mp hentries entry he
  rw [Bool.and_eq_true] at h
  exact of_decide_eq_true h.1

private theorem evaluate_certificates {params : Array F} {pvs : List (Array F)}
    {heights : List (Option Nat)} {witness : List (Option Trace)} {events : List Event}
    (h : evaluate Generated.circuit params pvs heights witness = some events) :
    (∀ e ∈ events, ∃ a ∈ Generated.circuit.airs,
      ∃ c : EvaluatedTable params pvs heights events a, e ∈ c.out) ∧
    Nonempty (EvaluatedTable params pvs heights events Generated.air1) := by
  obtain ⟨outputs, hm, hf⟩ := evaluate_tables _ _ _ _ _ _ h
  have included : ∀ out ∈ outputs, ∀ e ∈ out, e ∈ events := by
    intro out hout e he
    rw [← hf]
    exact List.mem_flatten.mpr ⟨out, hout, he⟩
  constructor
  · intro e he
    rw [← hf, List.mem_flatten] at he
    obtain ⟨out, hout, he⟩ := he
    obtain ⟨⟨a, t⟩, hat, hcall⟩ := mapM_mem_out _ _ _ hm out hout
    obtain ⟨c, rfl⟩ := tableCall_certificate hcall (included out hout)
    exact ⟨a, (List.of_mem_zip hat).1, c, he⟩
  · have hlen := (evaluate_shape h).2
    let t := witness[1]'(by omega)
    have ht : (Generated.circuit.airs.zip witness)[1]? = some (Generated.air1, t) := by
      simp [List.zip_eq_zipWith, List.getElem?_zipWith, List.getElem?_eq_getElem (by omega : 1 < witness.length), t]
      rfl
    obtain ⟨out, hout, hcall⟩ := mapM_mem_in _ _ _ hm _ (List.mem_of_getElem? ht)
    obtain ⟨c, _⟩ := tableCall_certificate hcall (included out hout)
    exact ⟨c⟩

/-- A row of an evaluated table, with all of its events included in the circuit output. -/
private structure EvaluatedRow (params : Array F) (events : List Event) (a : Air) where
  frame : Frame
  out : List Event
  success : row a params frame = some out
  included : ∀ e ∈ out, e ∈ events

private theorem EvaluatedTable.row_at {params : Array F} {pvs : List (Array F)}
    {heights : List (Option Nat)} {events : List Event} {a : Air}
    (c : EvaluatedTable params pvs heights events a) :
    ∃ rows : (i : Nat) → i < (c.trace.getD #[]).size → EvaluatedRow params events a,
      (∀ i hi, (rows i hi).frame.cur.size = c.shape.commonWidth ∧
        (rows i hi).frame.pv = c.pv ∧ (rows i hi).frame.first = (i == 0)) ∧
      (∀ e ∈ c.out, ∃ i hi, e ∈ (rows i hi).out) := by
  have hf := table_facts _ _ _ _ _ _ _ c.success
  obtain ⟨evs, hev, hrow⟩ := hf.rows
  have sub (i : Nat) (hi : i < (c.trace.getD #[]).size) : ∀ e ∈ evs i, e ∈ events := by
    intro e he
    apply c.included
    rw [hev, List.mem_flatMap]
    exact ⟨i, List.mem_range.mpr hi, he⟩
  refine ⟨fun i hi => ⟨frameAt (c.trace.getD #[]) c.pv i, evs i, hrow i hi, sub i hi⟩, ?_, ?_⟩
  · intro i hi
    refine ⟨?_, rfl, rfl⟩
    rw [frameAt_cur _ _ _ hi]
    exact hf.width _ (Array.getElem_mem hi)
  · intro e he
    rw [hev, List.mem_flatMap] at he
    obtain ⟨i, hi, he⟩ := he
    exact ⟨i, List.mem_range.mp hi, he⟩

private theorem EvaluatedTable.nonempty {params : Array F} {pvs : List (Array F)}
    {heights : List (Option Nat)} {events : List Event} {a : Air}
    (c : EvaluatedTable params pvs heights events a) (required : c.shape.required = true) :
    0 < (c.trace.getD #[]).size := by
  have hf := table_facts _ _ _ _ _ _ _ c.success
  obtain ⟨k, hk⟩ := hf.height_of_required required
  obtain ⟨rows, ht, hsz, _⟩ := hf.present k hk
  rw [ht, Option.getD_some, hsz]
  exact Nat.two_pow_pos k

end VLean.J0
