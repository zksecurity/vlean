import Proof.K.AxiomSets.FamilySupport
import Proof.K.History.Locality.Family.Stages
import Proof.K.History.Locality.Point

/-! Replay supported declarations in a smaller context. The source can
have additional typed declarations. Only the slots in the selected set
must agree, including those used implicitly by literal rules. -/
set_option autoImplicit false
namespace VLean.K.AxiomSets
open Swirl Core.Admission Core.Families
open CoreSoundness.Locality (Kept)
open History (Assignment)
open History.Closure (keptMono MemberKept)
open History.Locality (Transfer EntriesKept)

variable {key : OracleCircuit} {params : Array F} {log : J0.Log} {b : History.Batch key params log}
  {ids : Assignment} {bound : List J0.Digest} {keep : Nat → Prop} {B : Core.Families.Block}
  {Γ Δ after : Context} {roles : Roles} {ann : Nat → Option Nat}

/-- All of a family's published terms, including every recursor equation,
are retained as soon as its declared axiom set is in the slice. -/
theorem Supported.members_kept (support : Supported b ids bound ⟨B, []⟩)
    (inside : ∀ i, Within b ids bound i → keep i) :
    EntriesKept keep B ∧ ∀ m ∈ B.members, MemberKept keep m := by
  have entry (e : Core.Families.Entry) (mem : e ∈ B.entries) :
      e.constant ∈ (Nested.PublicBlock.mk B []).constants :=
    List.mem_append_left _ (List.mem_map.mpr ⟨e, mem, rfl⟩)
  have type (x : Constant) (member : ∃ e ∈ B.entries, e.constant = x) : Kept keep x.type := by
    obtain ⟨e, mem, rfl⟩ := member
    exact keptMono inside (support.types _ (entry e mem))
  refine ⟨fun e mem => inside _ (support.members _ (entry e mem)), ?_⟩
  intro m mem
  refine ⟨type _ (History.Closure.formerEntry mem), type _ (History.Closure.recursorEntry mem), ?_⟩
  intro c hc
  refine ⟨type c.toConstant (History.Closure.ctorEntry mem hc), keptMono inside ?_⟩
  let rules := m.ctors.map fun x => Nested.RuleRecord.mk x.index x.numFields x.rhs
  let recursor : Nested.RecursorRecord := ⟨m.recursor, m.numIndices, rules⟩
  have present : recursor ∈ (Nested.PublicBlock.mk B []).recursors :=
    List.mem_append_left _ (List.mem_map.mpr ⟨m, mem, rfl⟩)
  exact support.rules _ present ⟨c.index, c.numFields, c.rhs⟩ (List.mem_map.mpr ⟨c, hc, rfl⟩)

theorem Supported.replay (support : Supported b ids bound ⟨B, []⟩)
    (inside : ∀ i, Within b ids bound i → keep i) (base : Transfer keep Γ Δ)
    (step : FamilyStep roles ann Γ B after) :
    FamilyStep roles ann Δ B (published roles Δ B) := by
  obtain ⟨entries, terms⟩ := support.members_kept inside
  exact History.Locality.familyStep_of_kept entries terms
    (History.Locality.Stages.of_base base entries terms) step

structure PointSupport (keep : Nat → Prop) (q : Core.Admission.Point) : Prop where
  type : Kept keep q.type
  body : ∀ v, q.value.body? = some v → Kept keep v

theorem PointSupport.replay {q : Core.Admission.Point} {auth : Core.Admission.Point → Prop}
    (support : PointSupport keep q) (base : Transfer keep Γ Δ) (fresh : Fresh Δ q.index)
    (step : PointStep auth Γ q (publishPoint Γ q)) : PointStep auth Δ q (publishPoint Δ q) :=
  History.Locality.pointStep_of_kept base.closed base.agree support.type support.body fresh step

theorem point_support (layout : History.Layout key) (setup : History.Setup params log)
    (checks : Checks key) (logged : SetupLogged params log) (signed : Union.EmptySigned params)
    {route : ExportCore.Route} {a : Air} {r : Frame} {out : List Event}
    (member : a ∈ key.circuit.airs) (row : ExportCore.ActiveRow route a params r out b.events)
    (point : route.air ∈ [201,202,203,204]) (opening : Opens log bound (route.entry params r).axiomSet)
    (sorted : bound.Pairwise (· < ·)) (inside : ∀ i, Within b ids bound i → keep i)
    (name : ConLeche.Name) :
    let q := (b.reading ids).point route.air r name
    PointSupport keep q ∧ (q.value = .axiomDecl → (route.entry params r).address ∈ bound) := by
  have keepExpr {i} (h : ExprBelow b.events log i bound) :=
    h.kept b.evaluated checks layout.points.expressions layout.exprSlots logged signed b.logged
      setup.good (d := b.localReader ids) inside
  obtain ⟨ty, rest⟩ := point_dependencies b.evaluated checks logged signed b.logged setup.good
    member row point opening sorted
  have type := keepExpr ty
  rcases rest with ⟨ax,_⟩ | ⟨other,value⟩
  · have permitted := axiom_mem b.evaluated checks logged signed b.logged setup.good
      layout.points.axiomRow layout.points.judgments layout.points.ranks member row ax opening sorted
    rw [ax] at type ⊢
    exact ⟨⟨type, fun _ h => nomatch h⟩, fun _ => permitted⟩
  · have body := keepExpr value
    simp only [List.mem_cons, List.not_mem_nil, or_false] at point
    rcases point with ax|defn|thm|opaqueRow
    · exact (other ax).elim
    all_goals
      first | rw [defn] at type ⊢ | rw [thm] at type ⊢ | rw [opaqueRow] at type ⊢
      refine ⟨⟨type, fun v h => ?_⟩, fun h => nomatch h⟩
      change some _ = some v at h
      exact Option.some.inj h ▸ body

end VLean.K.AxiomSets
