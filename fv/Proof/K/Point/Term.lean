import Proof.K.Point.Ranked
import Proof.K.Stores
import Spec.TermAdmission.PublicAxioms

/-! Interpret AIR 203 using the existing theorem-admission rule. The
judgment hypotheses apply only to routed providers at strictly smaller
ranks. Equal indices discharge the two optional premises directly. -/

set_option autoImplicit false
namespace VLean.K.Point
open Swirl Core Core.Families Core.Admission JudgmentRouting

/-- A batch shares the interpretation of store indices across all its
judgments. A change of declaration numbering is allowed across batches. -/
structure Reading where
  expr : F → VLean.Expr
  level : F → VLean.Level
  slot : F → Nat

def Reading.theoremDecl (d : Reading) (r : Frame) (name : ConLeche.Name) : Core.Admission.Point :=
  ⟨d.slot (cell r.cur 30), name, (cell r.cur 32).val, d.expr (cell r.cur 33),
    .theoremDecl (d.expr (cell r.cur 34))⟩

/-- The portion of the store interpretation needed for the sort check. -/
structure ReadsSort (d : Reading) (traces : List (Option Trace)) : Prop where
  sort : ∀ {arity trace j id fields},
    Stores.ReadAt traces (.expr arity) trace j id fields →
    cell (frameAt trace #[] j).cur 9 = 2 →
    d.expr id = .sort (d.level (cell (frameAt trace #[] j).cur 10))
  zero : ∀ {trace j id fields}, Stores.ReadAt traces .level trace j id fields →
    cell (frameAt trace #[] j).cur 11 = 1 → (d.level id).isZero = true

/-- Induction hypotheses in the preceding context. These use the original
term-level judgments and retain the mode of the DefEq request. -/
structure Below (key : OracleCircuit) (params : Array F) (pvs : List (Array F))
    (traces : List (Option Trace)) (events : List Event) (d : Reading)
    (Γ : Context) (parent : Nat) : Prop where
  check : ∀ {x y k : F}, k.val < parent →
    HasProvider key params pvs traces events 18 [x, y, k] →
    Check Γ.1 Γ.2 (d.expr x) (d.expr y)
  infer : ∀ {x y k : F}, k.val < parent →
    HasProvider key params pvs traces events 19 [x, y, k] →
    Infer Γ.1 Γ.2 (d.expr x) (d.expr y)
  red : ∀ {x y k : F}, k.val < parent →
    HasProvider key params pvs traces events 20 [x, y, k] →
    Red Γ.1 Γ.2 (d.expr x) (d.expr y)
  defeq : ∀ {x y k : F} {mode : Bool}, k.val < parent →
    HasProvider key params pvs traces events 21 [x, y, if mode then 1 else 0, k] →
    DefEq Γ.1 Γ.2 (d.expr x) (d.expr y) mode

/-- Apply the exact type formation, proof checking and conversion premises
of the point rule to the fields from the two store lookups. -/
theorem TheoremAdmissionProviders.pointStep {key : OracleCircuit} {params : Array F}
    {pvs : List (Array F)} {traces : List (Option Trace)} {r : Frame} {events : List Event}
    {d : Reading} {Γ : Context} {name : ConLeche.Name} {reserved : Core.Admission.Point → Prop}
    (h : TheoremAdmissionProviders key params pvs traces r events)
    (descent : Ranks.TheoremAdmissionRankDescent r)
    (stores : TheoremAdmissionStoreRows r traces) (read : ReadsSort d traces)
    (ih : Below key params pvs traces events d Γ (Ranks.parentRank r).val)
    (fresh : Fresh Γ (d.slot (cell r.cur 30)))
    (authentic : reserved (d.theoremDecl r name))
    (typeClosed : Closed (cell r.cur 32).val (d.expr (cell r.cur 33)))
    (proofClosed : Closed (cell r.cur 32).val (d.expr (cell r.cur 34))) :
    PointStep reserved Γ (d.theoremDecl r name) (publishPoint Γ (d.theoremDecl r name)) := by
  obtain ⟨_, _, _, sortAt, tag, level⟩ := stores.sort
  obtain ⟨_, _, levelAt, zero⟩ := stores.level
  have sort := read.sort sortAt tag
  rw [level] at sort
  refine .admit fresh authentic typeClosed (d.level (cell r.cur 54))
    ⟨_, ih.check descent.typeCheck h.typeCheck, ?_⟩ ?_ (fun _ _ => read.zero levelAt zero)
  · rw [← sort]
    rcases h.typeReduction with ⟨_, same⟩ | ⟨on, _, provider⟩
    · exact .inl (congrArg d.expr same)
    · exact .inr (ih.red (descent.typeReduction on) provider)
  · intro proof eq
    change some (d.expr (cell r.cur 34)) = some proof at eq
    cases Option.some.inj eq
    refine ⟨proofClosed, _, ih.check descent.proofCheck h.proofCheck, ?_⟩
    rcases h.proofConversion with ⟨_, same⟩ | ⟨on, _, provider⟩
    · exact .inl (congrArg d.expr same)
    · exact .inr (ih.defeq (mode := false) (descent.proofConversion on) provider)

theorem standard_theorem {prior : List Declaration} (standard : TermAdmission.StandardAxiomsOnly prior)
    (d : Reading) (r : Frame) (name : ConLeche.Name) :
    TermAdmission.StandardAxiomsOnly (.point (d.theoremDecl r name) :: prior) := by
  intro later p earlier eq axiomEq
  cases later with
  | nil =>
    have same := List.cons.inj eq
    cases Declaration.point.inj same.1
    contradiction
  | cons _ rest => exact standard rest p earlier (List.cons.inj eq).2 axiomEq

end VLean.K.Point
