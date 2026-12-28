import Proof.K.AxiomSets.Expression
import Proof.K.AxiomSets.Points
import Proof.CoreLocality.Theorems

/-! A projection inherits the target's axiom set. Its owner is recovered
from the type lookup in the projection rule after restricting that
derivation to a closed set of declarations. This yields support for the
whole term without requiring an AXSET edge to the owner. -/

set_option autoImplicit false
namespace VLean.K.AxiomSets
attribute [local irreducible] VLean.K.setupParams
open Swirl Core CoreSoundness TermAdmission Expressions
open Expression (SlotBelow)
open EndToEnd (Block Prepared Claim StatementOpening)
open J0.Encoding (logOf)

theorem references_of_kept {Γ : Families.Context} {keep : Nat → Prop} {e t : VLean.Expr}
    (stable : Locality.Closed Γ.1 Γ.2 keep)
    (typed : Core.Check Γ.1 Γ.2 e t) (closed : e.fvb = 0)
    (kept : Locality.Kept keep e) : TermAdmission.References keep e := by
  have sliced := (coreLocality Γ.1 Γ.2 keep keep stable (fun _ h => h)
    (.check e t) kept typed).2
  exact closedCheckReferences (Γ := (Locality.source Γ.1 keep, Locality.tables Γ.2 keep))
    (fun _ ⟨_, _, _, member, _⟩ => member) sliced closed

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {log : J0.Log} {d : Decoders} {bound : List J0.Digest}

theorem ExprBelow.kept {id : F} (below : ExprBelow events log id bound)
    (batch : Batch key params pvs heights traces events) (checks : Checks key)
    (exprs : Expressions.checkInventory key = true)
    (sites : Expression.checkInventory key = true)
    (setup : SetupLogged params log) (signed : Union.EmptySigned params)
    (compress : UnitCompressLogged log events) (good : ¬J0.Bad log)
    {keep : Nat → Prop} (included : ∀ i, SlotBelow d events log bound i → keep i) :
    Locality.Kept keep (readExpr d traces id) := by
  obtain ⟨_, ⟨_, _, _, _, _, _, _, sent⟩, opened⟩ := below
  have refs := Expression.references_of_request (d := d) batch exprs sites checks.inventory
    checks.order checks.prefixes checks.unions setup signed compress good sent opened
  exact (refs.mono included (fun _ h => h)).kept

/-- The selected provider fixes one permitted bound for the theorem's type
and its actual proof body. For any closed set of declarations that includes
the explicit dependencies under this bound, both checked terms have full
syntactic support in that set, including every projection owner. -/
theorem statement_support {claim : Claim} {pub : EndToEnd.Public} {p : Equiv.Perm Block}
    {seen : Finset Block} {route : ExportCore.Route} {a : Air} {r : Frame} {out : List Event}
    (prepared : Prepared K.setupParams pub p seen)
    (batch : Batch key (pub.setup.params .K) pvs heights traces events)
    (checks : Checks key) (exprs : Expressions.checkInventory key = true)
    (sites : Expression.checkInventory key = true)
    (compress : UnitCompressLogged (logOf p seen) events)
    (good : ¬J0.Bad (logOf p seen)) (member : a ∈ key.circuit.airs)
    (h : ExportCore.ActiveRow route a (pub.setup.params .K) r out events)
    (selected : route.air = 203)
    (statement : StatementOpening p seen claim (route.entry (pub.setup.params .K) r)) :
    ∃ support : List J0.Digest, support.length ≤ 3 ∧
      (∀ addr ∈ support, Permitted (logOf p seen) claim addr) ∧
      ∀ (keep : Nat → Prop), (∀ i, SlotBelow d events (logOf p seen) support i → keep i) →
        ∀ Γ : Families.Context, Locality.Closed Γ.1 Γ.2 keep →
          ∀ j ∈ [33, 34], let term := readExpr d traces (cell r.cur j)
          term.fvb = 0 → ∀ t, Core.Check Γ.1 Γ.2 term t → TermAdmission.References keep term := by
  obtain ⟨bound, len, allowed, type, body⟩ := statement_dependencies prepared batch checks
    compress good member h selected statement
  obtain ⟨_, _, run, le⟩ := prepared.kernelRun
  refine ⟨bound, len, allowed, ?_⟩
  intro keep included Γ stable j chosen term closed t typed
  have below : ExprBelow events (logOf p seen) (cell r.cur j) bound := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at chosen
    rcases chosen with rfl | rfl
    · exact type
    · exact body
  exact references_of_kept (Γ := Γ) stable typed closed (below.kept batch checks exprs sites
    (setup_of_prepared prepared) (Union.empty_signed_of_run run le) compress good included)

end VLean.K.AxiomSets
