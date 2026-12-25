import Proof.EndToEnd.Readback.Match.Table
import Proof.EndToEnd.Selection.Pins
import Proof.EndToEnd.Selection.Literal.History
import Proof.EndToEnd.Selection.Literal.Names
import Proof.EndToEnd.Selection.Reach
import Proof.EndToEnd.Selection.Quotient.Closure

/-! Resolve the edges that the claim's terms do not spell out. A literal
needs its primitive declarations, and a quotient needs equality and, for the
lift, its constructor. All other edges are handled by explicit references. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Selection
open Swirl Core.Admission Core.Families TermAdmission
open K.History (Admitted Assignment)
open J0.Encoding (logOf)
open Encoder (addressName pointHeader pointTag pointBodies)
open private clean not_literal from Proof.EndToEnd.Selection.Literal.History

variable {key : OracleCircuit} {params : Array F} {log : J0.Log} {ids : Assignment}
  {ds kept : List Declaration} {Γ Δ : Context} {c : Claim} {e : K.Entry}
  {p : Equiv.Perm Block} {seen : Finset Block} {bound : List J0.Digest}
  {d d' : ConLeche.Declaration} {n : ConLeche.Name} {names : ConLeche.Name → ConLeche.Name}

private theorem of_named_pin (env : SelectionSetup key params log ids)
    (small : Admitted ids log kept Δ) (owns : n ∈ d.constants.map (·.name))
    {z : J0.Digest} (context : ContextAddress log c z) (read : addressName log z = n)
    (present : ∃ i, (i,n) ∈ historyEntries kept)
    (pin : ∃ j : Pins.Index, Pins.label j = n ∧ z = K.Slot.Reserved.addressPin params j) :
    Located ids log c Δ d := by
  obtain ⟨i, old⟩ := present
  obtain ⟨j, label, rfl⟩ := pin
  have eq := ids.labels ((small.recorded.named old).trans (label.symm.trans (env.rules.named j).symm))
  exact ⟨_,context,read ▸ owns,eq ▸ (typeInHistory small.reaches _).mpr ⟨_,old⟩⟩

private theorem point_paid {tag : F} {q : Point} (ok : Admits kept Δ)
    (kind : pointTag d = some tag) (source : PointSource names kept d tag q)
    (lit : Implicit n d) : Literal.Paid Δ.1 n := by
  have cases_ : Literal n (pointHeader d).type ∨ ∃ e ∈ pointBodies d, Literal n e := by
    cases d with
    | axiomDecl | thmDecl => exact .inl lit
    | defnDecl | opaqueDecl => exact lit.imp id fun h => ⟨_,List.mem_cons_self,h⟩
    | indDecl | quotDecl => cases kind
  obtain ⟨ty, body⟩ := Literal.point_safe ok source.member
  rw [← source.agrees.type, ← source.bodies] at cases_
  rcases cases_ with hit | ⟨e, mem, hit⟩
  · exact ty.paid hit
  · obtain ⟨v, has, rfl⟩ := List.mem_map.mp mem
    have ofBody : q.value.body? = some v := by
      cases h : q.value <;> simp [h, K.Point.bodies, PointValue.body?] at has ⊢ <;> exact has.symm
    exact (body v ofBody).paid hit

private theorem no_quot_literal (k : ConLeche.QuotKind) :
    ¬Literal n (ConLeche.quotPin k).toConstantVal.type := by
  apply not_literal
  cases k <;> decide

theorem located_implicit (selected : Selection ds kept Δ)
    (env : SelectionSetup key params (logOf p seen) ids) (checks : Checks key)
    (full : Admitted ids (logOf p seen) ds Γ)
    (archive : Archive key params (logOf p seen) ids bound ds kept Δ)
    (used : HasType Δ (ids.slot e.address)) (statement : StatementOpening p seen c e)
    (mem' : d' ∈ c.context) (owns : n ∈ d'.constants.map (·.name))
    (dep : ImplicitlyUsed ids (logOf p seen) c Δ n) : Located ids (logOf p seen) c Δ d' := by
  have small := selected.projection.admitted full env.rules.retain selected.admitted
  obtain ⟨ρ, eq, _, target, shared⟩ := archive.renaming selected env checks full statement
  obtain ⟨_, _, _, _, _, _, _, _, run, _⟩ := id statement
  obtain ⟨z,context,read⟩ := (ContextAddress.names_iff run env.setup.good n).mpr ⟨_,mem',owns⟩
  have paid : Literal.Paid Δ.1 n → Located ids (logOf p seen) c Δ d' := by
    rintro (⟨rfl,i,t,q,pin,typed⟩ | ⟨listed,⟨i,t,q,pin,typed⟩,slots⟩)
    · exact of_named_pin env small owns context read
        ⟨i, nat_history selected.admitted pin ⟨_,_,_,typed⟩⟩ (context_nat_pin env.setup context read)
    · exact of_named_pin env small owns context read
        (string_history selected.admitted pin ⟨_,_,_,typed⟩ slots _ listed)
        (context_literal_pin env.setup context read listed)
  rcases dep with targetLit | ⟨d, reach, ⟨x, cx, label, typed⟩, lit⟩
  · obtain ⟨src, present, matched⟩ := statement.published_target env.setup.good ids.distinct
      small.recorded small.reaches
      (by obtain ⟨_,_,_,t⟩ := used; exact fun fresh => fresh _ _ _ t) target shared
    exact paid (Literal.of_match small.reaches present matched (.inl targetLit))
  have mem := reach.mem
  have point {tag : F} (kind : pointTag d = some tag) : Literal.Paid Δ.1 n := by
    obtain ⟨q, source⟩ := point_source env.setup.good small shared mem kind cx label typed
    exact point_paid small.reaches kind source lit
  cases d with
  | axiomDecl | thmDecl | defnDecl | opaqueDecl => exact paid (point rfl)
  | indDecl cs np =>
    obtain ⟨_, k, inside, hit⟩ := lit
    obtain ⟨src, present, matched⟩ := family_dependency env.layout env.setup env.rules.packages
      env.rules.retain small shared mem cx label typed k inside
    exact paid (Literal.of_match small.reaches present matched hit)
  | quotDecl kind cv =>
    rcases lit with rfl | ⟨rfl,rfl⟩ | hit
    · obtain ⟨⟨q,present⟩,_⟩ := quotient_coverage env.setup small env.rules.named shared eq
        mem cx label typed
      exact of_named_pin env small owns context read ⟨_,(quotient_reads small.reaches present).1⟩
        (context_eq_pin env.setup context read)
    · by_contra off
      have avoided : SharedNames (logOf p seen) c ids.slot kept (avoid ConLeche.quotMkName ρ) :=
        shared_avoid small shared owns off
      have fixed := (avoid_of_ne (names := ρ) (m := ConLeche.eqName) (n := ConLeche.quotMkName)
        (by rw [eq]; decide)).trans eq
      have must := (quotient_coverage env.setup small env.rules.named avoided fixed mem cx label typed).2.1 rfl
      exact avoid_ne (by decide : ConLeche.quotMkName ≠ .anonymous) _ must
    · obtain ⟨_, _, _, _, resolved, built, _⟩ := run.resolved
      obtain ⟨_, each⟩ := run.quotient_package env.setup.good env.setup.functional resolved built
      rw [(each mem).1] at hit
      exact (no_quot_literal _ hit).elim

theorem dependencies_located (selected : Selection ds kept Δ)
    (env : SelectionSetup key params (logOf p seen) ids) (checks : Checks key)
    (full : Admitted ids (logOf p seen) ds Γ)
    (archive : Archive key params (logOf p seen) ids bound ds kept Δ)
    (used : HasType Δ (ids.slot e.address)) (statement : StatementOpening p seen c e) :
    ∀ d, Encoder.Reachable c d → Located ids (logOf p seen) c Δ d :=
  located_of_implicit selected env checks full archive used statement fun _ mem _ owns =>
    located_implicit selected env checks full archive used statement mem owns

end VLean.EndToEnd.Selection

#print axioms VLean.EndToEnd.Selection.dependencies_located
