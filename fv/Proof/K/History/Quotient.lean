import Proof.K.History.Quotient.Spans
import Proof.K.History.Quotient.Row
import Proof.K.History.Start

/-! The quotient case of the package induction. A request for a member
already in the history needs no judgment. For a new member, the packages
and points before the rank of the row justify its checks. The
AdmissionSpan request rules out a family straddling that rank. -/

set_option autoImplicit false
namespace VLean.K.History.Batch
open Swirl Core Core.Admission TermAdmission
open Core.Families (Context)
open EndToEnd.Pins (Named)
open ExportCore (Route ActiveRow paramDigest)
open Point.Quotient (admissionRoute parentRank part memberPin)

variable {key : OracleCircuit} {params : Array F} {log : J0.Log} {b : Batch key params log}
  {ids : Assignment} {ds : List Declaration} {Γ : Context} {limit n : Nat}

/-- The premises supplied by the caller for a new quotient declaration, in
the form used for ordinary declarations in `Conditions`. -/
structure QuotientConditions (b : Batch key params log) (ids : Assignment) : Prop where
  fresh : ∀ {ds Γ} {i : Fin 4} {a : Air} {r : Frame} {out : List Event},
    a ∈ key.circuit.airs → ActiveRow (admissionRoute i) a params r out b.events →
    Admitted ids log ds Γ → Supplies ids log ds b.events →
    b.Earlier ids ds (parentRank i r).val → b.Blocks ids Γ (parentRank i r).val →
    let q := Point.Quotient.entry params (b.localReader ids) ids.slot i r
    Fresh Γ q.index →
      ids.keep (.quotient q :: ds) (publishQuotient Γ q)

/-- The package step for the AIRs in one class. -/
def StepOn (b : Batch key params log) (ids : Assignment) (limit n : Nat)
    (selected : Nat → Prop) : Prop :=
  ∀ {ds Γ}, Admitted ids log ds Γ → Supplies ids log ds b.events →
    b.Earlier ids ds limit → b.Covered ids ds n →
    ∀ x : Package b, selected x.route.air → x.Needed n →
      ∃ later Δ, List.IsSuffix ds later ∧ Admitted ids log later Δ ∧ x.Seen ids later

namespace Package

/-- An installed quotient declaration serves every row for its address. -/
theorem quotient_seen (layout : Layout key) (setup : Setup params log) (named : Named params ids)
    (ok : Admitted ids log ds Γ) (x : Package b) {i : Fin 4} (route : x.route = admissionRoute i)
    {q : QuotientEntry} (mem : Declaration.quotient q ∈ ds)
    (index : q.index = ids.slot (paramDigest params (memberPin i))) (role : q.part = part i) :
    x.Seen ids ds := by
  obtain ⟨_, a, r, out, kind, arity, ty, rest, member, active, _, read⟩ := x
  subst route
  have fields := b.quotient_record layout member active read
  have tail := (List.cons.inj fields).2
  obtain rfl : arity = cell r.cur 21 := (List.cons.inj tail).1
  obtain rfl : ty = cell r.cur 22 := (List.cons.inj (List.cons.inj tail).2).1
  change GroupedExport.Declared ds (ids.slot ((admissionRoute i).entry params r).address)
    (cell r.cur 21).val (Expressions.readExpr (b.localReader ids) b.w.traces (cell r.cur 22))
  rw [quotient_address setup, b.quotient_type_read layout setup member active,
    (b.quotient_premises layout member active).ownArity]
  exact Quotient.declared_of_mem named ok mem index role

/-- Reuse needs neither the tables nor the judgments of this batch. -/
theorem quotient_reuse (layout : Layout key) (setup : Setup params log) (named : Named params ids)
    (ok : Admitted ids log ds Γ) (x : Package b) {i : Fin 4} (route : x.route = admissionRoute i)
    (typed : HasType Γ (ids.slot (paramDigest params (memberPin i)))) : x.Seen ids ds := by
  obtain ⟨q, mem, index, role⟩ := Quotient.quotient_at setup ok i typed
  exact x.quotient_seen layout setup named ok route mem index role

/-- The rank in the slot record is that of the admission. An export is
served after all local ranks. -/
theorem quotient_rank (layout : Layout key) (x : Package b) {i : Fin 4}
    (route : x.route = admissionRoute i) (used : x.Needed n) : (parentRank i x.frame).val ≤ n := by
  obtain ⟨_, a, r, out, kind, arity, ty, rest, member, active, _, read⟩ := x
  subst route
  have premises := b.quotient_premises layout member active
  cases used with
  | @source v hasValue ax last tail record _ =>
    have fields := b.quotient_record layout member active read
    change rest = _ at record
    subst rest
    have same := congrArg (fun l : List F => l[6]?.getD 0) fields
    change last = cell r.cur 26 at same
    exact (congrArg Fin.val (same.trans premises.ownRank)).ge
  | exported _ => exact premises.parentBound.le

end Package

/-- Every quotient package has a history extension which declares it. -/
theorem quotient_step (layout : Layout key) (setup : Setup params log) (checks : MemberChecks key)
    (spans : Quotient.checkSpans key = true) (named : Named params ids)
    (conditions : b.QuotientConditions ids) (shared : b.Conditions ids) (le : n ≤ limit) :
    b.StepOn ids limit n (· = 211) := by
  intro ds Γ ok imports before covered x quotient used
  obtain ⟨i, route⟩ := Point.Quotient.route_cases x.active.listed quotient
  by_cases typed : HasType Γ (ids.slot (paramDigest params (memberPin i)))
  · exact ⟨ds, Γ, List.suffix_refl _, ok, x.quotient_reuse layout setup named ok route typed⟩
  have fresh : Fresh Γ (ids.slot (paramDigest params (memberPin i))) :=
    fun u t q known => typed ⟨u, t, q, known⟩
  have active : ActiveRow (admissionRoute i) x.air params x.frame x.out b.events :=
    route ▸ x.active
  have rank := x.quotient_rank layout route used
  have points : b.Earlier ids ds (parentRank i x.frame).val := earlier_at_start before (rank.trans le)
  have blocks : b.Blocks ids Γ (parentRank i x.frame).val :=
    covered.blocks checks ok (Quotient.span_request spans x.member active) rank
  let q := Point.Quotient.entry params (b.localReader ids) ids.slot i x.frame
  have index : q.index = ids.slot (paramDigest params (memberPin i)) :=
    b.quotient_index layout x.member active
  have unused : Fresh Γ q.index := index.symm ▸ fresh
  have pending := shared.pending ok imports
  have keep : ids.keep (.quotient q :: ds) (publishQuotient Γ q) :=
    conditions.fresh x.member active ok imports points blocks unused
  have step := b.quotient_admission layout setup ok imports x.member active points blocks pending fresh
  have valid : Admitted ids log (.quotient q :: ds) (publishQuotient Γ q) :=
    ⟨.quotient ok.reaches (Quotient.newNames named ok index rfl unused) step,
      Quotient.recorded setup named ok.recorded index rfl, keep⟩
  exact ⟨_, _, List.suffix_cons _ _, valid,
    x.quotient_seen layout setup named valid route List.mem_cons_self index rfl⟩

/-- Only the grouped families remain to be supplied by the caller. -/
theorem stepAt_of_grouped (layout : Layout key) (setup : Setup params log)
    (checks : MemberChecks key) (spans : Quotient.checkSpans key = true)
    (named : Named params ids) (conditions : b.QuotientConditions ids) (shared : b.Conditions ids) (le : n ≤ limit)
    (grouped : b.StepOn ids limit n (· ∈ [212,213,214,242])) : b.StepAt ids limit n := by
  intro ds Γ ok imports before covered x used
  rcases List.mem_cons.mp x.selected with quotient | family
  · exact b.quotient_step layout setup checks spans named conditions shared le ok imports before covered
      x quotient used
  · exact grouped ok imports before covered x family used

end VLean.K.History.Batch
