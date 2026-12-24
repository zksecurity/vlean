import Proof.K.History.Members

/-! Order package installations by the rank at which a declaration is
complete. A member used only as an export can be processed after the local
requests. The induction needs a step for one declaration, and neither
assumes a common enumeration of the traces nor assigns a rank to a batch. -/

set_option autoImplicit false
namespace VLean.K.History.Batch
open Swirl Core.Admission Expressions
open Core.Families (Context)
open ExportCore (Route ActiveRow ProviderRow Limbs paramDigest)
open GroupedExport (Declared)

variable {key : OracleCircuit} {params : Array F} {log : J0.Log}
  {b : Batch key params log} {ids : Assignment} {ds later : List Declaration}
  {Γ : Context} {limit n : Nat}

/-- All selected declaration routes which are handled as packages. -/
structure Package (b : Batch key params log) where
  route : Route
  air : Air
  frame : Frame
  out : List Event
  kind : F
  arity : F
  ty : F
  rest : List F
  member : air ∈ key.circuit.airs
  active : ActiveRow route air params frame out b.events
  selected : route.air ∈ [211,212,213,214,242]
  read : ((7, cell frame.cur route.occurrence :: kind :: arity :: ty :: rest), (1 : F)) ∈ b.events

namespace Package
variable (x : Package b)

abbrev id := cell x.frame.cur x.route.occurrence
abbrev address := (x.route.entry params x.frame).address

/-- A local source is processed at its last rank, even if some of the
types in the block became available earlier. -/
inductive Needed : Nat → Prop
  | source {v hasValue ax last : F} {tail : List F}
      (record : x.rest = v :: hasValue :: ax :: last :: tail)
      (source : Slot.SourceRow key params b.events 26 x.id [last] x.route x.air x.frame x.out) :
      Needed last.val
  | exported {bus : Nat} {index : F} {core : J0.Digest}
      (provider : ProviderRow x.route x.air params x.frame x.out b.events bus index core) :
      Needed (2 ^ 28)

def Seen (ids : Assignment) (ds : List Declaration) :=
  Declared ds (ids.slot x.address) x.arity.val (readExpr (b.localReader ids) b.w.traces x.ty)

theorem Seen.extend {x : Package b} (seen : x.Seen ids ds) (inc : List.IsSuffix ds later) :
    x.Seen ids later := extend_declared seen inc

private abbrev Index := (Fin 8 → F) × F × F

private theorem width : x.address.length = 8 := by
  unfold address Route.entry
  split
  · next _ address _ _ _ _ => cases address <;> simp [Limbs.read, Limbs.exprs]
  · simp [paramDigest]

private def index : Index :=
  ((fun i => x.address[i.val]'(x.width.symm ▸ i.isLt)), x.arity, x.ty)

private theorem transfer {y : Package b} (seen : x.Seen ids ds) (same : x.index = y.index) :
    y.Seen ids ds := by
  simp only [index, Prod.mk.injEq] at same
  have eq : x.address = y.address := by
    apply List.ext_getElem (x.width.trans y.width.symm)
    intro i hi _
    exact congrFun same.1 ⟨i, by rwa [x.width] at hi⟩
  unfold Seen at *
  rwa [← eq, ← same.2.1, ← same.2.2]

end Package

/-- Every declaration before this rank has the requested type in the history. -/
def Covered (b : Batch key params log) (ids : Assignment) (ds : List Declaration) (n : Nat) :=
  ∀ x : Package b, ∀ {k}, k < n → x.Needed k → x.Seen ids ds

theorem Covered.extend (old : b.Covered ids ds n) (inc : List.IsSuffix ds later) :
    b.Covered ids later n := fun x _ lt used => (old x lt used).extend inc

private def throughRank (limit : Nat) : Nat := if limit = 2 ^ 28 then limit + 1 else limit

theorem Covered.members (all : b.Covered ids ds (throughRank limit)) : b.Members ids ds limit := by
  intro route a r out kind arity ty rest member active selected id read use
  let x : Package b := ⟨route, a, r, out, kind, arity, ty, rest, member, active, selected, read⟩
  rcases use with ⟨v, hasValue, ax, last, tail, record, lt, source⟩ | ⟨rfl, _, _, _, provider⟩
  · exact all x (k := last.val) (by unfold throughRank; split <;> omega) (.source record source)
  · exact all x (k := 2 ^ 28) (by simp [throughRank]) (.exported provider)

/-- A single package step can use the declaration history at the cut and
all package members completed strictly earlier. A duplicate publication
can be served directly from that history. -/
def StepAt (b : Batch key params log) (ids : Assignment) (limit n : Nat) : Prop :=
  ∀ {ds Γ}, Admitted ids log ds Γ → Supplies ids log ds b.events →
    b.Earlier ids ds limit → b.Covered ids ds n →
    ∀ x : Package b, x.Needed n →
      ∃ later Δ, List.IsSuffix ds later ∧ Admitted ids log later Δ ∧ x.Seen ids later

private theorem fill (step : b.StepAt ids limit n) (ok : Admitted ids log ds Γ)
    (inputs : Supplies ids log ds b.events) (before : b.Earlier ids ds limit)
    (past : b.Covered ids ds n) (xs : List Package.Index) :
    ∃ later Δ, List.IsSuffix ds later ∧ Admitted ids log later Δ ∧
      ∀ x : Package b, x.Needed n → x.index ∈ xs → x.Seen ids later := by
  induction xs with
  | nil => exact ⟨ds, Γ, List.suffix_refl _, ok, fun _ _ h => by contradiction⟩
  | cons i xs ih =>
    obtain ⟨prior, before', inc, valid, served⟩ := ih
    by_cases found : ∃ x : Package b, x.Needed n ∧ x.index = i
    · obtain ⟨x, used, same⟩ := found
      obtain ⟨later, after, more, valid', seen⟩ :=
        step valid (inputs.extend inc) (before.weaken inc) (past.extend inc) x used
      refine ⟨later, after, inc.trans more, valid', ?_⟩
      intro y demand listed
      rcases List.mem_cons.mp listed with eq | tail
      · exact x.transfer seen (same.trans eq.symm)
      · exact (served y demand tail).extend more
    · refine ⟨prior, before', inc, valid, ?_⟩
      intro y demand listed
      rcases List.mem_cons.mp listed with eq | tail
      · exact (found ⟨y, demand, eq⟩).elim
      · exact served y demand tail

private theorem enumerate (α : Type) [Fintype α] : ∃ xs : List α, ∀ x : α, x ∈ xs :=
  ⟨Finset.univ.toList, fun x => Finset.mem_toList.mpr (Finset.mem_univ x)⟩

theorem cover (steps : ∀ k < n, b.StepAt ids limit k)
    (ok : Admitted ids log ds Γ) (inputs : Supplies ids log ds b.events)
    (before : b.Earlier ids ds limit) :
    ∃ later Δ, List.IsSuffix ds later ∧ Admitted ids log later Δ ∧ b.Covered ids later n := by
  induction n with
  | zero => exact ⟨ds, Γ, List.suffix_refl _, ok, fun _ _ lt => (Nat.not_lt_zero _ lt).elim⟩
  | succ n ih =>
    obtain ⟨prior, _, inc, valid, past⟩ := ih fun k lt => steps k (Nat.lt_succ_of_lt lt)
    obtain ⟨xs, complete⟩ := enumerate Package.Index
    obtain ⟨later, after, more, valid', served⟩ :=
      fill (steps n n.lt_succ_self) valid (inputs.extend inc) (before.weaken inc) past
        xs
    refine ⟨later, after, inc.trans more, valid', ?_⟩
    intro x k lt needed
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with earlier | rfl
    · exact (past x earlier needed).extend more
    · exact served x needed (complete _)

theorem install_of_steps
    (steps : ∀ {limit n}, b.Cut limit → (n < limit ∨ limit = 2 ^ 28 ∧ n = limit) →
      b.StepAt ids limit n) : b.Install ids := by
  intro ds Γ limit cut ok inputs before
  have all : ∀ n < throughRank limit, b.StepAt ids limit n := by
    intro n lt
    apply steps cut
    unfold throughRank at lt
    split at lt <;> omega
  obtain ⟨later, after, inc, valid, covered⟩ := cover all ok inputs before
  exact ⟨later, after, inc, valid, covered.members⟩

end VLean.K.History.Batch
