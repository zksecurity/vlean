import Proof.K.Derivation

/-! Composition at the boundary of one kernel witness. An interpretation
can carry different facts for declarations and judgments. Only the address,
interface and axiom commitments are shared across batches. -/

set_option autoImplicit false
namespace VLean.K
open Swirl EndToEnd
open J0.Encoding (logOf)

/-- The three fields hashed by CORE. -/
structure Entry where
  address : J0.Digest
  info : J0.Digest
  axiomSet : J0.Digest

def Entry.Opens (log : J0.Log) (core : J0.Digest) (e : Entry) : Prop :=
  J0.Hash log 81 [e.address, e.info, e.axiomSet] core

theorem Entry.unique {log : J0.Log} {core : J0.Digest} {x y : Entry}
    (good : ¬J0.Bad log) (a : Entry.Opens log core x) (b : Entry.Opens log core y) : x = y := by
  have eq := (J0.Hash.unique good a b).2
  cases x
  cases y
  simp only [List.cons.injEq] at eq
  obtain ⟨rfl, rfl, rfl, _⟩ := eq
  rfl

/-- An import must come with an opening, even when the consumer has no
reason to reconstruct a declaration body. -/
def Backed (log : J0.Log) (valid : Entry → Prop) (core : J0.Digest) : Prop :=
  ∃ e, Entry.Opens log core e ∧ valid e

theorem Backed.read {log : J0.Log} {valid : Entry → Prop} {core : J0.Digest} {e : Entry}
    (h : Backed log valid core) (good : ¬J0.Bad log) (opening : Entry.Opens log core e) :
    valid e := by
  obtain ⟨original, source, ok⟩ := h
  rwa [← Entry.unique good source opening]

/-- The two relevant kinds of import use in a batch. AIR 2 indexes them
by declaration slot or by judgment occurrence. -/
def ImportsBacked (log : J0.Log) (valid : Entry → Prop) (events : List Event) : Prop :=
  (∀ msg, ((41, msg), (1 : F)) ∈ events → Backed log valid (msg.drop 1)) ∧
  (∀ msg, ((119, msg), (-1 : F)) ∈ events → Backed log valid (msg.drop 1))

/-- The local proof obligation. It concerns a single K evaluation and
rank-zero premises. It has no reference to probability, the recursion tree,
the consumer or the accumulator path. -/
def PreservesEntries (key : OracleCircuit) (params : Array F) (log : J0.Log)
    (valid : Entry → Prop) : Prop :=
  ∀ (imports exports : Digest) (heights : List (Option Nat)) (traces : List (Option Trace))
    (events boundary : List Event),
    evaluate key.circuit params (kernelPVs imports exports) heights traces = some events →
    Balanced (events ++ boundary) → (∀ e ∈ boundary, e.1.1 = 2) →
    UnitCompressLogged log events → ImportsBacked log valid events →
    ∀ core, Exports.CoreRequested events core → Backed log valid core

theorem derived_backed {key : OracleCircuit} {params : Array F}
    {p : Equiv.Perm Block} {seen : Finset Block} {core : J0.Digest} {valid : Entry → Prop}
    (check : KeyChecks key) (good : ¬J0.Bad (logOf p seen))
    (setup : Exports.SetupLogged params (logOf p seen))
    (step : PreservesEntries key params (logOf p seen) valid)
    (derived : Derived key params p seen core) : Backed (logOf p seen) valid core := by
  refine derived_induction check good ?_ derived
  intro w imports exports events trace result batch prior opened
  have boundary : ∀ e ∈ w.providers.map (providerEvent p key), e.1.1 = 2 := by
    intro e he
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp he
    exact check.compressBus
  have eval := batch.evaluation
  rw [batch.pv] at eval
  have preserve := step imports exports _ _ _ _ eval batch.balance boundary batch.logged
    (batch.imported check prior)
  have cores : Exports.CoreRequestsLogged events (logOf p seen) := by
    intro d request
    obtain ⟨e, opening, _⟩ := preserve d request
    exact ⟨e.address, e.info, e.axiomSet, opening⟩
  exact preserve result (batch.export_request check good setup cores opened)

end VLean.K
