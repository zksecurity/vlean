import Proof.EndToEnd.KernelChild
import Proof.EndToEnd.Setup
import Proof.EndToEnd.Joins
import Proof.EndToEnd.Verification
import Proof.L.Execution

/-! Composition from authenticated K batches to the adaptive soundness bound. -/

set_option autoImplicit false
namespace VLean.EndToEnd
open J0.Encoding (logOf unpack)
universe u

theorem Prepared.linkSetup {setup : KernelSetup} {pub : Public} {p : Equiv.Perm Block}
    {seen : Finset Block} (h : Prepared setup pub p seen) :
    ∃ s : L.Setup, s.Sized ∧ s.Logged (logOf p seen) ∧ pub.setup.params .L = s.params := by
  obtain ⟨core, leaf, node, empty, eq, logged⟩ := h.link
  refine ⟨⟨pub.joinSetup, unpack core, unpack leaf, unpack node, unpack empty⟩,
    ?_, ⟨h.headers, logged⟩, ?_⟩
  · simp [L.Setup.Sized, J0.Setup.Sized, Public.joinSetup]
  · simp [L.Setup.params, Public.joinSetup, unpack, eq]
    rfl

/-- Every checked kernel witness with the claimed batch digests transports
the invariant from its imported cores to all its exported cores. -/
def BatchesPreserve (kernel : Swirl.OracleCircuit) (params : Array Swirl.F)
    (p : Equiv.Perm Block) (seen : Finset Block) (valid : J0.Digest → Prop) : Prop :=
  ∀ (w : Witness) (imports exports : Digest),
    w.requests = [] → RowsChecked p seen kernel params w [] →
    w.publicValues = kernelPVs imports exports →
    L.KernelHolds (logOf p seen) valid (unpack imports) (unpack exports)

theorem linksPreserve_of_batchesPreserve {key : Swirl.OracleCircuit} {setup : KernelSetup}
    {pub : Public} {p : Equiv.Perm Block} {seen : Finset Block} {valid : J0.Digest → Prop}
    (shape : key.circuit.shapes = K.Generated.shapes) (prepared : Prepared setup pub p seen)
    (good : ¬J0.Bad (logOf p seen))
    (kernel : BatchesPreserve key (pub.setup.params .K) p seen valid) :
    LinksPreserve key pub p seen valid := by
  intro t out r checked statement
  obtain ⟨w, child, x, imports, exports, _, wpv, frame, tree, compat, wired⟩ :=
    link_of_checked shape checked statement
  obtain ⟨s, size, logged, params⟩ := prepared.linkSetup
  let pins : L.Pins := ⟨(pub.setup.pin .K).cache, (pub.setup.pin .K).preHash⟩
  have values : w.publicValues = L.publicValues pins r := by
    simpa [L.publicValues, L.Pins.profile, pins, Pin.values, List.append_assoc]
      using wpv.trans statement.2.2.1
  have cache : x.cache = none := by
    obtain ⟨groups, events, _⟩ := wired.rows
    cases hc : x.cache with
    | none => rfl
    | some cache =>
      simp [List.zipIdx_cons, List.mapM_cons, Swirl.RecursiveCircuit.childEvents,
        Export.child, hc, L.Generated.recursiveCircuit] at events
  have port : x.child pub.setup =
      L.kernelChild 256 imports exports (x.source.preHash pub.setup) := by
    rw [Export.child, frame, cache]
    rfl
  rw [params, port] at wired
  refine (L.soundness_of_recursiveChecked p seen s pins 256 imports exports
    (x.source.preHash pub.setup) r w valid size statement.2.2.2 values logged good
    wired ?_).2
  intro auth
  obtain ⟨kw, _, rfl, req, rows⟩ := kernel_witness_of_authenticated tree compat auth
  exact kernel kw imports exports req rows frame

/-- Finite derivations of accumulator membership from K batches. Every
dependency must itself have been derived. In particular a self-referential
import cannot justify an export. -/
inductive Derived (key : Swirl.OracleCircuit) (params : Array Swirl.F) (p : Equiv.Perm Block)
    (seen : Finset Block) : J0.Digest → Prop where
  | batch {w : Witness} {imports exports : Digest} {cores : List J0.Digest} {core : J0.Digest}
      (req : w.requests = []) (rows : RowsChecked p seen key params w [])
      (pv : w.publicValues = kernelPVs imports exports)
      (fold : L.Imports (logOf p seen) cores (unpack imports))
      (prior : ∀ c ∈ cores, Derived key params p seen c)
      (opened : L.ExportUnder (logOf p seen) core (unpack exports)) :
      Derived key params p seen core

theorem derived_batches (key : Swirl.OracleCircuit) (params : Array Swirl.F)
    (p : Equiv.Perm Block) (seen : Finset Block) :
    BatchesPreserve key params p seen (Derived key params p seen) := by
  intro w imports exports req rows pv cores fold prior core opened
  exact .batch req rows pv fold prior opened

/-- The probability, recursive verification, native closure, and opening
arguments are independent of how the kernel establishes admission. -/
theorem soundness_of_kernel {sys : System} {key : Swirl.OracleCircuit} {setup : KernelSetup}
    (certificate : TermAdmission.StringCertificate.Accepted)
    (circuits : sys.circuits = recursiveKeys key) (init : sys.setup = recursiveSetup setup)
    (shape : key.circuit.shapes = K.Generated.shapes)
    (admission : ∀ (pub : Public) (p : Equiv.Perm Block) (seen : Finset Block),
      Prepared setup pub p seen → ¬J0.Bad (logOf p seen) →
      ∀ c core, EncodedCore sys p seen c core →
        Derived key (pub.setup.params .K) p seen core → AdmittedClaim c) :
    Soundness.{u} sys := by
  apply soundness_of_recursion certificate
  intro pub p initial seen h le _ good
  have prepared := prepared_of_mem_support init h le
  refine ⟨_, ?_, admission pub p seen prepared good⟩
  rw [circuits]
  exact joinsPreserve_of_linksPreserve prepared.firstJoin prepared.join prepared.distinct
    prepared.headers good
    (linksPreserve_of_batchesPreserve shape prepared good (derived_batches _ _ _ _))

end VLean.EndToEnd
