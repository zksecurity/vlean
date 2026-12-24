import Proof.L.Imports

set_option autoImplicit false
namespace VLean.L

/-- The production L slice authenticates the sole K child and preserves
accumulator validity using its two public batch digests. -/
theorem circuit_sound (s : Setup) (log : J0.Log) (p : Pins)
    (imports exports preHash : Vector Swirl.F 8) (out : J0.Roots)
    (heights : List (Option Nat)) (witness : List (Option Swirl.Trace))
    (stock : List Swirl.Event) (valid : J0.Digest → Prop)
    (setup : s.Logged log) (good : ¬ J0.Bad log)
    (sat : Accepted s log p imports exports preHash out heights witness stock)
    (child : preHash = p.kernelPre → KernelHolds log valid imports.toList exports.toList) :
    preHash = p.kernelPre ∧ J0.Holds log valid out := by
  obtain ⟨_, route⟩ := routing setup sat
  obtain ⟨auth, ends, anchor, image, graft, path, oldFold, newFold, kind, tree⟩ :=
    statement_links route sat.1 sat.2.1 setup
  obtain ⟨cores, importHash, opened⟩ := import_stream_sound route sat.1 sat.2.1 setup ends
  have exportImage : ExportImage log exports.toList image := by
    rcases tree with tree | ⟨n, sent⟩
    · exact tree
    · exact export_tree_sound route sat.1 setup (by simp) sent
  exact ⟨auth, link_holds good (child auth) importHash opened exportImage kind oldFold newFold⟩

#print axioms circuit_sound

end VLean.L
