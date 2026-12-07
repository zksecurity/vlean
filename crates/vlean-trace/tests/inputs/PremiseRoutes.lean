import Init

-- The declared former ends in an alias, but the major's type is data.
-- Its proof field can be projected even without the syntactic former sort.
def ProofBoxSort := Type
structure ProofBox (p : Prop) : ProofBoxSort where
  proof : p

theorem certificateEta (p : Prop) (b : ProofBox p) :
    ProofBox.rec (motive := fun _ => Nat) (fun _ => 1) b = 1 :=
  Eq.refl 1
