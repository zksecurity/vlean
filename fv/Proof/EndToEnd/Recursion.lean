import Proof.EndToEnd.Tree
import Proof.J0.Game
import Proof.J.Key
import Proof.L.Generated

/-! The three recursive keys and their common accumulator interface. -/

set_option autoImplicit false
namespace VLean.EndToEnd
open J0.Encoding (logOf unpack unpackRoots)

def recursiveKeys (kernel : Swirl.OracleCircuit) : Circuits where
  kernel := kernel
  link := L.Generated.recursiveCircuit
  firstJoin := J0.Encoding.recursiveCircuit
  join := J.Generated.recursiveCircuit

def Public.joinSetup (pub : Public) : J0.Setup :=
  ⟨unpack pub.node, unpack pub.empty⟩

/-- An authenticated link exposes the kernel pin, the two roots and
no other public values. Its own cached commitment binds the kernel. -/
def LinkStatement (s : Setup) (out : Export) (r : J0.Roots) : Prop :=
  out.source = .checked .L ∧ out.cache = some (s.pin .K).cache ∧
  out.publicValues =
    [([0] ++ (s.pin .K).values ++ List.replicate 49 0).toArray, r.values.toArray] ++
    List.replicate 45 #[] ∧ r.Sized

/-- A single link and its extracted kernel child transport the invariant
from the old accumulator to the new one. -/
def LinksPreserve (kernel : Swirl.OracleCircuit) (pub : Public) (p : Equiv.Perm Block)
    (seen : Finset Block) (valid : J0.Digest → Prop) : Prop :=
  ∀ (t : Tree) (out : Export) (r : J0.Roots),
    TreeChecked p seen (recursiveKeys kernel) pub t out →
    LinkStatement pub.setup out r → J0.Holds (logOf p seen) valid r

/-- The native verifier authenticates the root profile and two root digests.
Each remaining AIR must export an empty public vector. -/
def JoinsPreserve (cs : Circuits) (pub : Public) (p : Equiv.Perm Block)
    (seen : Finset Block) (valid : J0.Digest → Prop) : Prop :=
  ∀ (t : Tree) (out : Export) (r : Roots) (profile : Array Swirl.F)
    (rest : List (Array Swirl.F)),
    TreeChecked p seen cs pub t out →
    out.publicValues = profile :: r.values :: rest →
    rootProfile pub.setup out profile = true → rest.all Array.isEmpty = true →
    J0.Holds (logOf p seen) valid (unpackRoots r)

end VLean.EndToEnd
