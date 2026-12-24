import Spec.EndToEnd
import Proof.J0.Reference.Boundary

set_option autoImplicit false
namespace VLean.J0.Encoding

/-- The game uses exactly eight limbs. The local J0 relations use lists. -/
def unpack (d : EndToEnd.Digest) : Digest := d.toList

@[simp] theorem unpack_length (d : EndToEnd.Digest) : (unpack d).length = 8 := by
  simp [unpack]

def pack (d : Digest) (h : d.length = 8) : EndToEnd.Digest :=
  ⟨d.toArray, by simpa using h⟩

@[simp] theorem pack_unpack (d : EndToEnd.Digest) : pack (unpack d) (unpack_length d) = d := rfl

@[simp] theorem unpack_pack (d : Digest) (h : d.length = 8) : unpack (pack d h) = d := rfl

def unpackRoots (r : EndToEnd.Roots) : Roots := ⟨unpack r.before, unpack r.after⟩

theorem unpackRoots_sized (r : EndToEnd.Roots) : (unpackRoots r).Sized := by
  simp [unpackRoots, Roots.Sized]

def packRoots (r : Roots) (h : r.Sized) : EndToEnd.Roots :=
  ⟨pack r.before h.1, pack r.after h.2⟩

@[simp] theorem pack_unpackRoots (r : EndToEnd.Roots) :
    packRoots (unpackRoots r) (unpackRoots_sized r) = r := by
  cases r
  simp [packRoots, unpackRoots]

@[simp] theorem unpack_packRoots (r : Roots) (h : r.Sized) :
    unpackRoots (packRoots r h) = r := by
  cases r
  simp [packRoots, unpackRoots]

/-- The J0 exporter checks the register inventory, at most 1024 slots
and maximum log height 19 (crates/vlean-join/examples/export_j0_vk.rs). -/
def recursiveCircuit : Swirl.RecursiveCircuit where
  circuit := Generated.circuit
  compressBus := Generated.compressBus
  stockLimit := 1024 * 2^19
  pvBus := Generated.pvBus
  preHashBus := Generated.preHashBus
  cachePort := some ⟨Generated.cachedCommitBus, 3, 0, 0⟩
  lookupBuses := [Generated.rangeBus, Generated.powerBus]

/-- At each slot the generic wiring gives exactly the J0 link boundary
before authentication (47 AIRs, DESIGN §10.7). -/
theorem link_events (cache preHash : EndToEnd.Digest)
    (keys : List Swirl.F) (roots : J0.Roots) (slot : Nat) :
    recursiveCircuit.childEvents slot
      ⟨[keys.toArray, roots.values.toArray] ++ List.replicate 45 #[], some cache, preHash⟩ =
      some ((J0.Child.mk keys roots cache.toList preHash.toList).events (Swirl.ofNat slot)) := by
  simp [Swirl.RecursiveCircuit.childEvents, Swirl.RecursiveCircuit.pvEvents, recursiveCircuit,
    J0.Child.events, J0.pvEvents, List.zipIdx, Generated.pvBus, Generated.preHashBus,
    Generated.cachedCommitBus]
  rfl

/-- Log feed-forward compression with the raw first permutation output. -/
def call (p : Equiv.Perm EndToEnd.Block) (x : EndToEnd.Block) : Call :=
  ⟨unpack x.1, unpack x.2, List.zipWith (· + ·) (unpack (p x).1) (unpack x.1)⟩

theorem call_sizes (p : Equiv.Perm EndToEnd.Block) (x : EndToEnd.Block) :
    (call p x).left.length = 8 ∧ (call p x).right.length = 8 ∧
      (call p x).out.length = 8 := by
  simp [call, List.length_zipWith]

private theorem zip_add_sub (a b : Digest) (h : a.length = b.length) :
    List.zipWith (· - ·) (List.zipWith (· + ·) a b) b = a := by
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons x xs ih =>
    cases b with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp [ih ys h]

theorem call_raw (p : Equiv.Perm EndToEnd.Block) (x : EndToEnd.Block) :
    List.zipWith (· - ·) (call p x).out (call p x).left = unpack (p x).1 := by
  apply zip_add_sub
  simp

end VLean.J0.Encoding
