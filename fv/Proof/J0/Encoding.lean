import Spec.EndToEnd
import Spec.J0.Boundary

set_option autoImplicit false
namespace VLean.J0.Encoding

private def base : Nat := 2013265921
private theorem base_gt_one : 1 < base := by decide

/-- Eight base-2013265921 digits, least significant first. -/
def unpack (d : EndToEnd.Digest) : Digest :=
  (Nat.digitsAppend base 8 d.val).attach.map fun x =>
    ⟨x.val, Nat.lt_of_mem_digitsAppend base_gt_one 8 x.val x.property⟩

@[simp] theorem unpack_length (d : EndToEnd.Digest) : (unpack d).length = 8 := by
  simpa only [unpack, List.length_map, List.length_attach] using
    (Nat.length_digitsAppend base_gt_one 8 d.isLt)

/-- Interpret the eight limbs as a little-endian base-2013265921 numeral. -/
def pack (d : Digest) (h : d.length = 8) : EndToEnd.Digest :=
  ⟨Nat.ofDigits base (d.map Fin.val), by
    have hb : ∀ x ∈ d.map Fin.val, x < base := by
      intro x hx
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
      exact y.isLt
    have := Nat.ofDigits_lt_base_pow_length base_gt_one hb
    simpa [EndToEnd.N, base, h] using this⟩

private theorem unpack_vals (d : EndToEnd.Digest) :
    (unpack d).map Fin.val = Nat.digitsAppend base 8 d.val := by
  simp [unpack, List.map_map]

@[simp] theorem pack_unpack (d : EndToEnd.Digest) : pack (unpack d) (unpack_length d) = d := by
  apply Fin.ext
  change Nat.ofDigits base ((unpack d).map Fin.val) = d.val
  rw [unpack_vals]
  exact (Nat.setInvOn_digitsAppend_ofDigits base_gt_one 8).2 d.isLt

@[simp] theorem unpack_pack (d : Digest) (h : d.length = 8) : unpack (pack d h) = d := by
  apply (List.map_inj_right Fin.val_injective).1
  rw [unpack_vals]
  change Nat.digitsAppend base 8 (Nat.ofDigits base (d.map Fin.val)) = d.map Fin.val
  apply (Nat.setInvOn_digitsAppend_ofDigits base_gt_one 8).1
  constructor
  · simpa using h
  · intro x hx
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
    exact y.isLt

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
