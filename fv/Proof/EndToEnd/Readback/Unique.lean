import Proof.EndToEnd.Readback.History

/-! The declaration table for a fixed claim is unambiguous. Its order is
fixed by the resolver, and the digest array is determined by the forward
calls in the log. This direction uses determinism of the oracle. -/

set_option autoImplicit false
namespace VLean.EndToEnd
open J0.Encoding (logOf mem_logOf unpack)
open private unpack_inj from Proof.J0.Game

variable {p : Equiv.Perm Block} {seen : Finset Block} {claim : Claim}

private theorem output_unique {l r x y : J0.Digest}
    (first : (⟨l,r,x⟩ : J0.Call) ∈ logOf p seen)
    (second : (⟨l,r,y⟩ : J0.Call) ∈ logOf p seen) : x = y := by
  obtain ⟨a, _, ca⟩ := (mem_logOf _ _ _).mp first
  obtain ⟨b, _, cb⟩ := (mem_logOf _ _ _).mp second
  have eq : a = b := Prod.ext
    ((unpack_inj _ _).mp ((congrArg J0.Call.left ca).trans (congrArg J0.Call.left cb).symm))
    ((unpack_inj _ _).mp ((congrArg J0.Call.right ca).trans (congrArg J0.Call.right cb).symm))
  subst b
  exact congrArg J0.Call.out (ca.symm.trans cb)

theorem absorb_deterministic {start x y : J0.Digest} {blocks : List J0.Digest}
    (first : J0.Absorb (logOf p seen) start blocks x)
    (second : J0.Absorb (logOf p seen) start blocks y) : x = y := by
  induction first with
  | done => cases second; rfl
  | step call _ ih =>
    cases second with
    | step other tail =>
      obtain rfl := output_unique call other
      exact ih tail

namespace Encoder
variable {a i : Ref} {s : Schedule} {xs ys : Array Digest} {u v u' v' : Digest}

private theorem payload_eq {parts : List Payload} {n : Nat}
    (earlier : ∀ j, Payload.ref j ∈ parts → j < n)
    (eq : ∀ j < n, xs[j]? = ys[j]?) :
    parts.mapM (Payload.resolve xs) = parts.mapM (Payload.resolve ys) := by
  induction parts with
  | nil => rfl
  | cons item rest ih =>
    have one : item.resolve xs = item.resolve ys := by
      cases item with
      | immediate => rfl
      | ref j => exact eq j (earlier _ List.mem_cons_self)
    rw [List.mapM_cons, List.mapM_cons, one, ih fun j h => earlier j (List.mem_cons_of_mem _ h)]

theorem ClaimExecution.digests_eq
    (first : ClaimExecution (logOf p seen) claim a i s xs u v)
    (second : ClaimExecution (logOf p seen) claim a i s ys u' v') : xs = ys := by
  have size := first.size.trans second.size.symm
  have same (j : Nat) (hj : j < xs.size) : xs[j]? = ys[j]? := by
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      have lt : j < s.reversed.reverse.length := by
        rwa [List.length_reverse, ← first.wellFormed.1, ← first.size]
      have hit := List.getElem?_eq_getElem lt
      obtain ⟨bs, x, left, one, hx⟩ := first.logged j _ hit
      obtain ⟨cs, y, right, two, hy⟩ := second.logged j _ hit
      have agree := payload_eq (xs := xs) (ys := ys) (first.wellFormed.2 j _ hit)
        (fun k h => ih k h (h.trans hj))
      obtain rfl := Option.some.inj (left.symm.trans (agree.trans right))
      rw [one, two, (unpack_inj _ _).mp (absorb_deterministic hx hy)]
  exact Array.ext size fun j hx hy => Option.some.inj
    ((Array.getElem?_eq_getElem hx).symm.trans ((same j hx).trans (Array.getElem?_eq_getElem hy)))

end Encoder

/-- Two declarations that the consumer looks up by the same spelling
have the same address, even when the execution witnesses differ. -/
theorem ContextAddress.unique {d e : J0.Digest}
    (left : ContextAddress (logOf p seen) claim d)
    (right : ContextAddress (logOf p seen) claim e) (good : ¬J0.Bad (logOf p seen))
    (eq : Encoder.addressName (logOf p seen) d = Encoder.addressName (logOf p seen) e) :
    d = e := by
  obtain ⟨a, i, s, xs, u, v, order, table, before, n, x, first, res, build, hx, rfl⟩ := left
  obtain ⟨a', i', s', ys, w, z, order', table', before', m, y, second, res', build', hy, rfl⟩ := right
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := Prod.mk.inj (Option.some.inj
    (first.program.symm.trans second.program)) |>.imp_left Prod.mk.inj
  obtain rfl := first.digests_eq second
  obtain rfl := Option.some.inj (res.symm.trans res')
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (build.symm.trans build'))
  have named := first.table_named good res build
  rw [named.lookup hx, named.lookup hy] at eq
  subst m
  rw [Option.some.inj (hx.symm.trans hy)]

end VLean.EndToEnd
