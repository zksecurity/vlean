import Proof.EndToEnd.Readback.Literals
import Proof.K.Judgment.Batch

/-! Translate the term decoded at the consumer's type digest. Slots are
shared across batches, while each declaration has its own universe names.
Only the correspondence of declaration addresses with names is external. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Encoder
open CoreSoundness
open K.Expressions (Reads readDigest)
open K.Judgment (references)
open private build_bind_iff from Proof.EndToEnd.EncodingSchedule

def AddressNames (ds : Array Digest) (addresses : Addresses)
    (slot : J0.Digest → Nat) (names : Names) : Prop :=
  ∀ {n a}, addresses.lookup n = some a → names.constant (slot (digestAt ds a.digest)) = n

variable {log : J0.Log} {ds : Array Digest} {s f : Schedule}
    {addresses : Addresses} {slot : J0.Digest → Nat} {names : Names}
    {i : Ref} {params : List ConLeche.Name} {depth : Nat}

set_option maxHeartbeats 1500000 in
theorem read_expr {e : ConLeche.Expr}
    (good : ¬J0.Bad log) (named : AddressNames ds addresses slot names)
    (built : (exprHash ⟨addresses, []⟩ params depth e).run s = some (i, f))
    (h : Logged log ds f) :
    Logged log ds s ∧ ∃ x, Reads log (references log slot) (digestAt ds i) x ∧
      term (declarationNames names params) id x = e := by
  induction e generalizing s f i depth with
  | fvar => rw [exprHash] at built; cases built
  | bvar n =>
    rw [exprHash] at built
    obtain ⟨_, _, req, obj⟩ := build_bind_iff.mp built
    obtain ⟨_, rfl⟩ := built_require req
    obtain ⟨before, small, opened⟩ := logged_scalar obj h
    exact ⟨before, _, .bvar good opened, by rw [term, small]⟩
  | sort u =>
    rw [exprHash] at built
    obtain ⟨a, _, ub, obj⟩ := build_bind_iff.mp built
    obtain ⟨earlier, opened⟩ := logged_hash obj h
    obtain ⟨before, v, r, eq⟩ := read_level names good ub earlier
    refine ⟨before, _, .sort good opened, ?_⟩
    rw [term]
    change ConLeche.Expr.sort (level _ (K.LevelHash.readLevel log (digestAt ds a))) = _
    rw [r.eq, eq]
  | const n us =>
    rw [exprHash] at built
    obtain ⟨l, _, levels, rest⟩ := build_bind_iff.mp built
    simp only [List.lookup_nil] at rest
    obtain ⟨a, _, lookup, afterLookup⟩ := build_bind_iff.mp rest
    obtain ⟨hit, rfl⟩ := built_option lookup
    obtain ⟨_, _, req, obj⟩ := build_bind_iff.mp afterLookup
    obtain ⟨_, rfl⟩ := built_require req
    obtain ⟨earlier, opened⟩ := logged_hash obj h
    obtain ⟨before, eq⟩ := read_levels names good levels earlier
    refine ⟨before, _, .const good opened, ?_⟩
    rw [term]
    exact congrArg₂ ConLeche.Expr.const (named hit) eq
  | app _ _ left right | lam _ _ left right | forallE _ _ left right =>
    rw [exprHash] at built
    obtain ⟨_, _, first, rest⟩ := build_bind_iff.mp built
    obtain ⟨_, _, second, obj⟩ := build_bind_iff.mp rest
    obtain ⟨earlier, opened⟩ := logged_hash obj h
    obtain ⟨mid, y, ry, ey⟩ := right second earlier
    obtain ⟨before, x, rx, ex⟩ := left first mid
    first
    | exact ⟨before, _, .app good opened rx ry, by rw [term, ex, ey]⟩
    | exact ⟨before, _, .lam good opened rx ry, by rw [term, ex, ey]⟩
    | exact ⟨before, _, .pi good opened rx ry, by rw [term, ex, ey]⟩
  | letE _ _ _ ty val body =>
    rw [exprHash] at built
    obtain ⟨_, _, t, rest⟩ := build_bind_iff.mp built
    obtain ⟨_, _, v, rest⟩ := build_bind_iff.mp rest
    obtain ⟨_, _, b, obj⟩ := build_bind_iff.mp rest
    obtain ⟨earlier, opened⟩ := logged_hash obj h
    obtain ⟨mid, z, rz, ez⟩ := body b earlier
    obtain ⟨mid, y, ry, ey⟩ := val v mid
    obtain ⟨before, x, rx, ex⟩ := ty t mid
    exact ⟨before, _, .letE good opened rx ry rz, by rw [term, ex, ey, ez]⟩
  | proj n idx _ ih =>
    rw [exprHash] at built
    obtain ⟨_, _, req, rest⟩ := build_bind_iff.mp built
    obtain ⟨_, rfl⟩ := built_require req
    obtain ⟨a, _, lookup, afterLookup⟩ := build_bind_iff.mp rest
    obtain ⟨hit, rfl⟩ := built_option lookup
    obtain ⟨_, _, fields, afterFields⟩ := build_bind_iff.mp afterLookup
    obtain ⟨_, rfl⟩ := built_option fields
    obtain ⟨_, _, bound, afterBound⟩ := build_bind_iff.mp afterFields
    obtain ⟨_, rfl⟩ := built_require bound
    obtain ⟨_, _, child, obj⟩ := build_bind_iff.mp afterBound
    obtain ⟨earlier, small, opened⟩ := logged_scalar obj h
    obtain ⟨before, x, rx, ex⟩ := ih child earlier
    refine ⟨before, _, .proj good opened rx, ?_⟩
    rw [term, ex, small]
    exact congrArg (fun m => ConLeche.Expr.proj m idx _) (named hit)
  | lit literal =>
    cases literal with
    | natVal n =>
      rw [exprHash] at built
      obtain ⟨before, eq, tail, rest, opened⟩ := read_nat good built h
      refine ⟨before, _, .natLit good opened, ?_⟩
      rw [term]
      exact congrArg (fun m => ConLeche.Expr.lit (.natVal m)) eq
    | strVal str =>
      rw [exprHash] at built
      obtain ⟨before, eq, tail, rest, opened⟩ := read_string good built h
      refine ⟨before, _, .strLit good opened, ?_⟩
      rw [term]
      exact congrArg (fun m => ConLeche.Expr.lit (.strVal m)) eq

end VLean.EndToEnd.Encoder
