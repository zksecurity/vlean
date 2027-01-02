import Proof.EndToEnd.TargetFields
import Proof.K.LevelHash
import Spec.CoreSoundness.Translation

/-! Recover formal universe parameters from positions in the encoded
level schedule. Every step uses the final execution log. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Encoder
open J0.Encoding (unpack)
open private preimage limbs packed chunks from Proof.EndToEnd.Encoder.Term
open private build_bind_iff append_run preimage_run from Proof.EndToEnd.EncodingSchedule

/-- All entries built so far have been executed against the same final
digest array. Going backwards through a build removes a suffix. -/
structure Logged (log : J0.Log) (ds : Array Digest) (s : Schedule) : Prop where
  size : s.size = s.reversed.length
  entries : ∀ i step, s.reversed.reverse[i]? = some step → EntryLogged log ds i step

def digestAt (ds : Array Digest) (i : Ref) : J0.Digest := unpack (ds[i]?.getD zero)

variable {log : J0.Log} {ds : Array Digest} {s f : Schedule}

theorem Logged.pop {step : Preimage} (h : Logged log ds ⟨s.size + 1, step :: s.reversed⟩) :
    Logged log ds s ∧ EntryLogged log ds s.size step := by
  have size : s.size = s.reversed.length := Nat.succ.inj h.size
  constructor
  · refine ⟨size, fun i e hit => h.entries i e ?_⟩
    rw [List.reverse_cons, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hit).1]
    exact hit
  · apply h.entries
    rw [List.reverse_cons, List.getElem?_append_right (by simp [size]),
      List.length_reverse, ← size, Nat.sub_self]
    rfl

theorem Logged.emit {tag : Nat} {fields : List Nat} {payload : List Payload} {i : Ref}
    (built : (preimage tag fields payload >>= appendObject).run s = some (i, f))
    (h : Logged log ds f) :
    Logged log ds s ∧ EntryLogged log ds i ⟨limbs (tag :: fields), payload⟩ := by
  obtain ⟨step, mid, created, appended⟩ := build_bind_iff.mp built
  obtain ⟨rfl, rfl, _⟩ := preimage_run created
  rw [append_run] at appended
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj appended)
  exact Logged.pop h

private theorem resolves {refs : List Ref} {blocks : List Digest}
    (h : (refs.map Payload.ref).mapM (Payload.resolve ds) = some blocks) :
    blocks.map unpack = refs.map (digestAt ds) := by
  induction refs generalizing blocks with
  | nil => simp at h; simp [← h]
  | cons i refs ih =>
    rw [List.map_cons, List.mapM_cons] at h
    obtain ⟨d, first, rest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨bs, rest, eq⟩ := Option.bind_eq_some_iff.mp rest
    have e : d :: bs = blocks := Option.some.inj eq
    have at_i : ds[i]? = some d := first
    rw [← e, List.map_cons, ih rest, List.map_cons]
    simp [digestAt, at_i]

theorem Logged.object {tag : Nat} {fields refs : List Nat} {i : Ref}
    (built : (Encoder.object tag fields refs).run s = some (i, f))
    (h : Logged log ds f) :
    Logged log ds s ∧ J0.Absorb log J0.zero
      (unpack (limbs (tag :: fields)) :: refs.map (digestAt ds)) (digestAt ds i) := by
  obtain ⟨before, blocks, out, payload, output, hash⟩ :=
    Logged.emit (tag := tag) (fields := fields) (payload := refs.map .ref) built h
  refine ⟨before, ?_⟩
  rw [← resolves payload]
  simpa only [digestAt, output, Option.getD_some] using hash

theorem logged_hash {tag : Nat} {refs : List Nat} {i : Ref}
    (built : (object tag [] refs).run s = some (i, f))
    (h : Logged log ds f) :
    Logged log ds s ∧ J0.Hash log (Swirl.ofNat tag) (refs.map (digestAt ds)) (digestAt ds i) :=
  h.object built

open private arity_small fields_small from Proof.EndToEnd.TargetFields

theorem logged_scalar {tag n : Nat} {refs : List Nat} {i : Ref}
    (built : (object tag [n] refs).run s = some (i, f))
    (h : Logged log ds f) :
    Logged log ds s ∧ (Swirl.ofNat n).val = n ∧ J0.Absorb log J0.zero
      (K.LevelHash.scalarHeader (Swirl.ofNat tag) (Swirl.ofNat n) :: refs.map (digestAt ds))
      (digestAt ds i) := by
  obtain ⟨before, hash⟩ := h.object built
  have bound := arity_small built
  exact ⟨before, Nat.mod_eq_of_lt (by omega : n < 2013265921), hash⟩

/-- The address of a declaration with one small field. -/
theorem logged_address {tag n : Nat} {refs : List Nat} {i : Ref}
    (built : (object tag (addressFields ++ [n]) refs).run s = some (i, f))
    (h : Logged log ds f) :
    Logged log ds s ∧ (Swirl.ofNat n).val = n ∧ J0.Absorb log J0.zero
      (K.Point.addressHeader (Swirl.ofNat tag) (Swirl.ofNat n) :: refs.map (digestAt ds))
      (digestAt ds i) := by
  obtain ⟨before, hash⟩ := h.object built
  have bound : n < 2 ^ 30 := fields_small built (by simp)
  exact ⟨before, Nat.mod_eq_of_lt (by omega : n < 2013265921), hash⟩

theorem built_option {α : Type} {x : Option α} {out : α}
    (h : (liftOption x).run s = some (out, f)) : x = some out ∧ f = s := by
  cases x with
  | none => cases h
  | some a =>
    have e : (a, s) = (out, f) := Option.some.inj h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact ⟨rfl, rfl⟩

theorem built_require {b : Bool} {out : Unit}
    (h : (require b).run s = some (out, f)) : b = true ∧ f = s := by
  cases b with
  | false => cases h
  | true =>
    have e : ((), s) = (out, f) := Option.some.inj h
    exact ⟨rfl, (Prod.mk.inj e).2.symm⟩

open CoreSoundness
variable {params : List ConLeche.Name} {i : Ref}

theorem read_level (names : Names) (good : ¬J0.Bad log) {u : ConLeche.Level}
    (built : (levelHash params u).run s = some (i, f)) (h : Logged log ds f) :
    Logged log ds s ∧ ∃ v, K.LevelHash.Reads log (digestAt ds i) v ∧
      level (declarationNames names params) v = u := by
  induction u generalizing s i f with
  | zero =>
    rw [levelHash] at built
    obtain ⟨before, hash⟩ := logged_hash built h
    exact ⟨before, _, .zero good hash, rfl⟩
  | param n =>
    rw [levelHash] at built
    obtain ⟨index, _, lookup, obj⟩ := build_bind_iff.mp built
    obtain ⟨hit, rfl⟩ := built_option lookup
    obtain ⟨before, small, hash⟩ := logged_scalar obj h
    obtain ⟨lt, same, _⟩ := List.idxOf?_eq_some_iff.mp hit
    refine ⟨before, _, .param good hash, ?_⟩
    simp [level, declarationNames, small, lt, same]
  | succ u ih =>
    rw [levelHash] at built
    obtain ⟨a, _, child, obj⟩ := build_bind_iff.mp built
    obtain ⟨earlier, hash⟩ := logged_hash obj h
    obtain ⟨before, v, r, eq⟩ := ih child earlier
    exact ⟨before, _, .succ good hash r, by rw [level, eq]⟩
  | max u v left right | imax u v left right =>
    rw [levelHash] at built
    obtain ⟨a, _, first, rest⟩ := build_bind_iff.mp built
    obtain ⟨b, _, second, obj⟩ := build_bind_iff.mp rest
    obtain ⟨earlier, hash⟩ := logged_hash obj h
    obtain ⟨mid, y, ry, ey⟩ := right second earlier
    obtain ⟨before, x, rx, ex⟩ := left first mid
    first
    | exact ⟨before, _, .max good hash rx ry, by rw [level, ex, ey]⟩
    | exact ⟨before, _, .imax good hash rx ry, by rw [level, ex, ey]⟩

theorem read_levels_aux (names : Names) (good : ¬J0.Bad log) {us : List ConLeche.Level}
    {is : List Ref} (built : (us.mapM (levelHash params)).run s = some (is, f))
    (h : Logged log ds f) :
    Logged log ds s ∧
    ((is.map (digestAt ds)).map (K.LevelHash.readLevel log)).map
      (level (declarationNames names params)) = us := by
  induction us generalizing s is with
  | nil =>
    have same : (([] : List Ref), s) = (is, f) := Option.some.inj built
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact ⟨h, rfl⟩
  | cons u us ih =>
    rw [List.mapM_cons] at built
    obtain ⟨a, mid, child, rest⟩ := build_bind_iff.mp built
    obtain ⟨xs, last, tail, ret⟩ := build_bind_iff.mp rest
    have same : (a :: xs, last) = (is, f) := Option.some.inj ret
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    obtain ⟨earlier, eq⟩ := ih tail
    obtain ⟨before, v, r, val⟩ := read_level names good child earlier
    exact ⟨before, by rw [List.map_cons, List.map_cons, List.map_cons, r.eq, val, eq]⟩

theorem read_levels (names : Names) (good : ¬J0.Bad log) {us : List ConLeche.Level}
    (built : (levelList params us).run s = some (i, f)) (h : Logged log ds f) :
    Logged log ds s ∧ (K.LevelHash.readLevels log (digestAt ds i)).map
      (level (declarationNames names params)) = us := by
  obtain ⟨is, _, built, obj⟩ := build_bind_iff.mp built
  obtain ⟨earlier, _, hash⟩ := logged_scalar obj h
  obtain ⟨before, eq⟩ := read_levels_aux names good built earlier
  exact ⟨before, by rw [K.LevelHash.readLevels, K.Expressions.blocks_of_absorb good hash]; exact eq⟩

end VLean.EndToEnd.Encoder
