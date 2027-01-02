import Proof.J0.AddressHeader
import Proof.EndToEnd.Readback.Permissions.Names.Schedule
import Proof.EndToEnd.Readback.Recursors.Link
import Proof.K.Family.Parent

/-! The inductive families behind the fixed permissions. In the actual
schedule, the former, its constructor and its recursor open to one bound
root, whose structure declares a single former. -/
set_option autoImplicit false
namespace VLean.EndToEnd.Permissions
open Swirl Encoder
open J0.Encoding (unpack)
open ConLeche (Name)
open Recursors (AtRole Width Link)
open private permissionProgram from Proof.EndToEnd.Encoder.Permissions
open private resolves from Proof.EndToEnd.Readback.Levels

/-- The schedule entries of a permission, in execution order. -/
def steps (p : Permission) : List Preimage :=
  (((permissionProgram p).run {}).map fun r => r.2.reversed.reverse).getD []

/-- The families encoded for each permission, with their constructors. -/
def families : List (Permission × Name × Name) := [
  (.propext, ConLeche.eqName, ConLeche.eqReflName),
  (.propext, ConLeche.iffName, ConLeche.iffIntroName),
  (.choice, ConLeche.nonemptyName, ConLeche.nonemptyIntroName),
  (.quotSound, ConLeche.eqName, ConLeche.eqReflName)]

/-- The three addresses open to one bound root at member zero and, for the
constructor, ordinal zero. The block at this root has one former. -/
def Family (log : J0.Log) (type ctor recursor : J0.Digest) : Prop :=
  ∃ bound, AtRole log bound type 0 0 ∧ AtRole log bound ctor 1 0 ∧
    AtRole log bound recursor 2 0 ∧ Width log bound 1

variable {log : J0.Log} {p : Permission} {d : Digest} {ds : Array Digest}
  {a b r : J0.Digest} {t c : Name}

theorem Run.step (run : Run log p d ds) {i : Nat} {e : Preimage}
    (hit : (steps p)[i]? = some e) : EntryLogged log ds i e := by
  obtain ⟨_, s, _, built, _, _, entries, _⟩ := run
  rw [steps, built] at hit
  exact entries i e hit

private def refs (xs : List Payload) : Option (List Ref) :=
  xs.mapM fun | .ref i => some i | .immediate _ => none

private theorem refs_eq {xs : List Payload} {is : List Ref} (eq : refs xs = some is) :
    xs = is.map Payload.ref := by
  induction xs generalizing is with
  | nil => cases Option.some.inj eq; rfl
  | cons x xs ih =>
    rw [refs, List.mapM_cons] at eq
    obtain ⟨i, one, rest⟩ := Option.bind_eq_some_iff.mp eq
    obtain ⟨js, more, last⟩ := Option.bind_eq_some_iff.mp rest
    cases Option.some.inj last
    cases x with
    | immediate => cases one
    | ref j => cases Option.some.inj one; rw [List.map_cons, ← ih more]

/-- The entry at a position has this header and these references. -/
private def rowOk (p : Permission) (i : Nat) (h : J0.Digest) (is : List Ref) : Bool :=
  ((steps p)[i]?).any fun e => decide (unpack e.header = h) && decide (refs e.payload = some is)

private theorem Run.row (run : Run log p d ds) {i : Nat} {h : J0.Digest} {is : List Ref}
    (ok : rowOk p i h is = true) :
    J0.Absorb log J0.zero (h :: is.map (digestAt ds)) (digestAt ds i) := by
  obtain ⟨e, hit, ok⟩ := Option.any_eq_true _ _ |>.mp ok
  obtain ⟨head, tail⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨_, _, payload, output, opened⟩ := run.step hit
  rw [refs_eq (of_decide_eq_true tail)] at payload
  rw [resolves payload, of_decide_eq_true head] at opened
  simpa only [digestAt, output, Option.getD_some] using opened

/-- Positions of the former, constructor, recursor, bound root, structure
root, interface root and the single specification of a family. -/
private def familyOk (p : Permission) (t c : Name) (u np : F) (x y z b s i m : Nat) : Bool :=
  decide (((table p).lookup t).map (·.digest) = some x) &&
  decide (((table p).lookup c).map (·.digest) = some y) &&
  decide (((table p).lookup (t.str "rec")).map (·.digest) = some z) &&
  rowOk p x address![54, 0, 0, 0] [b] && rowOk p y address![54, 1, 0, 0] [b] &&
  rowOk p z address![54, 2, 0, 0] [b] && rowOk p b [58, 0, 0, 0, 0, 0, 0, 0] [s, i] &&
  rowOk p s [52, u, np, 1, 0, 0, 0, 0] [m]

private theorem eq_ok : familyOk .propext ConLeche.eqName ConLeche.eqReflName 1 2
    155 156 157 154 29 153 28 = true := by decide +kernel
private theorem iff_ok : familyOk .propext ConLeche.iffName ConLeche.iffIntroName 0 2
    338 339 340 337 192 336 191 = true := by decide +kernel
private theorem nonempty_ok : familyOk .choice ConLeche.nonemptyName ConLeche.nonemptyIntroName 1 1
    119 120 121 118 21 117 20 = true := by decide +kernel
private theorem sound_ok : familyOk .quotSound ConLeche.eqName ConLeche.eqReflName 1 2
    155 156 157 154 29 153 28 = true := by decide +kernel

private theorem lookup_at {n : Name} {i : Nat}
    (found : ((table p).lookup n).map (·.digest) = some i) (run : Run log p d ds) :
    Dependency log p n (digestAt ds i) := by
  obtain ⟨x, hit, rfl⟩ := Option.map_eq_some_iff.mp found
  exact ⟨d, ds, x, run, hit, rfl⟩

private theorem family_at {u np : F} {x y z b s i m : Nat}
    (ok : familyOk p t c u np x y z b s i m = true) (run : Run log p d ds) :
    ∃ type ctor recursor, Dependency log p t type ∧ Dependency log p c ctor ∧
      Dependency log p (t.str "rec") recursor ∧ Family log type ctor recursor := by
  simp only [familyOk, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨ht, hc⟩, hr⟩, type⟩, ctor⟩, recursor⟩, root⟩, shape⟩ := ok
  exact ⟨_, _, _, lookup_at ht run, lookup_at hc run, lookup_at hr run, digestAt ds b,
    run.row type, run.row ctor, run.row recursor,
    _, _, _, _, _, run.row root, run.row shape⟩

/-- Every opened permission has all of its families in the log, at the
addresses assigned by its schedule. -/
theorem family_of_opening (opened : PermissionOpening log p d) (mem : (p, t, c) ∈ families) :
    ∃ type ctor recursor, Dependency log p t type ∧ Dependency log p c ctor ∧
      Dependency log p (t.str "rec") recursor ∧ Family log type ctor recursor := by
  obtain ⟨ds, run⟩ := opening_iff.mp opened
  simp only [families, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at mem
  rcases mem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact family_at eq_ok run
  · exact family_at iff_ok run
  · exact family_at nonempty_ok run
  · exact family_at sound_ok run

theorem Dependency.opening {n : Name} (dep : Dependency log p n a) :
    ∃ d, PermissionOpening log p d := by
  obtain ⟨d, ds, _, run, _⟩ := dep
  exact ⟨d, opening_iff.mpr ⟨ds, run⟩⟩

/-- Any former and constructor addresses scheduled for one family are a
pair under one bound root, even when they come from separate openings. -/
theorem Dependency.paired (functional : J0.Functional log) (mem : (p, t, c) ∈ families)
    (type : Dependency log p t a) (ctor : Dependency log p c b) :
    ∃ recursor, Dependency log p (t.str "rec") recursor ∧ Family log a b recursor := by
  obtain ⟨_, opened⟩ := type.opening
  obtain ⟨_, _, r, ht, hc, hr, family⟩ := family_of_opening opened mem
  rw [type.unique functional ht, ctor.unique functional hc]
  exact ⟨r, hr, family⟩

/-- The bound root is determined by the former. -/
theorem Family.under {bound : J0.Digest} {i : F} (good : ¬J0.Bad log)
    (family : Family log a b r) (former : AtRole log bound a 0 i) :
    i = 0 ∧ AtRole log bound b 1 0 ∧ AtRole log bound r 2 0 ∧ Width log bound 1 := by
  obtain ⟨_, type, ctor, recursor, width⟩ := family
  obtain ⟨_, rfl, rfl⟩ := former.unique good type
  exact ⟨rfl, ctor, recursor, width⟩

/-- The former and constructor openings under one root. -/
theorem Family.pair (family : Family log a b r) : ∃ bound,
    J0.Absorb log J0.zero [address![54, 0, 0, 0], bound] a ∧
    J0.Absorb log J0.zero [address![54, 1, 0, 0], bound] b := by
  obtain ⟨bound, type, ctor, _⟩ := family
  exact ⟨bound, type, ctor⟩

/-- The constructor is the first one of its former in the shared pairing. -/
theorem Family.pairAt (family : Family log a b r) : K.Family.Parent.PairAt log a b 0 := by
  obtain ⟨bound, type, ctor, _⟩ := family
  exact ⟨0, bound, type, ctor⟩

/-- The scheduled recursor takes its name from the former. -/
theorem Family.link (family : Family log a b r) : Link log a r 0 := by
  obtain ⟨bound, type, _, recursor, width⟩ := family
  exact ⟨bound, 1, 0, 0, width, .inl ⟨by decide, rfl, rfl⟩, type, recursor⟩

theorem Family.plain (good : ¬J0.Bad log) (family : Family log a b r) :
    ((K.Expressions.blocks log a).headD []).take 6 = address![54, 0] ∧
    ((K.Expressions.blocks log b).headD []).take 6 = address![54, 1] := by
  obtain ⟨_, type, ctor, _⟩ := family
  rw [K.Expressions.blocks_of_absorb good type, K.Expressions.blocks_of_absorb good ctor]
  exact ⟨rfl, rfl⟩

end VLean.EndToEnd.Permissions
