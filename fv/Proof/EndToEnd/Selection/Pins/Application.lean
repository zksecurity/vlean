import Proof.EndToEnd.Selection.Pins.Block
import Proof.EndToEnd.Selection.Pins.Point
import Proof.EndToEnd.Selection.Pins.Similar
import Proof.EndToEnd.Selection.Pins.Slice
import Proof.EndToEnd.Readback.Match.Scope.Address

/-! Relate the symbolic addresses to the actual execution of a submitted
claim. The interpretation of external names is the consumer's final table.
Every successful lookup in the table before a step is still there at the end. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Encoder.Pin
open ConLeche
open private matchesDeclaration encodeDeclaration resolveClaim declNames from Proof.EndToEnd.Encoder
open private BlockShape.members from Proof.EndToEnd.Encoder.Declaration
open private build_bind_iff from Proof.EndToEnd.EncodingSchedule

def values (ds : Array Digest) (all : Addresses) : Table :=
  fun n => ((all.lookup n).map fun a => digestAt ds a.digest).getD J0.zero

variable {log : J0.Log} {h : Hash} {ds : Array Digest} {all prior next : Addresses}
  {actual expected : Declaration} {s f : Schedule} {n : Name} {c : Code}

private theorem values_of_lookup {a : Address} (found : all.lookup n = some a) :
    values ds all n = digestAt ds a.digest := by rw [values, found]; rfl

private theorem names_at (at_ : EncodedAt log ds all actual prior next s f) :
    NamesAt h (values ds all) [] ds prior := by
  intro n a found
  exact (values_of_lookup (at_.prior_lookup found)).symm

private theorem pair_at {α β} {R : α → β → Prop} {xs : List α} {ys : List β}
    (pairs : List.Forall₂ R xs ys) {x : α} (mem : x ∈ xs) : ∃ y ∈ ys, R x y := by
  induction pairs with
  | nil => contradiction
  | cons here _ ih =>
    rcases List.mem_cons.mp mem with rfl | old
    · exact ⟨_, List.mem_cons_self, here⟩
    · obtain ⟨y,hy,r⟩ := ih old
      exact ⟨y,List.mem_cons_of_mem _ hy,r⟩

private theorem block_address {records pins : List ConstantInfo} {np : Nat}
    (faithful : Faithful log h) (at_ : EncodedAt log ds all (.indDecl records np) prior next s f)
    (matches_ : matchesFamily records pins = true)
    (code : (n,c) ∈ addresses (.indDecl pins np)) (good : c.good = true) :
    values ds all n = c.value h (values ds all) := by
  rw [addresses] at code
  split at code
  · next b want =>
    obtain ⟨m', mem, eq⟩ := List.mem_map.mp code
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    have run := at_.built
    rw [encodeDeclaration] at run
    obtain ⟨a, _, inspect, tail⟩ := build_bind_iff.mp run
    obtain ⟨got, rfl⟩ := built_option inspect
    obtain ⟨out, last, step, done⟩ := build_bind_iff.mp tail
    have finish : (out ++ prior, last) = (next, f) := Option.some.inj done
    obtain ⟨eq, rfl⟩ := Prod.mk.inj finish
    have sim := inspect_matched matches_ got want
    obtain ⟨m, inside, same⟩ := pair_at sim.members.flip mem
    obtain ⟨p, present, label, value⟩ := pair_at
      (block_value faithful (names_at at_) step at_.logged).2 inside
    have lookup : all.lookup p.1 = some p.2 :=
      at_.lookup (eq ▸ List.mem_append_left prior present)
    rw [← MemberMatch.name same, label, values_of_lookup lookup, value, sim.member_eq same good]
  · contradiction

private theorem nonblock {d : Declaration} (simple : ∀ cs np, d ≠ .indDecl cs np)
    (run : (encodeDeclaration prior d).run s = some (next, f)) :
    ∃ a i, (simpleHashes prior d).run s = some ((a,i), f) ∧
      ((Encoder.pointHeader d).name, (⟨a,(Encoder.pointHeader d).levelParams.length,none,none⟩ :
        Address)) ∈ next := by
  cases d with
  | indDecl => exact (simple _ _ rfl).elim
  | _ =>
    rw [encodeDeclaration] at run
    obtain ⟨⟨a,i⟩, last, step, done⟩ := build_bind_iff.mp run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj done)
    exact ⟨a,i,step,List.mem_cons_self⟩

theorem encoded_value (faithful : Faithful log h)
    (at_ : EncodedAt log ds all actual prior next s f)
    (matched : matchesDeclaration actual expected = true)
    (code : (n,c) ∈ addresses expected) (good : c.good = true) :
    values ds all n = c.value h (values ds all) := by
  by_cases block : ∃ cs np, actual = .indDecl cs np
  · obtain ⟨cs, np, rfl⟩ := block
    cases expected <;> try cases matched
    case indDecl pins pp =>
      rw [matchesDeclaration] at matched
      obtain ⟨eq, matches_⟩ := Bool.and_eq_true_iff.mp matched
      obtain rfl := beq_iff_eq.mp eq
      exact block_address faithful at_ matches_ code good
  push Not at block
  obtain ⟨a, i, run, stored⟩ := nonblock block at_.built
  have pair : (n,c) = ((Encoder.pointHeader actual).name, point expected) := by
    have eq : declNames actual = [(Encoder.pointHeader actual).name] := by
      cases actual <;> first | rfl | exact (block _ _ rfl).elim
    have notFamily : ∀ cs np, expected ≠ .indDecl cs np := by
      rintro cs np rfl
      cases actual <;> first | cases matched | exact (block _ _ rfl).elim
    have hit : (n,c) = ((Encoder.pointHeader expected).name, point expected) := by
      cases expected <;> first | exact List.mem_singleton.mp code | exact (notFamily _ _ rfl).elim
    have list : declNames expected = [(Encoder.pointHeader expected).name] := by
      cases expected <;> first | rfl | exact (notFamily _ _ rfl).elim
    have perm := matchesDeclaration_names (list ▸ by simp) matched
    rw [eq,list] at perm
    rw [hit, List.perm_singleton.mp perm |> List.singleton_inj.mp]
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj pair
  rw [values_of_lookup (at_.lookup stored), (point_value faithful (names_at at_) run at_.logged).2,
    point_matched matched good run]

theorem writes_of_run {claim : Claim} {a i : Ref} {address info : Digest}
    {order : List Declaration} {before : Schedule}
    (run : ClaimExecution log claim a i f ds address info) (good : ¬J0.Bad log)
    (faithful : Faithful log h) (resolved : resolveClaim claim = some order)
    (built : (order.foldlM encodeDeclaration []).run {} = some (all, before)) :
    Writes h (values ds all) claim.context := by
  intro actual mem expected matched n c code ok
  obtain ⟨_, _, _, _, at_⟩ := run.encoded_at good resolved built mem
  exact encoded_value faithful at_ matched code ok

end VLean.EndToEnd.Encoder.Pin
