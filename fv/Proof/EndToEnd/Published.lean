import Proof.EndToEnd.Readback.History
import Proof.K.Point.History

/-! A theorem address already present in an admitted history. The opening
fixes the public statement, independently of which proof was admitted.
The admitted history supplies the closure of its type and the names of
all constants on which that type depends. -/

set_option autoImplicit false
namespace VLean.EndToEnd
open Swirl Core.Admission Core.Families TermAdmission
open K.Point (Binding Recorded)
open K.Judgment (references)
open J0.Encoding (logOf unpack)
open private preimages_eq from Proof.K.Point.Opening

variable {p : Equiv.Perm Block} {seen : Finset Block} {c : Claim} {e : K.Entry}
  {prior : List Declaration} {Γ : Context} {slot : J0.Digest → Nat}
  {name : Nat → ConLeche.Name} {names : ConLeche.Name → ConLeche.Name}

theorem StatementOpening.published_target (opening : StatementOpening p seen c e)
    (good : ¬J0.Bad (logOf p seen)) (distinct : Function.Injective slot)
    (recorded : Recorded (logOf p seen) (references (logOf p seen) slot) name prior)
    (history : Admits prior Γ) (used : ¬Fresh Γ (slot e.address))
    (label : names (name (slot e.address)) = c.target.name)
    (shared : SharedNames (logOf p seen) c slot prior names) :
    ∃ src ∈ ConLeche.constantsOf (translate prior),
      ConstantMatch names src (.thmInfo c.target) := by
  obtain ⟨_, _, _, _, _, _, _, _, run, addr, _, _⟩ := opening
  obtain ⟨_, _, _, _, _, t, _, _, _, _, _, _, _, _, addrOpened, infoOpened⟩ :=
    run.theorem_preimages
  rw [← addr] at addrOpened
  obtain ⟨_, nd, small⟩ := Encoder.claimProgram_target run.program
  have inHistory : ∃ n, (slot e.address, n) ∈ historyEntries prior := by
    apply (typeInHistory history _).mp
    by_contra absent
    exact used fun n ty rank h => absent ⟨n, ty, rank, h⟩
  obtain ⟨n, mem⟩ := inHistory
  obtain ⟨other, atSlot, evidence⟩ := recorded.origin mem
  have eq : e.address = other := distinct atSlot
  subst other
  rcases evidence with ⟨q, earlier, index, bq⟩ | package
  · have qMem : (q.index, q.name) ∈ historyEntries prior :=
      List.mem_flatMap.mpr ⟨.point q, earlier, List.mem_singleton_self _⟩
    have qName := recorded.named qMem
    rw [index] at qName
    rw [qName] at label
    obtain ⟨arity, _, ty, _, opened, u, type, _⟩ := bq.fields
    have same := preimages_eq good opened addrOpened
    have hdr : K.Point.addressHeader (K.Point.tag q.value) arity =
        K.Point.addressHeader 50 (ofNat c.target.levelParams.length) := (List.cons.inj same).1
    have tyEq : ty = unpack t := (List.cons.inj (List.cons.inj (List.cons.inj same).2).2).1
    rw [tyEq] at type
    have tag : K.Point.tag q.value = 50 := (List.cons.inj hdr).1
    have theoremCase : ∃ body, q.value = .theoremDecl body := by
      cases h : q.value <;> rw [h] at tag
      all_goals first | exact ⟨_, rfl⟩ | (simp only [K.Point.tag] at tag; exfalso; revert tag; decide)
    obtain ⟨body, kind⟩ := theoremCase
    have arityEq : q.universes = c.target.levelParams.length := by
      rw [u, (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj
        (List.cons.inj hdr).2).2).2).2).2).1]
      exact Nat.mod_eq_of_lt (by omega : c.target.levelParams.length < 2013265921)
    exact matchPublishedTheorem earlier kind label nd arityEq (pointSupported history earlier).1.1
      (shared.published_type run good distinct history earlier infoOpened type)
  · obtain ⟨h, _, tag, package⟩ := package
    have header : h = K.Point.addressHeader 50 (ofNat c.target.levelParams.length) :=
      (List.cons.inj (preimages_eq good package addrOpened)).1
    rw [header] at tag
    exact (by decide : some (50 : F) ∉ [some 54, some 56]) tag |>.elim

/-- If the recorded addresses also cover the consumer context, its model
is the same one as that of the previously admitted theorem. -/
theorem StatementOpening.matched_of_published (opening : StatementOpening p seen c e)
    (good : ¬J0.Bad (logOf p seen)) (distinct : Function.Injective slot)
    (recorded : Recorded (logOf p seen) (references (logOf p seen) slot) name prior)
    (history : Admits prior Γ) (standard : StandardAxiomsOnly prior)
    (used : ¬Fresh Γ (slot e.address))
    (label : names (name (slot e.address)) = c.target.name)
    (shared : SharedNames (logOf p seen) c slot prior names)
    (context : ∀ k ∈ ConLeche.constantsOf c.context,
      ∃ source ∈ ConLeche.constantsOf (translate prior), ConstantMatch names source k) :
    MatchedAdmittedClaim names c := by
  refine ⟨Γ, ⟨prior, history⟩, standard, ?_⟩
  intro k hk
  rcases List.mem_cons.mp hk with rfl | earlier
  · exact opening.published_target good distinct recorded history used label shared
  · exact context k earlier

end VLean.EndToEnd
