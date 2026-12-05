import Proof.Families.RecursiveTelescopeEquality
import Proof.Families.RecursiveBoundFrames
import Proof.Families.RecursiveFunctionAccess
import ConLeche.Model.Inductives.BlockCtors

set_option autoImplicit false
namespace VLean.Core.Families
open ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory
open ConLeche.SetTheory.Tower

variable {V : Type _} [ConLeche.SetTheory V]

theorem liftRelAgreesOff (nP k : Nat) (ps prior : List V) (relation : HoleRel V) :
    (liftRel nP k ps prior relation).AgreesOff (fun q => nP ≤ q ∧ q < nP+k) := by
  rintro _ _ ⟨hs,hs',_,rfl,rfl⟩ q outside
  unfold blockFrame
  split
  · rfl
  · split
    · exact False.elim (outside ⟨by omega,by assumption⟩)
    · rfl

theorem liftRelSymm (nP k : Nat) (ps prior : List V) (relation : HoleRel V)
    (symmetric : ∀ hs hs', relation hs hs' → relation hs' hs) :
    (liftRel nP k ps prior relation).Symm := by
  rintro _ _ ⟨hs,hs',related,rfl,rfl⟩
  exact ⟨hs',hs,symmetric hs hs' related,rfl,rfl⟩

theorem underTeleFSymm (Dom : Nat → (Nat → V) → V) (base : Nat) :
    ∀ l count (R : FrameRel V), R.Symm → (underTeleF Dom base l count R).Symm := by
  intro l count
  induction count generalizing l with
  | zero => exact fun _ h => h
  | succ count ih => exact fun R h => ih (l+1) _ (h.underBoth _ _)

theorem underTeleFPtFree (Dom : Nat → (Nat → V) → V) (base : Nat) (Q : Nat → Nat → Prop)
    (levels : ∀ q arity, Q q arity → q < base) :
    ∀ l count (R : FrameRel V), PtFreeOnF Q R → PtFreeOnF Q (underTeleF Dom base l count R) := by
  intro l count
  induction count generalizing l with
  | zero => exact fun _ h => h
  | succ count ih =>
    intro R free
    apply ih (l+1) _
    exact free.underBoth (fun q arity h => by have := levels q arity h; omega) _

theorem underTeleFAgreesOff (Dom : Nat → (Nat → V) → V) (base : Nat)
    (holes : Nat → Prop) : ∀ l count (R : FrameRel V), R.AgreesOff holes →
      (underTeleF Dom base l count R).AgreesOff holes := by
  intro l count
  induction count generalizing l with
  | zero => exact fun _ h => h
  | succ count ih => exact fun R h => ih (l+1) _ (h.underBoth _ _)

theorem recursiveUnderAgreesOff (base : Nat) (domains : List ((Nat → V) → V))
    (R : FrameRel V) (holes : Nat → Prop) (agree : R.AgreesOff holes) :
    (recursiveUnder base domains R).AgreesOff holes := by
  induction domains generalizing R base with
  | nil => exact agree
  | cons D domains ih => exact ih _ _ (agree.underBoth _ _)

/-- Separation is stronger than the constancy needed for a pair of
candidate frames, which share every non-hole field value. -/
theorem recursiveBoundConstant {nP k l : Nat} {ordinary : Nat → Bool}
    {R : FrameRel V} {reading : (Nat → V) → V}
    (invariant : InvOnF (RecursiveBoundLevels nP k ordinary l) reading)
    (agree : R.AgreesOff (fun q => nP ≤ q ∧ q < nP+k)) : ConstOnF R reading := by
  intro σ τ relation
  exact invariant σ τ (fun q allowed => agree σ τ relation q allowed.1)

/-- Assemble the constructor telescope from the independently checked
accessibility and smallness of each reached field. -/
theorem teleAccFOfFields (w : Nat) (bound : Nat → (Nat → V) → V) (Q : Nat → Nat → Prop)
    (Dom : Nat → (Nat → V) → V) (base : Nat) :
    ∀ count level (R : FrameRel V),
      (∀ i, i < count →
        AccOnF w Q (underTeleF Dom base level i R) (bound (level+i)) (Dom (level+i)) ∧
        SizeOnF w (underTeleF Dom base level i R) (bound (level+i)) ∧
        ∀ σ τ, underTeleF Dom base level i R σ τ → SmallAt w (Dom (level+i) σ)) →
      TeleAccF w bound Q Dom base level count R := by
  intro count
  induction count with
  | zero => exact fun _ _ _ => trivial
  | succ count ih =>
    intro level R fields
    obtain ⟨access,size,small⟩ := fields 0 (Nat.zero_lt_succ _)
    refine ⟨by simpa only [Nat.add_zero,underTeleF] using access,
      by simpa only [Nat.add_zero,underTeleF] using size,
      by simpa only [Nat.add_zero,underTeleF] using small,?_⟩
    apply ih (level+1) (R.underBoth (base+level) (Dom level))
    intro i hi
    simpa [underTeleF,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
      using fields (i+1) (by omega)

/-- Domain membership at each preceding position is exactly what is
needed to fit that prefix of a flat telescope. -/
theorem prefixFitsOfDomains (Dom : Nat → List V → List V → V) (hs : List V) :
    ∀ values level count prior, values.length ≤ count →
      (∀ i, i < values.length → values.getD i empty ∈ˢ Dom (level+i) (prior ++ values.take i) hs) →
      TelePrefixFits (teleOfDom Dom hs level count prior) values := by
  intro values
  induction values with
  | nil =>
    intro level count prior length members
    cases count <;> trivial
  | cons x values ih =>
    intro level count prior length members
    cases count with
    | zero => simp at length
    | succ count =>
      refine ⟨?_,ih (level+1) count (prior ++ [x]) (by simp at length; omega) ?_⟩
      · simpa using members 0 (by simp)
      · intro i bound
        simpa [List.take_succ_cons,List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
          using members (i+1) (by simp; omega)

/-- Every field frame used by accessibility is the frame of a sized
candidate and a fitting prefix. No arbitrary-frame reduction is used
when this frame is subsequently read by the typing proof. -/
theorem underTeleFCandidatePrefix (D : LfpDatum V) (φ : ConLeche.Name → Nat) (ps : List V)
    (Dom : Nat → (Nat → V) → V) (count position : Nat) (bound : position ≤ count)
    (σ τ : Nat → V)
    (relation : underTeleF Dom (D.nP+D.k) 0 position
      (liftRel D.nP D.k ps [] (D.accRel φ ps)) σ τ) :
    ∃ X prior, InTupleSpace (D.w φ) D.N (D.idx φ ps) X ∧ prior.length = position ∧
      σ = blockFrame D.nP D.k ps (D.holes φ ps X) prior ∧
      TelePrefixFits (teleOfDom (fun i pre hs => Dom i (blockFrame D.nP D.k ps hs pre))
        (D.holes φ ps X) 0 count []) prior := by
  obtain ⟨ρ,ρ',prior,⟨hs,hs',⟨X,Y,sized,_,rfl,rfl⟩,rfl,_⟩,length,rfl,members⟩ :=
    underTeleF_left Dom (D.nP+D.k) position 0 _ σ τ relation
  have frame (values : List V) :
      ConLeche.Model.Rules.setFList (blockFrame D.nP D.k ps (D.holes φ ps X) [])
        (D.nP+D.k+0) values = blockFrame D.nP D.k ps (D.holes φ ps X) values := by
    simpa using setFList_blockFrame D.nP D.k ps (D.holes φ ps X) values []
  refine ⟨X,prior,sized,length,frame prior,?_⟩
  apply prefixFitsOfDomains
  · omega
  · intro i before
    have member := members i (by omega)
    rw [frame] at member
    simpa using member

end VLean.Core.Families
