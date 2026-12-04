import Proof.AdmissionSoundness.ConversionValidity
import Proof.AdmissionSoundness.ConversionSets
import Proof.AdmissionSoundness.ConversionRows
import Proof.AdmissionSoundness.Local

set_option autoImplicit false
set_option maxRecDepth 8192
namespace VLean.AdmissionSoundness.Conversion
open VLean.AdmissionRules VLean.AdmissionRules.Examples
open ConLeche.SetTheory

variable (V : Type _) [ConLeche.SetTheory V]

noncomputable def valuation (addr : Value) (_ : List Nat) : V :=
  if addr = (slot 1).address then truthVal True else pt

private def tails : List Cell → List (Cell × List Cell)
  | [] => []
  | k :: ks => (k,ks) :: tails ks

private theorem atTail (pre : List Cell) (i : Cell) (ks : List Cell) : (i,ks) ∈ tails (pre ++ i :: ks) := by
  induction pre with
  | nil => exact List.mem_cons_self
  | cons _ _ ih => exact List.mem_cons_of_mem _ ih

private theorem axiomPrefixes {before prior : List Cell} {i : Cell}
    (parts : slots = before ++ i :: prior) (ax : (store.slot i).kind = 0) :
    (i = 1 ∧ prior = [0]) ∨ (i = 3 ∧ prior = [2,1,0]) := by
  have h := atTail before i prior
  rw [← parts] at h
  simp only [tails,slots,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with h|h|h|h|h|h <;> obtain ⟨rfl,rfl⟩ := h <;> first | contradiction | simp

private theorem propositionType {a : Value → List Nat → V} (m : ConLeche.Model.EnvModel V (target store [0]))
    (interp : Interprets V store [0] a m.M) (vals : List Nat) :
    ConLeche.Sem.eval m.M (ConLeche.Level.assign (formals store 1) vals) ConLeche.σ₀ ConLeche.ρ₀
      (template store 1 (store.slot 1).ty) = univ 0 := by
  have eq := interp 0 (by decide) [0]
  exact eq

theorem realizes : RealizesAxioms V store slots (valuation V) := by
  intro pre i prior parts ax m interp vals len
  rcases axiomPrefixes parts ax with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rw [propositionType V m interp]
    exact truthVal_mem_univ_all True 0
  · have alias := interp 2 (by decide) []
    change m.M (slotNames.constant 2) [] = m.M (slotNames.constant 1) [] at alias
    have prop := interp 1 (by decide) []
    change m.M (slotNames.constant 1) [] = truthVal True at prop
    have emptyVals : vals = [] := List.eq_nil_of_length_eq_zero len
    subst vals
    change Mem (pt : V) (m.M (slotNames.constant 2) [])
    rw [alias,prop]
    exact pt_mem_truthVal trivial

private theorem realizesSuffix {ks : List Cell} (suf : ∃ rest, slots = rest ++ ks)
    (root : Cell) : LocalRealizers V store ks root (valuation V) := by
  obtain ⟨rest,h⟩ := suf
  intro pre i prior parts ax _
  exact realizes V (rest ++ pre) i prior (by rw [h,parts,List.append_assoc]) ax

theorem everyRoot (root : Cell) (mem : root ∈ slots) :
    LocalRealizers V store (dependencySlice store slots root) root (valuation V) := by
  apply realizesSuffix V _ root
  rcases sliceCases mem with h|h|h <;> rw [h]
  · exact ⟨[],rfl⟩
  · exact ⟨[5,4,3],rfl⟩
  · exact ⟨[5,4,3,2,1],rfl⟩

private theorem aliasSlice : dependencySlice store slots 2 = [2,1,0] := by decide

-- P can be empty in the alias's model. Extending that same assignment to q
-- would require a member of the empty set.
theorem separate :
    LocalRealizers V store (dependencySlice store slots 2) 2 (fun _ _ => empty) ∧
    ¬RealizesAxioms V store slots (fun _ _ => empty) := by
  constructor
  · rw [aliasSlice]
    intro pre i prior parts ax _ m interp vals len
    have h := atTail pre i prior
    rw [← parts] at h
    simp only [tails,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
    rcases h with h|h|h <;> obtain ⟨rfl,rfl⟩ := h <;> try contradiction
    rw [propositionType V m interp]
    exact empty_mem_univ 0
  · intro real
    obtain ⟨m,interp⟩ := pointModel valid trace messages (prefixReferences valid trace messages) real
    have h := publishedMember m (i := 3) (by decide) [] rfl
    have alias := interp 2 (by decide) []
    change m.M (slotNames.constant 2) [] = m.M (slotNames.constant 1) [] at alias
    have prop := interp 1 (by decide) []
    change m.M (slotNames.constant 1) [] = empty at prop
    change Mem _ (m.M (slotNames.constant 2) []) at h
    rw [alias,prop] at h
    exact not_mem_empty _ h

theorem unpinned (i : Cell) (hi : i ∈ slots) : VLean.AdmissionSoundness.unpinned store i := by
  let stringName (n : ConLeche.Name) := match n with
    | .str .. => true | _ => false
  have reserved : Reserved.declarations.all (fun d => stringName d.name) = true := by cbv
  intro mem
  have h := List.all_eq_true.mp reserved _ mem
  simp only [slots,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> contradiction

theorem conversions : ConversionExample store inputs slots := by
  refine ⟨0,1,2,3,4,5,5,0,7,6,by decide,(by intro i hi; simpa [slots, or_assoc, or_left_comm, or_comm] using hi), rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_,?_,rfl,⟨3,?_⟩,⟨7,?_⟩,⟨8,rfl⟩⟩
  · intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl <;> refine ⟨rfl,rfl,?_⟩ <;> intro t r h <;>
      simp +decide [inputs,available,store,slot] at h <;> exact h.1
  · intro t r h
    simp +decide [inputs,available] at h
    exact h.1
  all_goals change (_,_,_) ∈ _; decide

end VLean.AdmissionSoundness.Conversion
