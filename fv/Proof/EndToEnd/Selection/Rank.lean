import Proof.EndToEnd.Selection
import Proof.K.AxiomSets.Prior
import Proof.K.AxiomSets.Source

/-! Build the retained declarations in order of their final ranks in the
current batch. Equal ranks need no order among themselves. The induction
hypothesis concerns earlier ranks only, even when the full history and the
retained history have different admission orders. -/
set_option autoImplicit false
namespace VLean.EndToEnd.Selection
open Swirl Core.Admission TermAdmission
open Core.Families (Context)
open K.History K.AxiomSets

variable {key : OracleCircuit} {params : Array F} {log : J0.Log} {ids : Assignment}
  {ds start kept more : List Declaration} {Δ Θ : Context} {b : Batch key params log}
  {n : Nat} {bound : List J0.Digest}

def Available (b : Batch key params log) (ids : Assignment) (bound : List J0.Digest)
    (Δ : Context) (n : Nat) : Prop :=
  ∀ i, Prior b ids n i → Within b ids bound i → HasType Δ i

theorem typed_extend (small : Admits kept Δ) (larger : Admits more Θ) (inc : List.IsSuffix kept more)
    {i : Nat} (typed : HasType Δ i) : HasType Θ i := by
  obtain ⟨name,mem⟩ := (typeInHistory small _).mp typed
  obtain ⟨d,h,c⟩ := List.mem_flatMap.mp mem
  exact (typeInHistory larger _).mpr ⟨name,List.mem_flatMap.mpr ⟨d,inc.subset h,c⟩⟩

theorem Available.extend (past : Available b ids bound Δ n) (small : Admits kept Δ)
    (larger : Admits more Θ) (inc : List.IsSuffix kept more) : Available b ids bound Θ n :=
  fun i prior within => typed_extend small larger inc (past i prior within)

def Due (b : Batch key params log) (ids : Assignment) (bound : List J0.Digest)
    (n : Nat) (id : F) : Prop :=
  Within b ids bound ((b.localReader ids).slot id) ∧
  ∃ (kind arity ty v hv ax last : F) (tail : List F), last.val = n ∧
    ((7, id :: kind :: arity :: ty :: v :: hv :: ax :: last :: tail), (1 : F)) ∈ b.events

def Step (b : Batch key params log) (ids : Assignment) (bound : List J0.Digest)
    (ds start : List Declaration) (n : Nat) : Prop :=
  ∀ {kept Δ}, List.IsSuffix start kept → Selection ds kept Δ → Available b ids bound Δ n →
    ∀ id, Due b ids bound n id →
      ∃ more Θ, List.IsSuffix kept more ∧ Selection ds more Θ ∧ HasType Θ ((b.localReader ids).slot id)

private theorem fill (step : Step b ids bound ds start n) (prior : List.IsSuffix start kept)
    (selected : Selection ds kept Δ)
    (past : Available b ids bound Δ n) (xs : List F) :
    ∃ more Θ, List.IsSuffix kept more ∧ Selection ds more Θ ∧
      ∀ id ∈ xs, Due b ids bound n id → HasType Θ ((b.localReader ids).slot id) := by
  induction xs with
  | nil => exact ⟨kept, Δ, List.suffix_refl _, selected, by simp⟩
  | cons id xs ih =>
    obtain ⟨mid,Ξ,inc,chosen,rest⟩ := ih
    by_cases active : Due b ids bound n id
    · obtain ⟨more,Θ,grows,next,typed⟩ :=
        step (prior.trans inc) chosen (past.extend selected.admitted chosen.admitted inc) id active
      refine ⟨more,Θ,inc.trans grows,next,?_⟩
      intro j mem demand
      rcases List.mem_cons.mp mem with rfl | tail
      · exact typed
      · exact typed_extend chosen.admitted next.admitted grows (rest j tail demand)
    · refine ⟨_,_,inc,chosen,?_⟩
      intro j mem demand
      rcases List.mem_cons.mp mem with rfl | tail
      · contradiction
      · exact rest j tail demand

theorem available (steps : ∀ k < n, Step b ids bound ds kept k) (selected : Selection ds kept Δ) :
    ∃ more Θ, List.IsSuffix kept more ∧ Selection ds more Θ ∧ Available b ids bound Θ n := by
  induction n with
  | zero =>
    refine ⟨_,_,List.suffix_refl _,selected,?_⟩
    rintro i ⟨_,_,_,_,_,_,_,_,_,_,_,lt⟩
    exact (Nat.not_lt_zero _ lt).elim
  | succ n ih =>
    obtain ⟨mid,Ξ,inc,chosen,past⟩ := ih fun k lt => steps k (Nat.lt_succ_of_lt lt)
    obtain ⟨more,Θ,grows,next,now⟩ := fill (steps n n.lt_succ_self) inc chosen past Finset.univ.toList
    refine ⟨more,Θ,inc.trans grows,next,?_⟩
    rintro _ ⟨i,k,u,t,v,hv,ax,last,tail,rfl,record,lt⟩ under
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with earlier|eq
    · exact past.extend chosen.admitted next.admitted grows _ ⟨_,_,_,_,_,_,_,_,_,rfl,record,earlier⟩ under
    · exact now i (by simp) ⟨under,_,_,_,_,_,_,_,_,eq,record⟩

theorem Available.all (past : Available b ids bound Δ (2 ^ 28))
    (layout : Layout key) {i : Nat} (under : Within b ids bound i) : HasType Δ i := by
  obtain ⟨id,_,_,⟨_,_,_,_,_,_,sent⟩,eq,below⟩ := under
  have rank := (K.Slot.owner_of_request b.evaluated layout.judgments.declarations.owner sent).rankBound
  apply past i ⟨_,_,_,_,_,_,_,_,_,eq,sent,rank⟩
  exact ⟨_,_,_,⟨_,_,_,_,_,_,sent⟩,eq,below⟩

end VLean.EndToEnd.Selection
