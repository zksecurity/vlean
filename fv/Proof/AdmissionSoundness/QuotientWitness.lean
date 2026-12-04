import Proof.AdmissionSoundness.QuotientAuthentication
import Proof.AdmissionSoundness.TemplateTyping
import Proof.AdmissionSoundness.QuotientValidity

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
namespace VLean.AdmissionSoundness.QuotientPackage.Example
open VLean.AdmissionRules VLean.AdmissionRules.Examples VLean.CoreSoundness
open ConLeche.Model

private def slots : List Cell := [0,1,2,3,4]

private theorem checks : PackageChecks store inputs slots slotId := by
  intro k t q read _
  obtain ⟨_,_,rfl,rfl⟩ := read
  refine ⟨by cases k <;> unfold Ranged <;> decide,?_⟩
  have matchTy : store.term (store.slot (slotId k)).ty = rustTemplate k := by cases k <;> rfl
  have matchSort : store.term ((store.slot (slotId k)).ty + 4) = templateType k := by cases k <;> rfl
  rw [matchTy,matchSort]
  apply templateCheckable
  · rintro rfl
    exact ⟨1,0,by decide,rfl,rfl,rfl,rfl⟩
  · cases k <;> intro h
    · exact (h rfl).elim
    all_goals exact ⟨3,1,by decide,rfl,rfl,rfl,rfl⟩
  · rintro rfl
    exact ⟨5,2,by decide,rfl,rfl,rfl,rfl⟩

theorem rankedExample (V : Type _) [ConLeche.SetTheory V] :
    ∃ (s : Store) (j : Inputs s) (eq : Cell) (slot : Part → Cell) (names : Names)
      (base : ConLeche.Env)
      (reserved : ConLeche.Name → Option Value) (buses : StoreBuses),
      Nonempty (EnvModel V base) ∧ base.find? ConLeche.eqName = some ConLeche.eqI ∧
        CheckedPackage s j eq slot names base [.former,.ctor,.lift,.ind] reserved buses := by
  let base := eqEnv₃ ConLeche.Env.empty
  obtain ⟨m,_,_,found⟩ := installEqPins (EnvModel.empty (V := V)) (by intros; rfl)
  have heq := found ConLeche.eqI (by simp)
  refine ⟨store,inputs,0,slotId,names,base,storeReserved,storeBuses,⟨m⟩,heq,?_⟩
  constructor
  case slots =>
    refine ⟨slots,?_,checks⟩
    intro i
    constructor
    · intro hi
      simp only [slots,List.mem_cons,List.not_mem_nil,or_false] at hi
      change i.val ≤ 4
      rcases hi with rfl | rfl | rfl | rfl | rfl <;> decide
    · intro hi
      rcases smallSlots hi with rfl | rfl | rfl | rfl | rfl <;> decide
  case complete => rfl
  case ranked => decide
  case kinds => intro k; cases k <;> rfl
  case rows =>
    intro k
    refine ⟨⟨_,rows k⟩,?_⟩
    rintro rfl
    refine ⟨2,5,by exact Nat.le_of_lt (by decide : 2 < 4),rfl,⟨⟨by decide,rfl⟩,by exact Nat.le_of_lt (by decide : 2 < 4),rfl⟩,
      ⟨⟨by decide,rfl,rfl,rfl⟩,trivial⟩,?_⟩
    unfold Lt28 Ranged; decide
  case maps => intro k; cases k <;> rfl
  case fresh => intro k; cases k <;> rfl
  case equality => exact ⟨Nat.zero_le _,rfl,rfl,congrArg Option.isSome heq⟩
  case admissions =>
    intro i hi k hk
    rcases smallSlots hi with rfl | rfl | rfl | rfl | rfl <;> cases k <;>
      first | exact ⟨_,rows .former⟩ | exact ⟨_,rows .ctor⟩ | exact ⟨_,rows .lift⟩ |
            exact ⟨_,rows .ind⟩ | exact (of_decide_eq_false rfl hk).elim
  case producers =>
    intro k i u t r hk ht
    obtain ⟨hi,rfl,rfl,rfl⟩ := ht
    rcases smallSlots hi with rfl | rfl | rfl | rfl | rfl <;> cases k <;>
      first | exact (of_decide_eq_false rfl hk).elim |
        exact ⟨_,rows .former,by simp [publication]⟩ |
        exact ⟨_,rows .ctor,by simp [publication]⟩ |
        exact ⟨_,rows .lift,by simp [publication]⟩ |
        exact ⟨_,rows .ind,by simp [publication]⟩
  case valid => exact storeValid

end VLean.AdmissionSoundness.QuotientPackage.Example
