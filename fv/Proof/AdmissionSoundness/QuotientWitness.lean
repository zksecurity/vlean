import Proof.AdmissionSoundness.QuotientAuthentication
import Proof.AdmissionSoundness.TemplateTyping
import Proof.AdmissionSoundness.QuotientValidity

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
namespace VLean.AdmissionSoundness.QuotientPackage.Example
open VLean.AdmissionRules VLean.AdmissionRules.Examples VLean.CoreSoundness
open ConLeche.Model

-- All four rows and the hash-to-template assumption hold together, over the
-- concrete three-declaration Eq prefix with its actual fixed-point model.
theorem packageExample (V : Type _) [ConLeche.SetTheory V] :
    ∃ m : EnvModel V (installed (eqEnv₃ ConLeche.Env.empty)),
      ∀ k, (installed (eqEnv₃ ConLeche.Env.empty)).find? (names.constant (slotId k).val) = some (pin k) ∧
        m.M (pin k).name = quotLeafK V (qkind k) := by
  obtain ⟨m,_,_,found⟩ := installEqPins (EnvModel.empty (V := V)) (by intros; rfl)
  have heq := found ConLeche.eqI (by simp)
  have hbind (k : Part) (i : Cell) (h : inputs.available (.exprHash (store.slot i).ty (rustType k)))
      (addr : (store.slot i).address = address store k) :
      term (declarationNames names (pin k).toConstantVal.levelParams) id (store.term (store.slot i).ty) =
        (pin k).toConstantVal.type := by
    by_cases zero : i = 0
    · subst i; cases k <;> exact (of_decide_eq_false rfl addr).elim
    · have hslot : store.slot i = memberSlot (part i.val) := ite_eq_right zero
      rw [hslot] at addr ⊢
      generalize part i.val = t at addr ⊢
      cases k <;> cases t <;> first | rfl | exact (of_decide_eq_false rfl addr).elim
  obtain ⟨m',_,_,pins⟩ := installQuotientPackage m slotId names (by intro k; cases k <;> rfl)
    (fun k => ⟨by cases k <;> rfl,_,rows k⟩) (by intro k; cases k <;> rfl) hbind
    (by intros; exact congrArg Option.isSome heq) (by intro k; cases k <;> rfl)
  exact ⟨m',fun k => ⟨(pins k).1,(pins k).2.2.2⟩⟩

private def openedTerm : Option Part → Expr
  | none => eqTypeAt (.param 0)
  | some k => QuotientPackage.template (addressNumber rustEqAddress)
      (addressNumber (rustAddress .former)) (addressNumber (rustAddress .ctor)) k

private def openedDigest : Option Part → Digest
  | none => eqType
  | some k => rustType k

private theorem termInj : Function.Injective openedTerm := by
  intro a b h
  cases a with
  | none => cases b with
            | none => rfl
            | some b => cases b <;> cases h
  | some a =>
    cases b with
    | none => cases a <;> cases h
    | some b => cases a <;> cases b <;> first | rfl | cases h

private theorem digestInj : Function.Injective openedDigest := by
  intro a b h
  cases a with
  | none => cases b with
            | none => rfl
            | some b => cases b <;> exact (of_decide_eq_false rfl h).elim
  | some a =>
    cases b with
    | none => cases a <;> exact (of_decide_eq_false rfl h).elim
    | some b => cases a <;> cases b <;> first | rfl | exact (of_decide_eq_false rfl h).elim

private noncomputable def testHash (x : Expr) : Digest :=
  open Classical in if h : ∃ k, openedTerm k = x then openedDigest h.choose else empty

private theorem keyHash (k : Option Part) : testHash (openedTerm k) = openedDigest k := by
  classical
  have ex : ∃ t, openedTerm t = openedTerm k := ⟨k,rfl⟩
  simp only [testHash,dif_pos ex]
  rw [termInj ex.choose_spec]

private theorem openRead (i : Cell) (d : Digest) (read : inputs.available (.exprHash i d)) :
    ∃ k, addressed store (store.term i) = openedTerm k ∧ d = openedDigest k := by
  change (_,_) ∈ _ at read
  simp only [List.map_cons,List.map_nil,List.singleton_append,List.mem_cons,List.not_mem_nil,or_false,
    Prod.mk.injEq] at read
  rcases read with h | h | h | h | h <;> obtain ⟨rfl,rfl⟩ := h
  · exact ⟨none,rfl,rfl⟩
  · exact ⟨some .former,rfl,rfl⟩
  · exact ⟨some .ctor,rfl,rfl⟩
  · exact ⟨some .lift,rfl,rfl⟩
  · exact ⟨some .ind,rfl,rfl⟩

private theorem hashInterpretation : ExprHashInterpretation store inputs fixtures testHash := by
  constructor
  · intro i d h
    obtain ⟨k,hk,rfl⟩ := openRead i d h
    rw [hk,keyHash]
  · intro t h
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp h
    exact keyHash (some k)
  · intro x y hx hy same
    have represent (z : Expr) (h : z ∈ fixtures.map Prod.fst ∨
        ∃ i d, inputs.available (.exprHash i d) ∧ z = addressed store (store.term i)) :
        ∃ k, z = openedTerm k := by
      rcases h with hf | ⟨i,d,read,rfl⟩
      · obtain ⟨_,hk,rfl⟩ := List.mem_map.mp hf
        obtain ⟨k,_,rfl⟩ := List.mem_map.mp hk
        exact ⟨some k,rfl⟩
      · obtain ⟨k,ht,_⟩ := openRead i d read
        exact ⟨k,ht⟩
    obtain ⟨kx,rfl⟩ := represent _ hx
    obtain ⟨ky,rfl⟩ := represent _ hy
    rw [keyHash,keyHash] at same
    exact congrArg openedTerm (digestInj same)

-- Only the five listed preimages are opened. Outside that finite set the
-- test hash can take any value; the challenge checks separation on the set.
private def addrPayload (i : Cell) : AddressPreimage :=
  if i = 0 then eqOpening else .quotient (partIndex (part i.val)) rustEqAddress

private def fixtureHash : AddressPreimage → Digest
  | .quotient k _ => rustAddress (part (k.val + 1))
  | _ => rustEqAddress

private theorem addressInterpretation :
    AddressHashInterpretation store addressFixtures addrPayload fixtureHash := by
  constructor
  · intro i hi
    rcases smallSlots hi with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨rfl,rfl,fun _ => ⟨rfl,rfl⟩⟩,rfl⟩
    all_goals exact ⟨rfl,rfl⟩
  · intro entry h
    change entry ∈ _ :: _ at h
    rcases List.mem_cons.mp h with rfl | later
    · rfl
    · obtain ⟨k,_,rfl⟩ := List.mem_map.mp later
      cases k <;> rfl
  · intro x y hx hy eq
    have mem (p : AddressPreimage) (h : p ∈ addressFixtures.map Prod.fst ∨
        ∃ i, store.stored .slot i ∧ p = addrPayload i) : p ∈ addressFixtures.map Prod.fst := by
      rcases h with m | ⟨i,hi,rfl⟩
      · exact m
      · rcases smallSlots hi with rfl | rfl | rfl | rfl | rfl <;> decide
    have a := mem x hx
    have b := mem y hy
    simp only [addressFixtures,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at a b
    rcases a with rfl | rfl | rfl | rfl | rfl <;> rcases b with rfl | rfl | rfl | rfl | rfl <;>
      first | rfl | exact (of_decide_eq_false rfl eq).elim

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
      (base : ConLeche.Env) (hash : Expr → Digest) (addrHash : AddressPreimage → Digest)
      (reserved : Digest → Option Digest) (buses : StoreBuses),
      Nonempty (EnvModel V base) ∧ base.find? ConLeche.eqName = some ConLeche.eqI ∧
        CheckedPackage s j eq slot names base [.former,.ctor,.lift,.ind] hash addrHash reserved buses := by
  let base := eqEnv₃ ConLeche.Env.empty
  obtain ⟨m,_,_,found⟩ := installEqPins (EnvModel.empty (V := V)) (by intros; rfl)
  have heq := found ConLeche.eqI (by simp)
  refine ⟨store,inputs,0,slotId,names,base,testHash,fixtureHash,storeReserved,storeBuses,⟨m⟩,heq,?_⟩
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
    refine ⟨2,5,by exact Nat.le_of_lt (by decide : 2 < 4),rfl,⟨⟨by decide,rfl⟩,trivial⟩,
      ⟨⟨by decide,rfl,rfl,rfl⟩,trivial⟩,?_⟩
    unfold Lt28 Ranged; decide
  case maps => intro k; cases k <;> rfl
  case fresh => intro k; cases k <;> rfl
  case pins => intro k; cases k <;> exact ⟨rfl,rfl⟩
  case eqPin => rfl
  case addresses => intro i d h; exact h
  case equality => exact ⟨Nat.zero_le _,rfl,rfl,congrArg Option.isSome heq⟩
  case hashes => exact hashInterpretation
  case addressHashes => exact ⟨addrPayload,addressInterpretation⟩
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
