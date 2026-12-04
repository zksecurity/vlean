import Proof.AdmissionSoundness.QuotientSyntax
import ConLeche.Model.BasisEq
import ConLeche.Verify.CheckerF

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
namespace VLean.AdmissionSoundness.QuotientPackage.Example
open VLean.AdmissionRules VLean.AdmissionRules.Examples VLean.CoreSoundness
open ConLeche.Model

def slotId : Part → Cell | .former => 1 | .ctor => 2 | .lift => 3 | .ind => 4
def part (i : Nat) : Part := if i = 1 then .former else if i = 2 then .ctor else if i = 3 then .lift else .ind
def names : Names where
  constant i := if i = 0 then ConLeche.eqName else (pin (part i)).name
  levelParam := .num .anonymous

abbrev rustTemplate := QuotientPackage.template 0 1 2

theorem templateAgrees (k : Part) :
    term (declarationNames names (pin k).toConstantVal.levelParams) id (rustTemplate k) =
      (pin k).toConstantVal.type := by cases k <;> rfl

-- For these closed examples only, compute the type of each template before the
-- declaration is inserted. Each result is a sort in the member's own formals.
def earlier (k : Part) : ConLeche.Env :=
  let E := eqEnv₃ ConLeche.Env.empty
  match k with
  | .former => E
  | .ctor => E.consC (pin .former)
  | .lift => (E.consC (pin .former)).consC (pin .ctor)
  | .ind => ((E.consC (pin .former)).consC (pin .ctor)).consC (pin .lift)

def checkedSort (k : Part) : Level :=
  let u := Level.param 0
  let v := Level.param 1
  let rel := Level.imax u (.imax u (.succ .zero))
  let body := match k with
    | .former => .succ u
    | .ctor => .imax u u
    | .lift => .imax (.succ v) (.imax (.imax u v)
        (.imax (.imax u (.imax u (.imax .zero .zero))) (.imax u v)))
    | .ind => .imax (.imax u (.succ .zero)) (.imax (.imax u .zero) (.imax u .zero))
  .imax (.succ u) (.imax rel body)

def checked (k : Part) : Prop :=
  ConLeche.inferTypeCore .verified false (earlier k) 0 (pin k).toConstantVal.type =
    .ok (term (declarationNames names (pin k).toConstantVal.levelParams) id (.sort (checkedSort k)))

section
open ConLeche
attribute [local cbv_opaque] mkFEnv
attribute [local cbv_eval] mkFEnv_find? mkFEnv_findTable? mkFEnv_env push_mkFEnv
attribute [local cbv_eval] whnfCore_unfold whnf_unfold inferTypeCore_unfold inferTypeIO_unfold isDefEqCore_unfold
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem typeChecked (k : Part) : checked k := by cases k <;> cbv
end

def eqSlot : SlotRow := ⟨.member eqBlock (some eqInterfaces) .former 0 0 .anonymous 0,typeId 0,0,0,0,1⟩
def memberSlot (k : Part) : SlotRow := ⟨.quotient k,typeId (slotId k),0,0,0,2 * slotId k + 1⟩

def store : Store := { exampleStore with
  slot := fun i => if i = 0 then eqSlot else memberSlot (part i.val)
  term := termAt
  expr := exprRow
  level := levelRow
  decodeLevel := fun i => levels.getD i.val .zero
  universes := universes
  levelArray := levelArrayRow
  stored := stored
  earlierInner := fun a b => ∃ i e, stored .expr i ∧ stored .expr e ∧ termAt i = a ∧ termAt e = b ∧ Lt28 i e
  axiomSet := fun _ => ⟨0,0,[]⟩ }

-- Only the observations on these admission rows are exposed. These inputs are
-- a witness for the row installer. The point-batch core bridge is separate.
def available : Fact → Prop
  | .admissionSpan a b r q => a = 0 ∧ b = 0 ∧ r = q ∧ r ∈ [3,5,7,9]
  | .address i h => i.val ≤ 4 ∧ h = (store.slot i).address
  | .constType i u t r => i.val ≤ 4 ∧ u = (store.slot i).u ∧ t = (store.slot i).ty ∧ r = (store.slot i).rank
  | .check e t r => 0 < (e - typeBase).val ∧ (e - typeBase).val ≤ 4 ∧ t = e + 4 ∧ r = (store.slot (e - typeBase)).rank - 1
  | .exprPrivate id p => stored .expr id ∧ p = (if store.privateTerm (termAt id) then 1 else 0)
  | .slotPrivate id p => stored .slot id ∧ p = (if store.privateSlot id then 1 else 0)
  | .batchMode m => m = 0
  | .admitted id rank => stored .slot id ∧ (store.slot id).rank = rank
  | .axiomUnion o a b c => o = 0 ∧ a = 0 ∧ b = 0 ∧ c = 0
  | _ => False

def inputs : Inputs store where
  available := available
  check e t := ∃ k, e = rustTemplate k ∧ t = templateType k ∧ checked k
  infer _ _ := False
  red _ _ := False
  defEq _ _ _ := False

theorem checkRead (k : Part) :
    inputs.read (.check (memberSlot k).ty (resultId (slotId k)) ((memberSlot k).rank - 1)) := by
  constructor
  · cases k <;> exact ⟨by decide,by decide,rfl,rfl⟩
  · refine ⟨k,?_,?_,typeChecked k⟩ <;> cases k <;> rfl

theorem storedSlots (i : Cell) (bound : i.val ≤ 4) : store.allStored .slot [i,0] := by
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl
  · exact bound
  · exact Nat.zero_le _

theorem storedExpr (i : Cell) (bound : i.val < 60) : store.allStored .expr [i] := by
  rintro x h
  exact (List.mem_singleton.mp h) ▸ bound

theorem rows (k : Part) : Admission store inputs (publication store (slotId k) (memberCore k)) := by
  have equalityAddress : inputs.read (.address 0 eqAddress) :=
    ⟨⟨Nat.zero_le _,rfl⟩,Nat.zero_le _,rfl⟩
  cases k <;> first
    | apply Admission.adm_quot_type 1 0 (resultId 1) 3 1 2
    | apply Admission.adm_quot_mk 2 0 (resultId 2) 5 1 4
    | apply Admission.adm_quot_lift 3 0 (resultId 3) 7 1 6
    | apply Admission.adm_quot_ind 4 0 (resultId 4) 9 1 8
  all_goals first
    | exact equalityAddress
    | rfl
    | exact checkRead .former | exact checkRead .ctor | exact checkRead .lift | exact checkRead .ind
    | exact storedSlots _ (by decide) | exact storedExpr _ (by decide)
    | solve | change _ < (60 : Nat); decide
    | solve | change _ = (0 : Cell); rfl
    | solve | unfold Lt28 Ranged; decide
    | solve | unfold Ranged; decide
    | solve | constructor <;> first | trivial | decide | exact ⟨by decide,rfl⟩
    | solve | constructor <;> first | trivial | exact ⟨by decide,rfl,rfl,rfl⟩
    | solve | constructor <;> first | trivial | exact ⟨rfl,rfl,rfl,by decide⟩

end VLean.AdmissionSoundness.QuotientPackage.Example
