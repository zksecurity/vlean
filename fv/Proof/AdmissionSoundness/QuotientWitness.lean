import Proof.AdmissionSoundness.QuotientPackage
import Spec.AdmissionExamples.Inputs

set_option autoImplicit false
namespace VLean.AdmissionSoundness.QuotientPackage.Example
open VLean.AdmissionRules VLean.AdmissionRules.Examples VLean.CoreSoundness
open ConLeche.Model

def slotId : Part → Cell | .former => 1 | .ctor => 2 | .lift => 3 | .ind => 4
def part (i : Nat) : Part := if i = 1 then .former else if i = 2 then .ctor else if i = 3 then .lift else .ind
def names : Names where
  constant i := if i = 0 then ConLeche.eqName else (pin (part i)).name
  levelParam := .num .anonymous

-- The expression constructors in crates/vlean-hash/src/quotient.rs, with the
-- authenticated Eq, Quot and Quot.mk addresses represented by slots 0, 1, 2.
private def b := Expr.bvar
private def app := Expr.app
private def pi := Expr.pi
private def su := Expr.sort (.param 0)
private def sv := Expr.sort (.param 1)
private def prop := Expr.sort .zero
private def relation := pi (b 0) (pi (b 1) prop)
private def bind (body : Expr) := pi su (pi relation body)
private def q (α r : Nat) := app (app (.const 1 [.param 0]) (b α)) (b r)
private def respects := pi (b 3) (pi (b 4) (pi (app (app (b 4) (b 1)) (b 0))
  (app (app (app (.const 0 [.param 1]) (b 4)) (app (b 3) (b 2))) (app (b 3) (b 1)))))
def rustTemplate : Part → Expr
  | .former => bind su
  | .ctor => bind (pi (b 1) (q 2 1))
  | .lift => bind (pi sv (pi (pi (b 2) (b 1)) (pi respects (pi (q 4 3) (b 3)))))
  | .ind => bind (pi (pi (q 1 0) prop)
      (pi (pi (b 2) (app (b 1) (app (app (app (.const 2 [.param 0]) (b 3)) (b 2)) (b 0))))
        (pi (q 3 2) (app (b 2) (b 0)))))

theorem templateAgrees (k : Part) :
    term (declarationNames names (pin k).toConstantVal.levelParams) id (rustTemplate k) =
      (pin k).toConstantVal.type := by cases k <;> rfl

-- For these closed examples only, compute the type of each template before the
-- declaration is inserted. Each result is a sort in the member's own formals.
private def earlier (k : Part) : ConLeche.Env :=
  let E := eqEnv₃ ConLeche.Env.empty
  match k with
  | .former => E
  | .ctor => E.consC (pin .former)
  | .lift => (E.consC (pin .former)).consC (pin .ctor)
  | .ind => ((E.consC (pin .former)).consC (pin .ctor)).consC (pin .lift)

private def checkedSort (k : Part) : Level :=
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

private def checked (k : Part) : Prop :=
  ConLeche.inferTypeCore .verified false (earlier k) 0 (pin k).toConstantVal.type =
    .ok (term (declarationNames names (pin k).toConstantVal.levelParams) id (.sort (checkedSort k)))

section
open ConLeche
attribute [local cbv_opaque] mkFEnv
attribute [local cbv_eval] mkFEnv_find? mkFEnv_findTable? mkFEnv_env push_mkFEnv
attribute [local cbv_eval] whnfCore_unfold whnf_unfold inferTypeCore_unfold inferTypeIO_unfold isDefEqCore_unfold
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem typeChecked (k : Part) : checked k := by cases k <;> cbv
end

-- Digests from vlean_hash::quotient::package() and vlean_hash::axiom_set(&[]).
private def empty : Digest := #v[0x6323bf4a, 0x295d2cfb, 0x72846af8, 0x4b60b9c0,
      0x7489ad09, 0x342b7f46, 0x591b1d6b, 0x4dda70c5]
private def eqAddress : Digest := #v[0x1fce7e6a, 0x003340a7, 0x377895d4, 0x1d8aef50,
      0x456b219b, 0x7235ee92, 0x08db2519, 0x42584c2e]
private def eqType : Digest := #v[0x4012c7c3, 0x62792783, 0x293dc25a, 0x46abb067,
      0x4f0b2da9, 0x3fde6d75, 0x01aadca5, 0x05dc053f]
private def memberName : Part → Digest
  | .former => #v[0x6285dcd6, 0x164bba31, 0x41056fce, 0x623d848c,
      0x20adc492, 0x4b1a762f, 0x6a59cbaa, 0x62469b5c]
  | .ctor => #v[0x0750dbfc, 0x15d70724, 0x6d3b48d5, 0x0a46bd67,
      0x4a3940c7, 0x27e23c09, 0x0fe482e3, 0x61d1eef3]
  | .lift => #v[0x01355f0d, 0x440b9abc, 0x14411652, 0x1ae15dce,
      0x188b5df7, 0x6d497c84, 0x2f226713, 0x28019fbc]
  | .ind => #v[0x46237df9, 0x52b283f9, 0x4e1d1928, 0x6af245b9,
      0x5a55ea9b, 0x4050f6f3, 0x274da2fb, 0x615bb9d7]
private def memberAddress : Part → Digest
  | .former => #v[0x03622d01, 0x51113bbf, 0x3758a692, 0x0c5f9530,
      0x754ef98c, 0x7384ee41, 0x714a8cf5, 0x4b22aca8]
  | .ctor => #v[0x3f5a07b9, 0x632e09d5, 0x5ff56ac7, 0x431eb793,
      0x52cc4cff, 0x0554e551, 0x216164a1, 0x1e6deb89]
  | .lift => #v[0x756fdd83, 0x3267567b, 0x6a6f3ef4, 0x043dfbf5,
      0x0e19c261, 0x22a84114, 0x37955bd0, 0x0ba36d5f]
  | .ind => #v[0x27f293e5, 0x1f8b01d3, 0x60547bce, 0x120922da,
      0x37c9962d, 0x54677adc, 0x5fa5dfcf, 0x5031fc29]
private def memberCore : Part → Digest
  | .former => #v[0x6edf7cec, 0x4ad8950e, 0x391b5593, 0x630b881b,
      0x68e32852, 0x32eaaa02, 0x558b88dc, 0x0cafd74f]
  | .ctor => #v[0x0bcda480, 0x6be49506, 0x5a20d7e2, 0x0073b577,
      0x38843241, 0x67aae7a5, 0x6aa6a890, 0x40a6a117]
  | .lift => #v[0x66159c2c, 0x1b2dd596, 0x087afa28, 0x775d7c0f,
      0x25bb9df3, 0x51e81f16, 0x054974e8, 0x2746e4c5]
  | .ind => #v[0x3d2c02ea, 0x0473ce86, 0x259f793a, 0x06197b18,
      0x22319581, 0x58670404, 0x217453a9, 0x370a1e10]

private def eqSlot : SlotRow := ⟨4,1,0,0,0,0,1,label 0,eqAddress⟩
private def memberSlot (k : Part) : SlotRow :=
  ⟨kind k,if k = .lift then 2 else 1,slotId k,0,0,0,2 * slotId k + 1,memberName k,memberAddress k⟩

private def store : Store := { exampleStore with
  slot := fun i => if i = 0 then eqSlot else memberSlot (part i.val)
  term := fun i => if i = 0 then pi su (pi (b 0) (pi (b 1) prop))
    else if i.val ≤ 4 then rustTemplate (part i.val) else .sort (checkedSort (part (i.val - 4)))
  stored := fun t i => match t with | .expr => i.val ≤ 8 | .slot => i.val ≤ 4 | .axiomSet => i = 0 | _ => False
  axiomSet := fun _ => ⟨0,0,empty⟩
  emptyAxioms := empty
  eqAddress := eqAddress
  eqType := eqType
  quot0Address := memberAddress .former, quot1Address := memberAddress .ctor
  quot2Address := memberAddress .lift, quot3Address := memberAddress .ind
  quot0Name := memberName .former, quot1Name := memberName .ctor
  quot2Name := memberName .lift, quot3Name := memberName .ind
  quot0Type := rustType .former, quot1Type := rustType .ctor
  quot2Type := rustType .lift, quot3Type := rustType .ind
  quot0Core := memberCore .former, quot1Core := memberCore .ctor
  quot2Core := memberCore .lift, quot3Core := memberCore .ind }

-- Only the observations on these admission rows are exposed. These inputs are
-- a witness for the row installer. The point-batch core bridge is separate.
private def available : Fact → Prop
  | .admissionSpan a b r q => a = 0 ∧ b = 0 ∧ r = q ∧ r ∈ [3,5,7,9]
  | .address i h => i.val ≤ 4 ∧ h = (store.slot i).address
  | .exprHash i h => i.val ≤ 4 ∧ h = (if i = 0 then eqType else rustType (part i.val))
  | .constType i u t r => i.val ≤ 4 ∧ u = (store.slot i).u ∧ t = i ∧ r = (store.slot i).rank
  | .check e t r => 0 < e.val ∧ e.val ≤ 4 ∧ t = e + 4 ∧ r = (store.slot e).rank - 1
  | _ => False

private def inputs : Inputs store where
  available := available
  check e t := ∃ k, e = rustTemplate k ∧ t = .sort (checkedSort k) ∧ checked k
  infer _ _ := False
  red _ _ := False
  defEq _ _ _ := False

private theorem checkRead (k : Part) :
    inputs.read (.check (memberSlot k).ty (slotId k + 4) ((memberSlot k).rank - 1)) := by
  constructor
  · cases k <;> exact ⟨by decide,by decide,rfl,rfl⟩
  · refine ⟨k,?_,?_,typeChecked k⟩ <;> cases k <;> rfl

private theorem storedSlots (i : Cell) (bound : i.val ≤ 4) : store.allStored .slot [i,0] := by
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl
  · exact bound
  · exact Nat.zero_le _

private theorem storedExpr (i : Cell) (bound : i.val ≤ 8) : store.allStored .expr [i] := by
  rintro x h
  exact (List.mem_singleton.mp h) ▸ bound

private theorem rows (k : Part) : Admission store inputs (publication store (slotId k) (memberCore k)) := by
  cases k <;> first
    | apply Admission.adm_quot_type 1 0 5 3 1 2
    | apply Admission.adm_quot_mk 2 0 6 5 1 4
    | apply Admission.adm_quot_lift 3 0 7 7 1 6
    | apply Admission.adm_quot_ind 4 0 8 9 1 8
  all_goals first
    | rfl
    | exact checkRead .former | exact checkRead .ctor | exact checkRead .lift | exact checkRead .ind
    | exact storedSlots _ (by decide) | exact storedExpr _ (by decide)
    | solve | change _ ≤ (8 : Nat); decide
    | solve | change _ = (0 : Cell); rfl
    | solve | unfold Lt28 Ranged; decide
    | solve | unfold Ranged; decide
    | solve | constructor <;> first | trivial | decide | exact ⟨by decide,rfl⟩
    | solve | constructor <;> first | trivial | exact ⟨by decide,rfl,rfl,rfl⟩
    | solve | constructor <;> first | trivial | exact ⟨rfl,rfl,rfl,by decide⟩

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

private def eachResolves (E : ConLeche.Env) : List Part → Prop
  | [] => True
  | k :: ks => (decoded store names (slotId k) k).constsResolve E ∧ eachResolves (E.consC (pin k)) ks

private theorem resolvesBefore (E : ConLeche.Env) (pre : List Part) (k : Part) (post : List Part)
    (all : eachResolves E (pre ++ k :: post)) :
    (decoded store names (slotId k) k).constsResolve (prefixEnv E pre) := by
  induction pre generalizing E with
  | nil => exact all.1
  | cons a xs ih => exact ih (E.consC (pin a)) all.2

theorem rankedExample (V : Type _) [ConLeche.SetTheory V] :
    ∃ (s : Store) (j : Inputs s) (slot : Part → Cell) (names : Names) (base : ConLeche.Env),
      Nonempty (EnvModel V base) ∧ base.find? ConLeche.eqName = some ConLeche.eqI ∧
        RankedPackage s j slot names base [.former,.ctor,.lift,.ind] := by
  let base := eqEnv₃ ConLeche.Env.empty
  obtain ⟨m,_,_,found⟩ := installEqPins (EnvModel.empty (V := V)) (by intros; rfl)
  have heq := found ConLeche.eqI (by simp)
  refine ⟨store,inputs,slotId,names,base,⟨m⟩,heq,?_⟩
  constructor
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
  case typePins => intro k; cases k <;> rfl
  case binds => intro k _ _; cases k <;> rfl
  case eqPrefix =>
    intro e q kind _ _ _
    by_cases zero : e = 0
    · subst e; exact ⟨rfl,congrArg Option.isSome heq⟩
    · change (ite (e = 0) eqSlot (memberSlot (part e.val))).kind = 4 at kind
      rw [ite_eq_right zero] at kind
      cases h : part e.val <;> rw [h] at kind <;> exact (of_decide_eq_false rfl kind).elim
  case mkProvider =>
    intro mk q kind a typed
    have small : mk.val ≤ 4 := a.1
    have ids : mk = 0 ∨ mk = 1 ∨ mk = 2 ∨ mk = 3 ∨ mk = 4 := by
      simp only [Fin.ext_iff]; change mk.val = 0 ∨ mk.val = 1 ∨ mk.val = 2 ∨ mk.val = 3 ∨ mk.val = 4
      omega
    rcases ids with rfl | rfl | rfl | rfl | rfl <;>
      first | exact ⟨rfl,typed.2.2.2⟩ | exact (of_decide_eq_false rfl kind).elim
  case resolves =>
    intro pre k post layout
    apply resolvesBefore
    rw [← layout]
    exact ⟨rfl,rfl,rfl,rfl,trivial⟩

end VLean.AdmissionSoundness.QuotientPackage.Example
