import Proof.AdmissionSoundness.QuotientStore

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
namespace VLean.AdmissionSoundness.QuotientPackage.Example
open VLean.Core VLean.AdmissionRules


private instance decRanged (i : Cell) : Decidable (Ranged i) := inferInstanceAs (Decidable (_ < _))
private instance decLt (i j : Cell) : Decidable (Lt28 i j) := decRanged _
private instance decLe (i j : Cell) : Decidable (Le28 i j) := decRanged _
private instance decStored (t : Table) (i : Cell) : Decidable (store.stored t i) := by
  cases t <;> unfold store stored <;> infer_instance
private instance (t : Table) (i : Cell) : Decidable (stored t i) := decStored t i
private instance decChild (i j : Cell) : Decidable (store.child i j) := by
  unfold Store.child; infer_instance

private instance decView (i : Cell) : Decidable (store.exprView i) := by
  unfold Store.exprView
  cases h : nodes.getD i.val (.bound 0) <;> have hk := congrArg ExprRow.kind (show store.expr i = exprRow i from rfl) <;>
    simp only [exprRow,h] at hk <;> simp only [hk] <;> first
      | exact inferInstanceAs (Decidable ((_ : Expr) = _))
      | exact inferInstanceAs (Decidable (store.stored _ _ ∧ (_ : Expr) = _))
      | exact inferInstanceAs (Decidable (store.stored _ _ ∧ store.stored _ _ ∧ (_ : Expr) = _))
      | exact inferInstanceAs (Decidable (store.child _ _ ∧ store.child _ _ ∧ (_ : Expr) = _))

private theorem fromFinite {P : Cell → Prop} (n : Nat) (ok : ∀ k : Fin n, P (Fin.ofNat _ k.val))
    (i : Cell) (bound : i.val < n) : P i := by
  have eq : Fin.ofNat 2013265921 i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  exact eq ▸ ok ⟨i.val,bound⟩

private theorem views (i : Cell) (hi : store.stored .expr i) : store.exprView i :=
  fromFinite 60 (P := fun i => store.exprView i) (by decide) i hi

private theorem axZero (i : Cell) : (store.expr i).axioms = 0 := by
  change (exprRow i).axioms = 0
  unfold exprRow; split <;> rfl

private theorem slotAxZero (i : Cell) : (store.slot i).axioms = 0 := by
  change (if i = 0 then eqSlot else memberSlot (part i.val)).axioms = 0
  split <;> rfl

private theorem exprSets (i : Cell) : store.exprAxioms inputs i := by
  have emptySet : store.sameAxioms 0 0 := ⟨rfl,rfl,rfl⟩
  have union : inputs.read (.axiomUnion 0 0 0 0) := ⟨⟨rfl,rfl,rfl,rfl⟩,by intro x; simp [store,Inputs.meaning]⟩
  unfold Store.exprAxioms
  cases h : nodes.getD i.val (.bound 0) <;> have hk := congrArg ExprRow.kind (show store.expr i = exprRow i from rfl) <;>
    simp only [exprRow,h] at hk <;> simp only [hk,axZero,slotAxZero] <;> first | exact emptySet | exact union

private instance decLvlView (i : Cell) : Decidable (store.levelView i) := by
  unfold Store.levelView; dsimp only
  split <;> infer_instance

private instance decIsBit (i : Cell) : Decidable (IsBit i) := inferInstanceAs (Decidable (_ ∨ _))

def storeBuses : StoreBuses where
  imported _ := False
  exportOccurrence _ := False
  nameDepth _ := 1
  macroScoped _ := false
  namePrefix depth scopeBit name := depth = 1 ∧ scopeBit = 0 ∧ ∃ i, store.stored .slot i ∧ (store.slot i).name = name

def storeReserved (n : ConLeche.Name) : Option Value :=
  if n = QuotientPackage.eqName then some eqAddress else
    ([Part.former,.ctor,.lift,.ind].find? (fun k => memberName k == n)).map memberAddress

theorem smallSlots {i : Cell} (h : i.val ≤ 4) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
  simp only [Fin.ext_iff]
  change i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4
  omega

theorem storeValid : store.Valid inputs storeReserved storeBuses := by
  constructor
  case emptyAxiomSet => exact ⟨rfl,rfl⟩
  case canonicalAxiomOrder => exact ⟨[],List.nodup_nil,fun _ _ => List.Sublist.slnil⟩
  case axiomSets => intro i h; exact ⟨(by decide : Ranged 0),Or.inl rfl,fun _ => rfl,(fun h => nomatch h),List.nodup_nil⟩
  case expressionAxioms => exact fun i _ => exprSets i
  case ids =>
    intro t i h
    change stored t i at h
    unfold Ranged
    cases t <;> dsimp only [stored] at h <;> first | subst i; decide | omega
  case expressions =>
    intro i hi
    refine ⟨views i hi,?_⟩
    exact fromFinite 60 (P := fun i =>
      (store.expr i).lbr.val = (store.term i).lbr ∧ (store.expr i).fvb.val = (store.term i).fvb ∧
      (store.expr i).lpb.val = exprLpb (store.term i) ∧ Ranged (store.expr i).lbr ∧
      Ranged (store.expr i).fvb ∧ Ranged (store.expr i).lpb) (by decide) i hi
  case expressionPrivacy => intros; rfl
  case levels =>
    exact fun i hi => fromFinite 14 (P := fun i => store.levelView i ∧ Ranged (store.level i).lpb ∧
      (store.level i).lpb.val = lpb (store.decodeLevel i) ∧
      (store.level i).zero = (if (store.decodeLevel i).isZero then 1 else 0) ∧
      (store.level i).positive = (if positive (store.decodeLevel i) then 1 else 0)) (by decide) i hi
  case exprArrays => intro _ h; contradiction
  case levelArrays =>
    intro i hi
    change i.val < 3 at hi
    have ids : i = 0 ∨ i = 1 ∨ i = 2 := by
      simp only [Fin.ext_iff]; change i.val = 0 ∨ i.val = 1 ∨ i.val = 2; omega
    rcases ids with rfl | rfl | rfl
    · exact ⟨by decide,rfl,rfl,Or.inl ⟨rfl,rfl,rfl,rfl⟩⟩
    all_goals exact ⟨by decide,rfl,rfl,Or.inr ⟨rfl,by decide,by decide,by decide,rfl⟩⟩
  case slotPrivacy => intros; rfl
  case slots =>
    intro i hi
    rcases smallSlots hi with rfl | rfl | rfl | rfl | rfl
    all_goals
      refine ⟨by decide,by decide,by decide,by decide,Or.inl rfl,⟨by decide,rfl,rfl,by decide⟩,
        fun _ => ⟨⟨by decide,rfl⟩,trivial⟩,fun h => ?_,fun _ => rfl,fun h => ?_,
        fun d hd => ⟨?_,rfl⟩,fun _ => ⟨⟨by decide,rfl⟩,trivial⟩⟩
      · contradiction
      · contradiction
      · exact Option.some.inj hd
  case importedSlots =>
    intro i hi
    rcases smallSlots hi with rfl | rfl | rfl | rfl | rfl <;> intro h <;> contradiction
  case inductiveBatchMode => intros; exact ⟨rfl,trivial⟩
  case admittedNames =>
    intro i hi _
    refine ⟨(by decide : Ranged 1),fun _ h => ?_,fun h => ?_,fun _ => ⟨rfl,rfl,_,hi,rfl⟩⟩
    · contradiction
    · exact (of_decide_eq_false rfl (show (1 : Cell) = 0 from h)).elim
  case natPrimitivePublic =>
    intro i hi _
    rcases smallSlots hi with rfl|rfl|rfl|rfl|rfl <;> rfl
  case exportedPublic => intro _ h; contradiction
  case publicNamesUnique =>
    intro i j hi hj _ _ same
    rcases smallSlots hi with rfl | rfl | rfl | rfl | rfl <;>
      rcases smallSlots hj with rfl | rfl | rfl | rfl | rfl <;>
      first | rfl | exact (of_decide_eq_false rfl same).elim
  case admittedRank => intro _ _ h; exact h
  case occurrenceBits => intro e a b h; rcases h with h | h | h | h <;> contradiction
  case annotationMatches =>
    intro i n hi
    have nonmember : ∀ pin ∈ Reserved.annotations, (store.signature i).name ≠ pin.1.name := by
      intro pin mem
      have names : Reserved.annotations.map (fun d => d.1.name) =
          ["optParam","autoParam","outParam","semiOutParam"].map (.str .anonymous ·) := by cbv
      have hn := List.mem_map_of_mem (f := fun d : Signature × Nat => d.1.name) mem
      rw [names] at hn
      simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hn
      rcases smallSlots hi with rfl|rfl|rfl|rfl|rfl <;>
        rcases hn with h|h|h|h <;> rw [h] <;> decide
    change 0 = _
    symm
    apply List.countP_eq_zero.mpr
    intro pin mem both
    exact nonmember pin mem (congrArg Signature.name (eq_of_beq (Bool.and_eq_true_iff.mp both).1))
  case annotationEarlier => intros; rfl

end VLean.AdmissionSoundness.QuotientPackage.Example
