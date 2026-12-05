import Proof.Families.MutualShape
import Proof.Families.RecursiveMotiveLevel

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem

private def mutualMotiveAt : ConLeche.Expr → Nat → ConLeche.Level → Prop
  | .forallE A _, 0, u => A.piResult = .sort u
  | .forallE _ B, k+1, u => mutualMotiveAt B k u
  | _, _, _ => False

private theorem mutualSortAbstract {A : ConLeche.Expr} {u : ConLeche.Level}
    (h : A.piResult = .sort u) (d k : Nat) : (A.abstract1 d k).piResult = .sort u := by
  induction A generalizing k <;> try contradiction
  case sort v => exact h
  case forallE a body ia ib => exact ib h (k+1)

private theorem mutualMotiveAtAbstract {T : ConLeche.Expr} {i : Nat} {u : ConLeche.Level}
    (h : mutualMotiveAt T i u) (d k : Nat) : mutualMotiveAt (T.abstract1 d k) i u := by
  induction i generalizing T k with
  | zero =>
    cases T <;> try contradiction
    exact mutualSortAbstract h d k
  | succ i ih =>
    cases T <;> try contradiction
    exact ih h (k+1)

private theorem mutualMotiveAtClose (ns : Names) {xs : List Expr}
    (vars : ∀ x ∈ xs, x = .fvar (localDepth x) (localDomain x))
    (endType : ConLeche.Expr) {k : Nat} {d : Nat} {A : Expr} {u : ConLeche.Level}
    (atMotive : xs[k]? = some (.fvar d A)) (domain : (term ns id A).piResult = .sort u) :
    mutualMotiveAt (closePiAt ns id xs endType) k u := by
  induction xs generalizing k with
  | nil => simp at atMotive
  | cons x xs ih =>
    have hx := vars x List.mem_cons_self
    cases x <;> cases hx
    case fvar.refl kx a =>
      cases k with
      | zero => cases atMotive; exact domain
      | succ k =>
        exact mutualMotiveAtAbstract (ih (fun z hz => vars z (List.mem_cons_of_mem _ hz)) atMotive) kx 0

private theorem mutualMotiveAtLevels (ps : List ConLeche.Name) (us : List ConLeche.Level)
    {T : ConLeche.Expr} {u : ConLeche.Level} {i : Nat} (h : mutualMotiveAt T i u) :
    mutualMotiveAt (T.instantiateLevelParams ps us) i (u.subst ps us) := by
  induction i generalizing T with
  | zero =>
    cases T <;> try contradiction
    case forallE A B =>
      change A.piResult = .sort u at h
      change (A.instantiateLevelParams ps us).piResult = .sort (u.subst ps us)
      rw [ConLeche.Expr.piResult_instantiateLevelParams,h]; rfl
  | succ i ih =>
    cases T <;> try contradiction
    case forallE => exact ih h

private theorem mutualMotiveAtStrip {T r : ConLeche.Expr} {pre : List ConLeche.Expr} {u : ConLeche.Level}
    {rp np : Nat} (lt : np < rp) (h : mutualMotiveAt T np u) (peel : T.stripPis rp = some (pre,r)) :
    (pre.getD np default).piResult = .sort u := by
  induction rp generalizing T pre np with
  | zero => omega
  | succ rp ih =>
    cases T <;> try contradiction
    case forallE =>
      obtain ⟨⟨xs,_⟩,hp,eq⟩ := Option.map_eq_some_iff.mp peel
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      cases np with
      | zero => exact h
      | succ k => exact ih (np := k) (pre := xs) (by omega) h hp

private theorem mutualClosePiResult (ns : Names) {xs : List Expr} {A : Expr} {u : ConLeche.Level}
    (h : (term ns id A).piResult = .sort u) : (closePiAt ns id xs (term ns id A)).piResult = .sort u := by
  induction xs with
  | nil => exact h
  | cons x xs ih =>
    change (closePiAt ns id (x :: xs) (term ns id A)).piResult = _
    cases x <;> try exact ih
    case fvar d B => exact mutualSortAbstract ih d 0

/-- The motive level read by the generated recursor for member `i` is the
block's motive universe. The motive sits at slot `numParams + i`. -/
theorem MutualFamily.motiveLevel {roles ann Γ b L} (family : MutualFamily roles ann Γ b L)
    (i : Fin b.members.length) (n : Names)
    (us : List ConLeche.Level) (φ : ConLeche.Name → Nat) (len : us.length = b.recFormals.length)
    {pre idx : List ConLeche.Expr} {rest body : ConLeche.Expr} {u : ConLeche.Level}
    (peel : ((b.members[i].recursor.translate n b.recFormals).type.instantiateLevelParams b.recFormals us).stripPis
      b.recPrefix = some (pre,rest))
    (tail : rest.stripPis (b.members[i].numIndices+1) = some (idx,body))
    (motive : ConLeche.motiveLevel? pre b.members[i].numIndices body = some u) :
    u.eval φ = b.motiveUniverse n (ConLeche.Level.assign b.recFormals (lv φ us)) := by
  let ns := declarationNames n b.recFormals
  let T := (b.members[i].recursor.translate n b.recFormals).type
  let w : ConLeche.Level := if b.large then .param (ns.levelParam 0) else .zero
  let ml := family.memberLayout i
  let major := Expr.fvar ml.majorDepth (apps (recursiveFamily b b.members[i]) (L.params ++ ml.indices))
  have checked := (family.memberAt i).recursor
  have np := family.paramsCount
  have nf := family.prefixLength
  have atMotive : L.prefixVars[L.params.length+i.val]? = some ml.motive := by
    rw [L.prefixVars_eq,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
      List.getElem?_append_left (by rw [family.motivesCount]; exact i.isLt)]
    exact family.motiveAt i
  have lt : L.params.length + i.val < L.prefixVars.length := (List.getElem?_eq_some_iff.mp atMotive).1
  have atSlot : mutualMotiveAt T (b.numParams + i.val) w := by
    change mutualMotiveAt (term ns id b.members[i].recursor.type) _ _
    rw [closePiEq (fun _ _ _ _ _ => id) checked.typeShape ns id Function.injective_id,← np]
    apply mutualMotiveAtClose ns (orderedOfLocals checked.localOrder).locals _ (d := ml.motiveDepth)
    · change ((L.prefixVars ++ ml.indices) ++ [major])[L.params.length + i.val]? = some ml.motive
      have valid : L.params.length + i.val < (L.prefixVars ++ ml.indices).length := by simp; omega
      rw [List.getElem?_append_left valid,List.getElem?_append_left lt]
      exact atMotive
    · rw [closePiEq (fun _ _ _ _ _ => id) checked.motiveShape ns id Function.injective_id]
      apply mutualClosePiResult
      cases flag : b.large <;> simp [term,level,w,flag,ConLeche.Expr.piResult]
  have ample : b.numParams + i.val < b.recPrefix := by rw [← nf,← np]; exact lt
  have slots := mutualMotiveAtStrip ample (mutualMotiveAtLevels b.recFormals us atSlot) peel
  obtain ⟨ds,raw⟩ := family.resultType i n
  have both := ConLeche.stripPis_append _ peel tail
  rw [← Nat.add_assoc,ConLeche.Expr.stripPis_instantiateLevelParams,raw] at both
  have endBody := congrArg ConLeche.Expr.getAppFn (Prod.mk.inj (Option.some.inj both)).2.symm
  rw [ConLeche.Expr.getAppFn_instantiateLevelParams] at endBody
  simp only [ConLeche.Expr.getAppFn,ConLeche.Expr.getAppFn_mkAppN,ConLeche.Expr.instantiateLevelParams] at endBody
  have sz : pre.length = b.recPrefix := ConLeche.Expr.stripPis_length _ peel
  simp only [ConLeche.motiveLevel?,endBody,sz,
    ite_eq_left (by omega : b.members[i].numIndices+1 ≤ b.recPrefix+b.members[i].numIndices-(b.numParams+i.val) ∧
      b.recPrefix+b.members[i].numIndices-(b.numParams+i.val) < b.members[i].numIndices+1+b.recPrefix),
    show b.recPrefix-1-(b.recPrefix+b.members[i].numIndices-(b.numParams+i.val)-(b.members[i].numIndices+1)) =
      b.numParams+i.val by omega,
    slots,Option.some.injEq] at motive
  rw [← motive]
  cases flag : b.large with
  | false => simp [w,flag,Block.motiveUniverse,ConLeche.Level.subst,ConLeche.Level.eval]
  | true =>
    have inside : ns.levelParam 0 ∈ b.recFormals := by simp [ns,declarationNames,Block.recFormals,flag]
    simp only [w,flag,ite_true,Block.motiveUniverse,ConLeche.Level.eval_subst,ConLeche.Level.eval]
    exact (assign_map_eval φ b.recFormals us len _ inside).symm

end VLean.Core.Families
