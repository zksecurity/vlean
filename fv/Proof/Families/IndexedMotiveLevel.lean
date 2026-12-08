import Proof.Families.IndexedRecursorShape
import Proof.Families.RecursorFit

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem

private def motiveAt : ConLeche.Expr → Nat → ConLeche.Level → Prop
  | .forallE A _, 0, u => A.piResult = .sort u
  | .forallE _ B, k+1, u => motiveAt B k u
  | _, _, _ => False

private theorem sortAbstract {A : ConLeche.Expr} {u : ConLeche.Level}
    (h : A.piResult = .sort u) (d k : Nat) : (A.abstract1 d k).piResult = .sort u := by
  induction A generalizing k <;> try contradiction
  case sort v => exact h
  case forallE a body ia ib => exact ib h (k+1)

private theorem motiveAtAbstract {T : ConLeche.Expr} {i : Nat} {u : ConLeche.Level}
    (h : motiveAt T i u) (d k : Nat) : motiveAt (T.abstract1 d k) i u := by
  induction i generalizing T k with
  | zero =>
    cases T <;> try contradiction
    exact sortAbstract h d k
  | succ i ih =>
    cases T <;> try contradiction
    exact ih h (k+1)

private theorem motiveAtClose (ns : Names) {xs : List Expr}
    (vars : ∀ x ∈ xs, x = .fvar (localDepth x) (localDomain x))
    (endType : ConLeche.Expr) {k : Nat} {d : Nat} {A : Expr} {u : ConLeche.Level}
    (atMotive : xs[k]? = some (.fvar d A)) (domain : (term ns id A).piResult = .sort u) :
    motiveAt (closePiAt ns id xs endType) k u := by
  induction xs generalizing k with
  | nil => simp at atMotive
  | cons x xs ih =>
    have hx := vars x List.mem_cons_self
    cases x <;> cases hx
    case fvar.refl kx a =>
      cases k with
      | zero => cases atMotive; exact domain
      | succ k =>
        exact motiveAtAbstract (ih (fun z hz => vars z (List.mem_cons_of_mem _ hz)) atMotive) kx 0

private theorem motiveAtLevels (ps : List ConLeche.Name) (us : List ConLeche.Level)
    {T : ConLeche.Expr} {u : ConLeche.Level} {i : Nat} (h : motiveAt T i u) :
    motiveAt (T.instantiateLevelParams ps us) i (u.subst ps us) := by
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

private theorem motiveAtStrip {T r : ConLeche.Expr} {pre : List ConLeche.Expr} {u : ConLeche.Level}
    {rp np : Nat} (lt : np < rp) (h : motiveAt T np u) (peel : T.stripPis rp = some (pre,r)) :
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

private theorem closePiResult (ns : Names) {xs : List Expr} {A : Expr} {u : ConLeche.Level}
    (h : (term ns id A).piResult = .sort u) : (closePiAt ns id xs (term ns id A)).piResult = .sort u := by
  induction xs with
  | nil => exact h
  | cons x xs ih =>
    change (closePiAt ns id (x :: xs) (term ns id A)).piResult = _
    cases x <;> try exact ih
    case fvar d B => exact sortAbstract ih d 0

theorem IndexedFrame.motiveLevel {ann Γ b member roles} (o : IndexedFrame roles ann Γ b member)
    (single : b.members = [member]) (n : Names)
    (us : List ConLeche.Level) (φ : ConLeche.Name → Nat) (len : us.length = b.recFormals.length)
    {pre idx : List ConLeche.Expr} {rest body : ConLeche.Expr} {u : ConLeche.Level}
    (peel : ((member.recursor.translate n b.recFormals).type.instantiateLevelParams b.recFormals us).stripPis
      b.recPrefix = some (pre,rest))
    (tail : rest.stripPis (member.numIndices+1) = some (idx,body))
    (motive : ConLeche.motiveLevel? pre member.numIndices body = some u) :
    u.eval φ = b.motiveUniverse n (ConLeche.Level.assign b.recFormals (lv φ us)) := by
  let ns := declarationNames n b.recFormals
  let T := (member.recursor.translate n b.recFormals).type
  let w : ConLeche.Level := if b.large then .param (ns.levelParam 0) else .zero
  have lt : o.params.length < o.prefixVars.length := by simp [IndexedFrame.prefixVars]
  have atSlot : motiveAt T b.numParams w := by
    change motiveAt (term ns id member.recursor.type) _ _
    rw [closePiEq (fun _ _ _ _ _ => id) o.recursor.typeShape ns id Function.injective_id,← o.former.paramCount]
    apply motiveAtClose ns (orderedOfLocals o.recursor.localOrder).locals _ (d := o.motiveDepth)
    · change ((o.prefixVars ++ o.indices) ++ [o.major])[o.params.length]? = some o.motive
      have valid : o.params.length < (o.prefixVars ++ o.indices).length := by simp; omega
      simp [List.getElem?_append_left valid,List.getElem?_append_left lt,IndexedFrame.prefixVars]
    · rw [closePiEq (fun _ _ _ _ _ => id) o.recursor.motiveShape ns id Function.injective_id]
      apply closePiResult
      cases flag : b.large <;> simp [term,level,w,flag,ConLeche.Expr.piResult]
  have ample : b.numParams < b.recPrefix := by
    rw [← o.prefixLength single,← o.former.paramCount]; exact lt
  have slots := motiveAtStrip ample (motiveAtLevels b.recFormals us atSlot) peel
  obtain ⟨ds,raw⟩ := o.resultType single n
  have both := ConLeche.stripPis_append _ peel tail
  rw [← Nat.add_assoc,ConLeche.Expr.stripPis_instantiateLevelParams,raw] at both
  have endBody := congrArg ConLeche.Expr.getAppFn (Prod.mk.inj (Option.some.inj both)).2.symm
  rw [ConLeche.Expr.getAppFn_instantiateLevelParams] at endBody
  simp only [ConLeche.Expr.getAppFn,ConLeche.Expr.getAppFn_mkAppN,ConLeche.Expr.instantiateLevelParams] at endBody
  have sz : pre.length = b.recPrefix := ConLeche.Expr.stripPis_length _ peel
  simp only [ConLeche.motiveLevel?,endBody,sz,
    if_pos (by omega : member.numIndices+1 ≤ b.recPrefix+member.numIndices-b.numParams ∧
      b.recPrefix+member.numIndices-b.numParams < member.numIndices+1+b.recPrefix),
    show b.recPrefix-1-(b.recPrefix+member.numIndices-b.numParams-(member.numIndices+1)) = b.numParams by omega,
    slots,Option.some.injEq] at motive
  rw [← motive]
  cases flag : b.large with
  | false => simp [w,flag,Block.motiveUniverse,ConLeche.Level.subst,ConLeche.Level.eval]
  | true =>
    have inside : ns.levelParam 0 ∈ b.recFormals := by simp [ns,declarationNames,Block.recFormals,flag]
    simp only [w,flag,ite_true,Block.motiveUniverse,ConLeche.Level.eval_subst,ConLeche.Level.eval]
    exact (assign_map_eval φ b.recFormals us len _ inside).symm

theorem IndexedFrame.motiveLevel_some {ann Γ b member roles} (o : IndexedFrame roles ann Γ b member)
    (single : b.members = [member]) (n : Names)
    (us : List ConLeche.Level) (len : us.length = b.recFormals.length)
    {pre idx : List ConLeche.Expr} {rest body : ConLeche.Expr}
    (peel : ((member.recursor.translate n b.recFormals).type.instantiateLevelParams b.recFormals us).stripPis
      b.recPrefix = some (pre,rest))
    (tail : rest.stripPis (member.numIndices+1) = some (idx,body))
    : ∃ v : ConLeche.Level, ConLeche.motiveLevel? pre member.numIndices body = some v := by
  let ns := declarationNames n b.recFormals
  let T := (member.recursor.translate n b.recFormals).type
  let w : ConLeche.Level := if b.large then .param (ns.levelParam 0) else .zero
  have lt : o.params.length < o.prefixVars.length := by simp [IndexedFrame.prefixVars]
  have atSlot : motiveAt T b.numParams w := by
    change motiveAt (term ns id member.recursor.type) _ _
    rw [closePiEq (fun _ _ _ _ _ => id) o.recursor.typeShape ns id Function.injective_id,← o.former.paramCount]
    apply motiveAtClose ns (orderedOfLocals o.recursor.localOrder).locals _ (d := o.motiveDepth)
    · change ((o.prefixVars ++ o.indices) ++ [o.major])[o.params.length]? = some o.motive
      have valid : o.params.length < (o.prefixVars ++ o.indices).length := by simp; omega
      simp [List.getElem?_append_left valid,List.getElem?_append_left lt,IndexedFrame.prefixVars]
    · rw [closePiEq (fun _ _ _ _ _ => id) o.recursor.motiveShape ns id Function.injective_id]
      apply closePiResult
      cases flag : b.large <;> simp [term,level,w,flag,ConLeche.Expr.piResult]
  have ample : b.numParams < b.recPrefix := by
    rw [← o.prefixLength single,← o.former.paramCount]; exact lt
  have slots := motiveAtStrip ample (motiveAtLevels b.recFormals us atSlot) peel
  obtain ⟨ds,raw⟩ := o.resultType single n
  have both := ConLeche.stripPis_append _ peel tail
  rw [← Nat.add_assoc,ConLeche.Expr.stripPis_instantiateLevelParams,raw] at both
  have endBody := congrArg ConLeche.Expr.getAppFn (Prod.mk.inj (Option.some.inj both)).2.symm
  rw [ConLeche.Expr.getAppFn_instantiateLevelParams] at endBody
  simp only [ConLeche.Expr.getAppFn,ConLeche.Expr.getAppFn_mkAppN,ConLeche.Expr.instantiateLevelParams] at endBody
  have sz : pre.length = b.recPrefix := ConLeche.Expr.stripPis_length _ peel
  refine ⟨w.subst b.recFormals us,?_⟩
  · simp only [ConLeche.motiveLevel?,endBody,sz,
      if_pos (by omega : member.numIndices+1 ≤ b.recPrefix+member.numIndices-b.numParams ∧
        b.recPrefix+member.numIndices-b.numParams < member.numIndices+1+b.recPrefix),
      show b.recPrefix-1-(b.recPrefix+member.numIndices-b.numParams-(member.numIndices+1)) = b.numParams by omega,
      slots]

end VLean.Core.Families
