import Proof.Families.RecursorOpening
import Proof.Families.EquationTelescope

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem

-- In the index-free case the motive binder is exactly a function into a
-- sort. Closing any earlier parameter preserves that sort in its codomain.
def unindexedMotiveAt : ConLeche.Expr → Nat → ConLeche.Level → Prop
  | .forallE A _, 0, u => ∃ dom, A = .forallE dom (.sort u)
  | .forallE _ B, k+1, u => unindexedMotiveAt B k u
  | _, _, _ => False

private theorem motiveAtAbstract {T : ConLeche.Expr} {i : Nat} {u : ConLeche.Level}
    (h : unindexedMotiveAt T i u) (d k : Nat) : unindexedMotiveAt (T.abstract1 d k) i u := by
  induction i generalizing T k with
  | zero =>
    cases T <;> try contradiction
    case forallE =>
      obtain ⟨A,rfl⟩ := h
      exact ⟨_,rfl⟩
  | succ i ih =>
    cases T <;> try contradiction
    case forallE => exact ih h (k+1)

private theorem motiveAtClose (ns : Names) {xs : List Expr}
    (vars : ∀ x ∈ xs, x = .fvar (localDepth x) (localDomain x))
    (endType : ConLeche.Expr) {k : Nat} {d : Nat} {A : Expr} {u : ConLeche.Level}
    (atMotive : xs[k]? = some (.fvar d A)) (domain : ∃ T, term ns id A = .forallE T (.sort u)) :
    unindexedMotiveAt (closePiAt ns id xs endType) k u := by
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
    {T : ConLeche.Expr} {u : ConLeche.Level} {i : Nat} (h : unindexedMotiveAt T i u) :
    unindexedMotiveAt (T.instantiateLevelParams ps us) i (u.subst ps us) := by
  induction i generalizing T with
  | zero =>
    cases T <;> try contradiction
    case forallE =>
      obtain ⟨_,rfl⟩ := h
      exact ⟨_,rfl⟩
  | succ i ih =>
    cases T <;> try contradiction
    case forallE => exact ih h

private theorem motiveAtStrip {T r : ConLeche.Expr} {pre : List ConLeche.Expr} {u : ConLeche.Level}
    {rp np : Nat} (lt : np < rp) (h : unindexedMotiveAt T np u) (peel : T.stripPis rp = some (pre,r)) :
    (pre.getD np default).piResult = .sort u := by
  induction rp generalizing T pre np with
  | zero => omega
  | succ rp ih =>
    cases T <;> try contradiction
    case forallE =>
      obtain ⟨⟨xs,_⟩,hp,eq⟩ := Option.map_eq_some_iff.mp peel
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      cases np with
      | zero =>
        obtain ⟨dom,rfl⟩ := h
        rfl
      | succ k => exact ih (np := k) (pre := xs) (by omega) h hp

theorem motiveLevelFromShape {b : Block} {member : Member} (n : Names)
    (us : List ConLeche.Level) (φ : ConLeche.Name → Nat) (len : us.length = b.recFormals.length)
    (atSlot : unindexedMotiveAt (member.recursor.translate n b.recFormals).type b.numParams
      (if b.large then .param ((declarationNames n b.recFormals).levelParam 0) else .zero))
    (wide : b.numParams < b.recPrefix)
    {ds : List ConLeche.Expr}
    (raw : (member.recursor.translate n b.recFormals).type.stripPis (b.recPrefix+1) =
      some (ds,.app (.bvar (b.recPrefix-b.numParams)) (.bvar 0)))
    {pre idx : List ConLeche.Expr} {rest body : ConLeche.Expr} {u : ConLeche.Level}
    (peel : ((member.recursor.translate n b.recFormals).type.instantiateLevelParams b.recFormals us).stripPis
      b.recPrefix = some (pre,rest))
    (tail : rest.stripPis 1 = some (idx,body)) (motive : ConLeche.motiveLevel? pre 0 body = some u) :
    u.eval φ = if b.large then ConLeche.Level.assign b.recFormals (lv φ us)
      ((declarationNames n b.recFormals).levelParam 0) else 0 := by
  let ns := declarationNames n b.recFormals
  let w : ConLeche.Level := if b.large then .param (ns.levelParam 0) else .zero
  have slots := motiveAtStrip wide (motiveAtLevels b.recFormals us atSlot) peel
  have both := ConLeche.stripPis_append _ peel tail
  rw [ConLeche.Expr.stripPis_instantiateLevelParams,raw] at both
  have endBody : body = .app (.bvar (b.recPrefix-b.numParams)) (.bvar 0) :=
    (Prod.mk.inj (Option.some.inj both)).2.symm
  have sz : pre.length = b.recPrefix := ConLeche.Expr.stripPis_length _ peel
  rw [endBody] at motive
  simp only [ConLeche.motiveLevel?,ConLeche.Expr.getAppFn,Nat.zero_add,sz,
    if_pos (by omega : 1 ≤ b.recPrefix-b.numParams ∧ b.recPrefix-b.numParams < 1+b.recPrefix),
    show b.recPrefix-1-(b.recPrefix-b.numParams-1) = b.numParams by omega,slots,Option.some.injEq] at motive
  rw [← motive]
  cases flag : b.large with
  | false => simp [w,flag,ConLeche.Level.subst,ConLeche.Level.eval]
  | true =>
    have inside : ns.levelParam 0 ∈ b.recFormals := by simp [ns,declarationNames,Block.recFormals,flag]
    simp only [w,flag,ite_true,ConLeche.Level.eval_subst,ConLeche.Level.eval]
    exact (assign_map_eval φ b.recFormals us len _ inside).symm

theorem RecursorOpening.Checked.motiveLevel {ann Γ b member roles} {o : FormerOpening ann Γ b member}
    {r : RecursorOpening o} (h : r.Checked roles) (single : b.members = [member]) (n : Names)
    (us : List ConLeche.Level) (φ : ConLeche.Name → Nat) (len : us.length = b.recFormals.length)
    {pre idx : List ConLeche.Expr} {rest body : ConLeche.Expr} {u : ConLeche.Level}
    (peel : ((member.recursor.translate n b.recFormals).type.instantiateLevelParams b.recFormals us).stripPis
      b.recPrefix = some (pre,rest))
    (tail : rest.stripPis 1 = some (idx,body)) (motive : ConLeche.motiveLevel? pre 0 body = some u) :
    u.eval φ = if b.large then ConLeche.Level.assign b.recFormals (lv φ us)
      ((declarationNames n b.recFormals).levelParam 0) else 0 := by
  let ns := declarationNames n b.recFormals
  let T := (member.recursor.translate n b.recFormals).type
  let w : ConLeche.Level := if b.large then .param (ns.levelParam 0) else .zero
  have lt : o.params.length < r.pre.length := by simp [RecursorOpening.pre]
  have atSlot : unindexedMotiveAt T b.numParams w := by
    change unindexedMotiveAt (term ns id member.recursor.type) _ _
    rw [closePiEq (fun _ _ _ _ _ => id) h.close ns id Function.injective_id,← o.count]
    apply motiveAtClose ns (orderedOfLocals h.order).locals _ (d := r.motiveDepth)
    · change (r.pre ++ [r.major])[o.params.length]? = some r.motive
      simp [List.getElem?_append_left lt,RecursorOpening.pre]
    · cases flag : b.large <;> exact ⟨term ns id r.majorType,by simp [RecursorOpening.motive,term,level,w,flag]⟩
  obtain ⟨sm,ds,raw⟩ := h.resultType single n
  exact motiveLevelFromShape n us φ len atSlot sm raw peel tail motive

end VLean.Core.Families
