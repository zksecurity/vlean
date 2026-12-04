import Spec.BatchBoundary.PointIdentity
import Proof.AdmissionSoundness.Reads

set_option autoImplicit false
namespace VLean.AdmissionSoundness
open VLean.AdmissionRules VLean.CoreSoundness

def pointPayload : Value → Option (Cell × Cell × Value × Option Value)
  | .snoc (.snoc (.start .addrAxiom [u]) (.name _)) t => some (0,u,t,none)
  | .snoc (.snoc (.start .addrThm [u]) (.name _)) t => some (2,u,t,none)
  | .snoc (.snoc (.snoc (.start .addrDef [u]) (.name _)) t) b => some (1,u,t,some b)
  | .snoc (.snoc (.snoc (.start .addrOpaque [u]) (.name _)) t) b => some (3,u,t,some b)
  | _ => none

set_option maxHeartbeats 800000 in
theorem pointPayloadOfRow {s : Store} {j : Inputs s} {i : Cell} {v : Value}
    (point : (s.slot i).kind.val ≤ 3) (row : Admission s j (publications s i v)) :
    let c := s.slot i
    pointPayload c.address = some (c.kind,c.u,s.termValue c.ty,
      if c.kind = 1 ∨ c.kind = 3 then some (s.termValue c.value) else none) := by
  dsimp only
  have head : (publications s i v).head?.map Publication.fact = some (.address i (s.slot i).address) := rfl
  generalize he : publications s i v = out at row head
  cases row <;> try (cases head; done)
  all_goals
    injection head with eq
    injection eq with eqId eqAddr
    subst i
  all_goals try (rw [‹(s.slot _).kind = _›] at point; exact (of_decide_eq_false rfl point).elim)
  all_goals
    expose_names
    rw [← eqAddr]
    first
      | rw [show addrAxiomValue = _ from ‹addrAxiomValue = Value.record .addrAxiom _ _›]
      | rw [show addrDefValue = _ from ‹addrDefValue = Value.record .addrDef _ _›]
      | rw [show addrThmValue = _ from ‹addrThmValue = Value.record .addrThm _ _›]
      | rw [show addrOpaqueValue = _ from ‹addrOpaqueValue = Value.record .addrOpaque _ _›]
    rw [‹(s.slot c).kind = _›, ‹s.termValue (s.slot c).ty = _›]
    first | rfl | rw [‹s.termValue (s.slot c).value = _›]; rfl

-- This fold is used only on the image of Value.ofTerm. Ordinary leaves contain
-- exactly the four term forms without child terms or declaration addresses.
private def decodeTerm (name : Value → ConLeche.Name) (n : Names) : Value → ConLeche.Expr
  | .leaf e => term n id e
  | .fvar k t => .fvar k (decodeTerm name n t)
  | .constant a us => .const (name a) (us.map (level n))
  | .app a b => .app (decodeTerm name n a) (decodeTerm name n b)
  | .lam a b => .lam (decodeTerm name n a) (decodeTerm name n b)
  | .pi a b => .forallE (decodeTerm name n a) (decodeTerm name n b)
  | .letE t v b => .letE (decodeTerm name n t) (decodeTerm name n v) (decodeTerm name n b)
  | .proj a j t => .proj (name a) j (decodeTerm name n t)
  | _ => .bvar 0

private theorem decoded (name : Value → ConLeche.Name) (s : Store) (ps : List ConLeche.Name) (e : Expr) :
    decodeTerm name (declarationNames slotNames ps)
      (Value.ofTerm (fun i => (s.slot (Fin.ofNat _ i)).address) e) =
      term (declarationNames (batchNames s name) ps) id e := by
  have levels (l : Level) : level (declarationNames slotNames ps) l =
      level (declarationNames (batchNames s name) ps) l := by
    induction l <;> simp [level, *] <;> rfl
  have ls : level (declarationNames slotNames ps) = level (declarationNames (batchNames s name) ps) :=
    funext levels
  induction e <;> simp only [Value.ofTerm, decodeTerm, term, ls, id_eq, *] <;> rfl

theorem batchTemplatesEqual {s t : Store} {i k e f : Cell} (name : Value → ConLeche.Name)
    (u : (s.slot i).u = (t.slot k).u) (h : s.termValue e = t.termValue f) :
    batchTemplate s name i e = batchTemplate t name k f := by
  have ps : formals s i = formals t k := by simp only [formals,u]
  unfold batchTemplate
  rw [← decoded, ← decoded, ps]
  exact congrArg (decodeTerm name _) h

theorem samePointRecord {s t : Store} {j : Inputs s} {k : Inputs t} {i h : Cell} {v w : Value}
    (name : Value → ConLeche.Name)
    (one : Admission s j (publications s i v)) (two : Admission t k (publications t h w))
    (point : (s.slot i).kind.val ≤ 3) (otherPoint : (t.slot h).kind.val ≤ 3)
    (same : (s.slot i).address = (t.slot h).address) :
    (s.slot i).kind = (t.slot h).kind ∧ batchRecord s name i = batchRecord t name h ∧
    ((s.slot i).kind = 1 ∨ (s.slot i).kind = 3 →
      batchTemplate s name i (s.slot i).value = batchTemplate t name h (t.slot h).value) := by
  have ha := pointPayloadOfRow point one
  dsimp only at ha
  rw [same, pointPayloadOfRow otherPoint two] at ha
  obtain ⟨hk,hu,ht,hb⟩ := (by simpa only [Option.some.injEq,Prod.mk.injEq] using ha.symm :
      (s.slot i).kind = (t.slot h).kind ∧ _ ∧ _ ∧ _)
  have ps : formals s i = formals t h := by simp only [formals,hu]
  have tm (e f : Cell) (v : s.termValue e = t.termValue f) : batchTemplate s name i e =
      batchTemplate t name h f := by
    unfold batchTemplate
    rw [← decoded, ← decoded, ps]
    exact congrArg (decodeTerm name _) v
  have bod (kind : (s.slot i).kind = 1 ∨ (s.slot i).kind = 3) := tm _ _
    (Option.some.inj (by simpa only [← hk,if_pos kind] using hb))
  refine ⟨hk,?_,bod⟩
  simp only [batchRecord,same,ps,tm _ _ ht,hk]
  by_cases defn : (t.slot h).kind = 1
  · rw [bod (Or.inl (hk.trans defn))]
  · simp [defn]

theorem addressNameInjective (as : List Value) (a : Value) (ha : a ∈ as) (b : Value) (hb : b ∈ as)
    (eq : addressName as a = addressName as b) : a = b := by
  have same := (ConLeche.Name.num.inj eq).2
  have found (x : Value) (hx : x ∈ as) : as[as.idxOf x]? = some x := by
    rw [List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem hx), List.getElem_idxOf]
  exact Option.some.inj ((found a ha).symm.trans ((congrArg (fun i => as[i]?) same).trans (found b hb)))

end VLean.AdmissionSoundness
