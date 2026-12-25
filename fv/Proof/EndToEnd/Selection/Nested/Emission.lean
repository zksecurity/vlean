import Proof.EndToEnd.Selection.Nested.Classes
import Proof.EndToEnd.Selection.Nested.Projections

/-! The generated recursor types and rules of a nested block, and the stream
comparisons against them, over the selected history. The generator reads only
the witness, so its equations are kept. The typings and comparisons are
replayed at the selected stage and view. This needs that the generated terms
use only selected names. -/
set_option autoImplicit false
namespace VLean.EndToEnd.Selection.Nested
open Core Core.Families Core.Families.Nested.PublicCheck
open Core.Families.Nested (SourceGroup PublicBlock)
open Core.Admission

variable {Q : ConLeche.Name → Prop} {Γ Δ after : Context} {p : PublicBlock}
  {groups groups' : List SourceGroup} {h h' : Reserved.History} {ann : Nat → Option Nat}
  {src : Core.Families.Nested.PublicCheck.Sources Γ groups}
  {dst : Core.Families.Nested.PublicCheck.Sources Δ groups'} {w : RelaxedWitness}

/-- The view that holds the generated recursors. -/
theorem Moves.rules_view (move : Moves Q src dst p) (types : ∀ t ∈ w.gtys, Fits Q t) :
    ViewMoves Q (rulesBundle (Reserved.roles h) src p w).view
      (rulesBundle (Reserved.roles h') dst p w).view :=
  (move.view.ctors move.block).rules types

section
variable (move : Moves Q src dst p)
  (cert : RelaxedCertificate (Reserved.roles h) ann groups Γ p src w after)
include move cert

/-- The field `generatedTypes` of the certificate. -/
theorem Moves.generatedTypes (types : ∀ t ∈ w.gtys, Fits Q t) :
    ∀ (r : Nat) rc c t, (shape p w.sort).recs[r]? = some rc →
      w.read.recCls[r]? = some c → w.gtys[r]? = some t →
      (rc.tgt = (w.gen.cls.getD c default).member.getD (shape p w.sort).k ∧
        rc.rP = w.gen.nP + w.gen.slots.length ∧ rc.mI = rc.rP + (w.gen.cls.getD c default).nIdx) ∧
      ConLeche.classGenRecTy w.gen c = some t ∧
      t.looseBVarsBounded 0 = true ∧ t.hasFvar = false ∧
      t.allLevelParamsDefined rc.cvR.levelParams = true ∧
      (∃ u, (ctorRecBundle (Reserved.roles h') dst p).infer Δ.1 0 t (.sort u)) ∧
      (ctorRecBundle (Reserved.roles h') dst p).compare 0 rc.cvR.type t := by
  intro r rc c t hrc hc ht
  obtain ⟨layout, made, closed, noFvar, levels, ⟨u, typed⟩, compared⟩ :=
    cert.generatedTypes r rc c t hrc hc ht
  have stage := move.stage.ctors (h := h) (h' := h') move.free
  have view := move.view.ctors move.block
  have fits := types t (List.mem_of_getElem? ht)
  exact ⟨layout, made, closed, noFvar, levels, ⟨u, (infer_move move.lit stage view typed fits).1⟩,
    compare_move stage view compared (move.block.recs (List.mem_of_getElem? hrc)).2.1 fits⟩

/-- The field `generatedRules` of the certificate. -/
theorem Moves.generatedRules (types : ∀ t ∈ w.gtys, Fits Q t)
    (rules : ∀ gs ∈ w.gens, ∀ e ∈ gs, Fits Q e) :
    ∀ (r : Nat) rc c gens, (shape p w.sort).recs[r]? = some rc →
      w.read.recCls[r]? = some c → w.gens[r]? = some gens →
      (w.gen.ctors.getD c []).length = gens.length ∧
      ∀ (j : Nat) x g, (w.gen.ctors.getD c [])[j]? = some x → gens[j]? = some g →
        ConLeche.classGenRule w.gen
            (ConLeche.classRecOf w.read.recCls (generatedConsts (shape p w.sort).recs w.gtys))
            (rc.cvR.levelParams.map .param) c x = some g ∧
        g.looseBVarsBounded 0 = true ∧ g.hasFvar = false ∧
        g.allLevelParamsDefined rc.cvR.levelParams = true ∧
        (∃ rbs body, g.stripLams (w.gen.nP + w.gen.slots.length + x.nF) = some (rbs, body) ∧
          ∀ b ∈ rbs, ResolvesAt Δ.1 (ctorView dst p) b) ∧
        ∃ ty, (rulesBundle (Reserved.roles h') dst p w).infer Δ.1 0 g ty := by
  intro r rc c gens hrc hc hgens
  obtain ⟨count, all⟩ := cert.generatedRules r rc c gens hrc hc hgens
  refine ⟨count, fun j x g hx hg => ?_⟩
  obtain ⟨made, closed, noFvar, levels, ⟨rbs, body, strip, resolved⟩, ty, typed⟩ := all j x g hx hg
  have fits := rules gens (List.mem_of_getElem? hgens) g (List.mem_of_getElem? hg)
  exact ⟨made, closed, noFvar, levels,
    ⟨rbs, body, strip,
      rule_binders_move move.lit (move.view.ctors move.block) fits typed strip resolved⟩,
    ty, (infer_move move.lit (move.stage.rules (h := h) (h' := h') move.free)
      (move.rules_view (h := h) (h' := h') types) typed fits).1⟩

/-- The field `streamTypes` of the certificate. -/
theorem Moves.streamTypes (types : ∀ t ∈ w.gtys, Fits Q t) :
    ∀ (r : Nat) rc t, (shape p w.sort).recs[r]? = some rc → w.gtys[r]? = some t →
      rc.cvR.type = t ∨
        RecTypeAt Δ.1 (streamBundle (Reserved.roles h') dst p w) rc.cvR.levelParams (rc.mI + 1)
          rc.cvR.type t :=
  fun r rc t hrc ht => (cert.streamTypes r rc t hrc ht).imp_right fun read =>
    recType_move move.lit (move.stage.rules (h := h) (h' := h') move.free)
      (move.rules_view (h := h) (h' := h') types) read
      (move.block.recs (List.mem_of_getElem? hrc)).2.1 (types t (List.mem_of_getElem? ht))

/-- The field `streamRules` of the certificate. -/
theorem Moves.streamRules (types : ∀ t ∈ w.gtys, Fits Q t)
    (rules : ∀ gs ∈ w.gens, ∀ e ∈ gs, Fits Q e) :
    ∀ (r : Nat) rc gens, (shape p w.sort).recs[r]? = some rc → w.gens[r]? = some gens →
      rc.rules.length = gens.length ∧
      ∀ (j : Nat) rule g, rc.rules[j]? = some rule → gens[j]? = some g →
        rule.rhs = g ∨
          RuleAgreeAt Δ.1 (streamBundle (Reserved.roles h') dst p w) rc.cvR.levelParams
            rule.rhs g := by
  intro r rc gens hrc hgens
  obtain ⟨count, all⟩ := cert.streamRules r rc gens hrc hgens
  refine ⟨count, fun j rule g hrule hg => (all j rule g hrule hg).imp_right fun read => ?_⟩
  exact rule_move move.lit (move.stage.rules (h := h) (h' := h') move.free)
    (move.rules_view (h := h) (h' := h') types) read
    ((move.block.recs (List.mem_of_getElem? hrc)).2.2 rule (List.mem_of_getElem? hrule))
    (rules gens (List.mem_of_getElem? hgens) g (List.mem_of_getElem? hg))

end
end VLean.EndToEnd.Selection.Nested

#print axioms VLean.EndToEnd.Selection.Nested.Moves.generatedTypes
#print axioms VLean.EndToEnd.Selection.Nested.Moves.generatedRules
#print axioms VLean.EndToEnd.Selection.Nested.Moves.streamTypes
#print axioms VLean.EndToEnd.Selection.Nested.Moves.streamRules
