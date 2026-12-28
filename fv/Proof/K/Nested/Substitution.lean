import Proof.K.Nested.Substitution.Simplify
import Proof.K.Nested.Substitution.ExpressionEquality

/-! Nested substitution and related level functions of the shared checked K
batch, interpreted as con-leche's K30, K22, and the level operations that use
them. The comparator consumers take the meaning of ClLeq unit reads. -/

set_option autoImplicit false
namespace VLean.K.Nested.Substitution
open Swirl Expressions CoreSoundness

def checkInventory (key : OracleCircuit) : Bool :=
  checkSubst key && checkSubstArray key && checkSubst1 key && checkExpr key &&
    checkByCases key && checkComb key && checkSimp key && checkLeqTop key &&
    checkEquiv key && checkEquivList key && checkNever key && checkLvlEq key

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}

theorem npLSubst_conLeche (batch : Batch key params pvs heights traces events)
    (levelStore : K.Levels.checkAir key = true) (arrays : Arrays.checkInventory key = true)
    (get : Arrays.checkGet key = true) (inventory : checkSubst key = true)
    (constant : Nat → ConLeche.Name)
    {l us out : F} (sent : ((207, [l, us, out]), (1 : F)) ∈ events) :
    level (positionalNames constant) (K.Levels.read traces out) =
      ConLeche.Level.subst (parameterNames (Arrays.readLevels traces us).length)
        ((Arrays.readLevels traces us).map (level (positionalNames constant)))
        (level (positionalNames constant) (K.Levels.read traces l)) := by
  rw [npLSubst_of_request batch levelStore arrays get inventory sent, level_subst_positional]

theorem npLSubstA_conLeche (batch : Batch key params pvs heights traces events)
    (levelStore : K.Levels.checkAir key = true) (arrays : Arrays.checkInventory key = true)
    (get : Arrays.checkGet key = true) (concat : Levels.checkLConcat key = true)
    (subst : checkSubst key = true) (inventory : checkSubstArray key = true)
    (constant : Nat → ConLeche.Name)
    {vs us out : F} (sent : ((208, [vs, us, out]), (1 : F)) ∈ events) :
    (Arrays.readLevels traces out).map (level (positionalNames constant)) =
      ((Arrays.readLevels traces vs).map (level (positionalNames constant))).map
        (ConLeche.Level.subst (parameterNames (Arrays.readLevels traces us).length)
          ((Arrays.readLevels traces us).map (level (positionalNames constant)))) := by
  rw [npLSubstA_of_request batch levelStore arrays get concat subst inventory sent,
    levels_subst_positional]

theorem npLSubst1_conLeche (batch : Batch key params pvs heights traces events)
    (levelStore : K.Levels.checkAir key = true) (inventory : checkSubst1 key = true)
    (constant : Nat → ConLeche.Name)
    {l p v out : F} (sent : ((209, [l, p, v, out]), (1 : F)) ∈ events) :
    level (positionalNames constant) (K.Levels.read traces out) =
      ConLeche.Level.subst [ConLeche.Name.num .anonymous p.val]
        [level (positionalNames constant) (K.Levels.read traces v)]
        (level (positionalNames constant) (K.Levels.read traces l)) := by
  rw [npLSubst1_of_request batch levelStore inventory sent, level_subst_single]

theorem npLInst_conLeche {d : Decoders}
    (store : Judgment.Application.Store key params pvs heights traces events (Arrays.withLevels d traces))
    (levelStore : K.Levels.checkAir key = true) (get : Arrays.checkGet key = true)
    (concat : Levels.checkLConcat key = true) (subst : checkSubst key = true)
    (substArray : checkSubstArray key = true) (inventory : checkExpr key = true)
    (constant : Nat → ConLeche.Name) (index : Nat → Nat)
    {e us out : F} (sent : ((174, [e, us, out]), (1 : F)) ∈ events) :
    term (positionalNames constant) index (readTerm d traces out) =
      (term (positionalNames constant) index (readTerm d traces e)).instantiateLevelParams
        (parameterNames (Arrays.readLevels traces us).length)
        ((Arrays.readLevels traces us).map (level (positionalNames constant))) := by
  rw [npLInst_of_request store levelStore get concat subst substArray inventory sent,
    expr_subst_positional]

end VLean.K.Nested.Substitution
