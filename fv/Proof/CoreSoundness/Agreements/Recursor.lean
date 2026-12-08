/- Identify the installed recursor, constructor, family and equation records. -/
import Proof.CoreSoundness.Agreements.Environment
import Spec.Rules.RecursorRows
import Spec.Rules.InductiveStructural

set_option autoImplicit false
namespace VLean.CoreSoundness
open VLean.Core

structure RecursorAgreement (source : Environment) (ds : RecursorRows.Declarations)
    (names : Names) (env : ConLeche.Env) : Prop where
  -- RecData gives the rule prefix and index count for the installed recursor.
  recLookup : ∀ r p i q, source.kind r = .recursorSlot → source.recData r p i q →
    ∃ cv isK rules, env.find? (names.constant r) = some (.recInfo cv (p + i) p isK rules)
  -- CtorOf and CtorData identify the stored constructor, its family, and its parameter count.
  ctorLookup : ∀ k c j p f q, source.kind k = .ctorSlot → ds.ctorOf k c j → ds.ctorData k p f q →
    ∃ cv nf, env.find? (names.constant k) = some (.ctorInfo cv p nf (names.constant c))
  -- The family slot selected by CtorOf is an inductive declaration.
  familyLookup : ∀ k c j, ds.ctorOf k c j →
    ∃ cv caps, env.find? (names.constant c) = some (.indInfo cv caps)
  -- RecItem's constructor address, field count and RHS identify the first rule for that
  -- constructor. The installed rule's level comparands have its family's universe arity.
  itemLookup : ∀ r j f k rhs cv mi rp isK rules, ds.recItem r j f k rhs →
    env.find? (names.constant r) = some (.recInfo cv mi rp isK rules) →
    ∃ rl, rules.find? (fun item => item.ctor == names.constant k) = some rl ∧ rl.nfields = f ∧
      rl.rhs = term (declarationNames names cv.levelParams) id rhs ∧
      ∀ c ord cvC np nf cvT caps, ds.ctorOf k c ord →
        env.find? (names.constant k) = some (.ctorInfo cvC np nf (names.constant c)) →
        env.find? (names.constant c) = some (.indInfo cvT caps) →
        ∀ us args, (ConLeche.recFireComparands rl np cv.levelParams us cvC.levelParams args rp).1.length =
          cvT.levelParams.length

end VLean.CoreSoundness
