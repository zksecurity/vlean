import Spec.CoreSoundness.Model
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

-- The conditional constructor-reduction cases use the installed law for a family whose
-- declared result sort is positive at every universe assignment.
def IotaData (s : Environment) (ds : RecursorRows.Declarations) (w : RecursorRows.Row) : Prop :=
  ∃ (c j q ar p count : Nat) (rt rest ft : Expr) (u : Level),
    -- added: recover the family and check the constructor-prefix length.
    ds.ctorOf w.ctorSlot c j ∧ ds.ctorData w.ctorSlot w.ctorPrefix.length w.fields.length q ∧
    -- added: check that the recursor type has binders through the major position.
    s.constType w.recSlot w.levels.length rt w.provider ∧
    PiTail rt (w.prefix.length + w.indices.length + 1) rest ∧
    -- added: peel the family type to a sort and certify it is always positive.
    s.constType c ar ft p ∧ PiTail ft count (.sort u) ∧ Pos u

inductive IotaReduction (s : Environment) (ds : RecursorRows.Declarations) : Expr → Expr → Prop where
  | red_iota (e out : Expr) (w : RecursorRows.Row) (pre : RecursorRows.Prefix s ds e w)
      (step : w.major = w.reduced ∨ Red s w.major w.reduced) (pub : RecursorRows.Public s ds w)
      (succ : s.natOpClass w.ctorSlot = 15 → ∃ n, w.major = .natLit n)
      (ctor : RecursorRows.CtorSpine w) (fire : RecursorRows.Fire ds w out)
      -- added: certify the recursor telescope, constructor arity and positive family.
      (data : IotaData s ds w) (closed : closedPair e out) : IotaReduction s ds e out
  | red_iota_succ (e out safe : Expr) (w : RecursorRows.Row) (pre : RecursorRows.Prefix s ds e w)
      (step : w.major = w.reduced ∨ Red s w.major w.reduced) (pub : RecursorRows.Public s ds w)
      (succ : s.natOpClass w.ctorSlot = 15) (safety : NatSafe s w.reduced safe)
      (ctor : RecursorRows.CtorSpine w) (fire : RecursorRows.Fire ds w out)
      -- added: certify the recursor telescope, constructor arity and positive family.
      (data : IotaData s ds w) (closed : closedPair e out) : IotaReduction s ds e out
  | red_iota_string (e out expanded : Expr) (str : String) (w : RecursorRows.Row)
      (pre : RecursorRows.Prefix s ds e w) (literal : w.major = .strLit str ∨ Red s w.major (.strLit str))
      (expansion : StringExpansion s str expanded) (step : expanded = w.reduced ∨ Red s expanded w.reduced)
      (pub : RecursorRows.Public s ds w) (ctor : RecursorRows.CtorSpine w) (fire : RecursorRows.Fire ds w out)
      -- added: certify the recursor telescope, constructor arity and positive family.
      (data : IotaData s ds w) (closed : closedPair e out) : IotaReduction s ds e out

end VLean.CoreSoundness
