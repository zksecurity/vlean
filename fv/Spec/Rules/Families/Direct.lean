/-
The empty and nonrecursive direct family certificates, from
rule/inductive.rs:11–46,105–109,112–189,192–270,272–304,391–729 at
1c75dc83a7f77f1c51035f0cab3f3c6b8bbd29e4. Unlike the public family rule,
these rules read a literal sort and a fixed, unindexed recursor shape.
They do not ask for a typing judgment on the former or constructor type.
The one-field rule checks the unshifted domain before staging any
of the block's types. The caller passes the context with the block's
fixed columns (withColumns). Recursor type and equation checks can read
the block's staged types.

The lists stand for the ordered constructors, minor domains and equations.
The direct empty-axiom-set check on field domains, name-table lookups,
spans, ranks, interface sealing and commitment chains belong to the
circuit link. The direct recursive constructor is stated in Families.RecursiveDirect.
-/
import Spec.Rules.Families.Indexed

set_option autoImplicit false
namespace VLean.Core.Families

/-- The direct motive and final major binders (rule/inductive.rs:192–236). -/
def directMajor (b : Block) (m : Member) : Expr :=
  .const m.former.index (universes b.numUniverses b.large.toNat)

def directMotive (b : Block) (m : Member) : Expr :=
  .pi (directMajor b m) (.sort (if b.large then .param 0 else .zero))

def directResult (b : Block) (m : Member) : Expr :=
  .pi (directMajor b m) (.app (.bvar (m.ctors.length + 1)) (.bvar 0))

structure EmptyMember (roles : Roles) (before : Context) (b : Block) (m : Member) : Prop where
  -- rule/inductive.rs:11–46,192–236
  single : b.members = [m]
  noParams : b.numParams = 0
  noIndices : m.numIndices = 0
  noConstructors : m.ctors = []
  nonrecursive : b.recursive = false
  large : b.large = true
  noK : m.isK = false
  formerSort : ∃ l, m.former.type = .sort l
  shape : m.recursor.type = .pi (directMotive b m) (directResult b m)
  formed : let ΓR := withTypes before b roles b.entries
    ∃ l, Check ΓR.1 ΓR.2 m.recursor.type (.sort l)

inductive DirectField (ann : Nat → Option Nat) (Γ : Context) (b : Block) (m : Member) (c : Constructor)
    (result : Level) : Option Expr → Prop
  -- rule/inductive.rs:536–545
  | nullary (count : c.numFields = 0)
      (shape : c.type = .const m.former.index (universes b.numUniverses 0)) :
      DirectField ann Γ b m c result none
  -- rule/inductive.rs:272–304,531–554,631–633
  | field (domain shifted : Expr) (count : c.numFields = 1)
      (shape : c.type = .pi domain (.const m.former.index (universes b.numUniverses 0)))
      (closed : Closed b.numUniverses domain)
      (independent : Occurs domain [.const m.former.index []] false)
      (formed : ∃ l, HasSort Γ domain l ∧ Leq l result)
      (bare : Strips ann domain domain)
      (positive : Pos result)
      (shift : LInst domain (universes b.numUniverses b.large.toNat) shifted) :
      DirectField ann Γ b m c result (some shifted)

def directMinor (entry : Expr) (ordinal : Nat) : Option Expr → Expr
  | none => .app (.bvar ordinal) entry
  | some A => .pi A (.app (.bvar (ordinal+1)) (.app entry (.bvar 0)))

def directMinorBody (numCtors ordinal : Nat) : Option Expr → Expr
  | none => .bvar (numCtors-1-ordinal)
  | some A => .lam A (.app (.bvar (numCtors-ordinal)) (.bvar 0))

-- rule/inductive.rs:391–445,464–511 and 631–633. The typed field form
-- requires Pos l, so it cannot occur in the Zero branch.
def DirectElimination (b : Block) (m : Member) (l : Level) : Prop :=
  (Pos l ∧ b.large = true ∧ m.isK = false) ∨
    (Zero l ∧ b.large = (m.ctors.length == 1) ∧ m.isK = b.large)

structure DirectRecursorShape (ΓR : Context) (b : Block) (m : Member)
    (minorTypes : List Expr) : Prop where
  -- rule/inductive.rs:414,507,578
  minorCount : minorTypes.length = m.ctors.length
  -- rule/inductive.rs:192–236,411–422,577–603,636–643
  typeShape : m.recursor.type = .pi (directMotive b m)
    (minorTypes.foldr Expr.pi (directResult b m))
  -- rule/inductive.rs:105–109,405. Staged types are available.
  formed : ∃ u, Check ΓR.1 ΓR.2 m.recursor.type (.sort u)

-- rule/inductive.rs:112–189. Each equation uses its own opening.
structure DirectEquation (ΓR : Context) (b : Block) (m : Member)
    (c : Constructor) (prefixVars fields : List Expr) (openedRhs : Expr) : Prop where
  -- rule/inductive.rs:117–123,709–718
  prefixCount : prefixVars.length = m.ctors.length + 1
  fieldCount : fields.length = c.numFields
  -- rule/inductive.rs:124–129
  localOrder : LocalsAfter (prefixVars ++ fields) 0
  bodyShape : CloseLam Abs openedRhs (prefixVars ++ fields) c.rhs
  -- rule/inductive.rs:130–142,150–189
  check : let arity := b.numUniverses+b.large.toNat
    IndexedEquation ΓR arity prefixVars fields [] (.const m.recursor.index (universes arity 0))
      (apps (.const c.index (universes b.numUniverses b.large.toNat)) fields) c.rhs

structure DirectConstructor (ann : Nat → Option Nat) (before ΓR : Context)
    (b : Block) (m : Member) (l : Level) (j : Nat) (c : Constructor) (minor : Expr) : Prop where
  shape : ∃ field,
    -- rule/inductive.rs:523–554
    DirectField ann before b m c l field ∧
    -- rule/inductive.rs:577–604
    minor = directMinor (.const c.index (universes b.numUniverses b.large.toNat)) j field ∧
    -- rule/inductive.rs:606–625
    LamPrefix m.recursor.type c.rhs (m.ctors.length + 1) (directMinorBody m.ctors.length j field)
  equation : ∃ prefixVars fields openedRhs, DirectEquation ΓR b m c prefixVars fields openedRhs

structure DirectMember (roles : Roles) (annotations : Nat → Option Nat) (before : Context)
    (b : Block) (m : Member) : Prop where
  -- rule/inductive.rs:238–270,391–462
  single : b.members = [m]
  noParams : b.numParams = 0
  noIndices : m.numIndices = 0
  nonrecursive : b.recursive = false
  nonempty : 0 < m.ctors.length
  shape : ∃ (l : Level) (minorTypes : List Expr),
    -- rule/inductive.rs:200,406–407
    m.former.type = .sort l ∧ DirectElimination b m l ∧
    let ΓR := withTypes before b roles b.entries
    DirectRecursorShape ΓR b m minorTypes ∧
    -- rule/inductive.rs:464–511. The list stands for the direct-step chain.
    ∀ j c minor, m.ctors[j]? = some c → minorTypes[j]? = some minor →
      DirectConstructor annotations before ΓR b m l j c minor

end VLean.Core.Families
