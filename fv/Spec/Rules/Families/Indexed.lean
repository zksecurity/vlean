/-
The single-member family rule with any number of indices, inspected against the Rust
rules cited below at 1c75dc83a7f77f1c51035f0cab3f3c6b8bbd29e4. The
nonrecursive arm has no induction hypotheses or recursive calls. A field
is erasable when its sort is zero or the field itself is a result index.

The term judgments use the same staged contexts as the public family rule.
The ordered lists replace fold and array observations. Slot ranks, spans,
seals, publication buses, name tables, commitments and axiom-set
bookkeeping belong to the circuit link and are omitted here.
-/
import Spec.Rules.Families.Opening

set_option autoImplicit false
namespace VLean.Core.Families
open VLean.Core

structure IndexedConstructorOpening (annotations : Nat → Option Nat) (ΓF : Context)
    (b : Block) (m : Member) (c : Constructor) (params fields prefixVars paramDomains domains resultIndices : List Expr)
    (shifted : Expr) : Prop where
  -- rule/family.rs:843–852
  shift : LInst c.type (universes b.numUniverses b.large.toNat) shifted
  -- rule/family.rs:864–901, rule.rs:546–572
  telescope : Opens annotations ΓF true params.length shifted (params ++ fields) (paramDomains ++ domains)
    (apps (.const m.former.index (universes b.numUniverses b.large.toNat)) (params ++ resultIndices))
  paramCount : paramDomains.length = params.length
  fieldCount : fields.length = c.numFields
  indexCount : resultIndices.length = m.numIndices
  -- rule/family.rs:1055–1056
  fieldOrder : LocalsAfter fields (arrayFvb prefixVars)
  -- rule.rs:934–945 (shared parameters), rule/family.rs:1163–1166 (plain fields)
  independentDomains : ∀ a ∈ paramDomains ++ domains, Occurs a [.const m.former.index []] false
  -- rule.rs:546–572
  independentIndices : ∀ a ∈ resultIndices, Occurs a [.const m.former.index []] false

structure IndexedFieldSorts (ΓF : Context) (fields domains resultIndices : List Expr)
    (blockLevel : Level) (sorts : List Level) (erasable : Bool) : Prop where
  -- rule/family.rs:195–233
  count : domains.length = sorts.length
  formed : ∀ (i : Nat) a l, domains[i]? = some a → sorts[i]? = some l →
    HasSort ΓF a l ∧ (Zero blockLevel ∨ Leq l blockLevel)
  -- rule/family.rs:235–241
  visible : erasable = true ↔ ∀ (i : Nat) x l, fields[i]? = some x → sorts[i]? = some l →
    l.isZero = true ∨ x ∈ resultIndices

structure IndexedMinor (fields prefixVars resultIndices : List Expr)
    (motive minor ctorApp : Expr) (minorDepth : Nat) (minorType rhs : Expr) : Prop where
  -- rule/family.rs:1052–1054,1067–1085
  localExpr : minor = .fvar minorDepth minorType
  typeShape : ClosePi Abs (.app (apps motive resultIndices) ctorApp) fields minorType
  -- rule/family.rs:1103–1109
  equationBody : CloseLam Abs (apps minor fields) (prefixVars ++ fields) rhs

structure IndexedEquation (ΓR : Context) (arity : Nat) (prefixVars fields resultIndices : List Expr)
    (recHead ctorApp rhs : Expr) : Prop where
  -- rule/inductive.rs:153–189
  check : ∃ shiftedRhs tail reduct actual expected,
    LInstS rhs (universes arity 0) shiftedRhs ∧
    LamTail shiftedRhs (prefixVars ++ fields).length tail ∧ Inst tail (prefixVars ++ fields).reverse 0 reduct ∧
    Infer ΓR.1 ΓR.2 (.app (apps recHead (prefixVars ++ resultIndices)) ctorApp) expected ∧
    Infer ΓR.1 ΓR.2 reduct actual ∧ Converts ΓR actual expected

structure IndexedConstructor (annotations : Nat → Option Nat) (ΓF ΓR : Context)
    (b : Block) (m : Member) (c : Constructor) (params prefixVars : List Expr)
    (motive minor : Expr) (blockLevel : Level) (erasable : Bool) : Prop where
  -- rule/family.rs:842
  formed : ∃ u, HasSort ΓF c.type u
  shape : ∃ (shifted : Expr) (fields paramDomains domains resultIndices : List Expr)
      (minorDepth : Nat) (minorType : Expr) (sorts : List Level),
    let ctorApp := apps (.const c.index (universes b.numUniverses b.large.toNat)) (params ++ fields)
    let arity := b.numUniverses+b.large.toNat
    let recHead := Expr.const m.recursor.index (universes arity 0)
    IndexedConstructorOpening annotations ΓF b m c params fields prefixVars paramDomains domains resultIndices shifted ∧
    IndexedFieldSorts ΓF fields domains resultIndices blockLevel sorts erasable ∧
    IndexedMinor fields prefixVars resultIndices motive minor ctorApp minorDepth minorType c.rhs ∧
    IndexedEquation ΓR arity prefixVars fields resultIndices recHead ctorApp c.rhs

structure IndexedFormerOpening (annotations : Nat → Option Nat) (ΓF : Context)
    (b : Block) (m : Member) (params indices paramDomains indexDomains : List Expr)
    (shifted terminal : Expr) (result blockLevel : Level) : Prop where
  -- rule/family.rs:332,503–504 (binder counts)
  paramCount : params.length = b.numParams
  indexCount : indices.length = m.numIndices
  -- rule/family.rs:519–544
  paramDomainCount : paramDomains.length = params.length
  shift : LInst m.former.type (universes b.numUniverses b.large.toNat) shifted
  telescope : Opens annotations ΓF false 0 shifted (params ++ indices) (paramDomains ++ indexDomains) terminal
  -- added: the kernel checks the former's type, so each opened index domain is a type.
  -- rule.rs:923–930 checks these sorts in the former's telescope (index_start, rule/family.rs:537).
  indexDomainSorts : ∀ a ∈ indexDomains, ∃ u, HasSort ΓF a u
  resultSort : Reduces ΓF terminal (.sort result)
  -- rule/family.rs:512–518
  sameLevel : BlockLevel result blockLevel

structure IndexedElimination (b : Block) (m : Member) (blockLevel : Level)
    (erasure : List Bool) : Prop where
  -- rule/family.rs:385–393
  large : b.large = (positive blockLevel || m.ctors.isEmpty || (m.ctors.length == 1 && erasure.all id))
  -- rule/family.rs:618–625
  isK : m.isK = (blockLevel.isZero && m.ctors.length == 1 && m.ctors.all (fun c => c.numFields == 0))

structure IndexedRecursorShape (ΓR : Context) (b : Block) (m : Member)
    (prefixVars indices : List Expr) (motive major majorType motiveType : Expr) : Prop where
  -- rule/family.rs:337,343,520,755–764
  localOrder : LocalsAfter (prefixVars ++ indices ++ [major]) 0
  -- rule/family.rs:765–782
  motiveShape : ClosePi Abs (.pi majorType (.sort (if b.large then .param 0 else .zero))) indices motiveType
  -- rule/family.rs:784–803
  typeShape : ClosePi Abs (.app (apps motive indices) major) (prefixVars ++ indices ++ [major]) m.recursor.type
  -- rule/family.rs:636, rule/inductive.rs:105–109
  formed : ∃ u, Check ΓR.1 ΓR.2 m.recursor.type (.sort u)

structure IndexedMember (roles : Roles) (annotations : Nat → Option Nat) (before : Context)
    (b : Block) (m : Member) : Prop where
  single : b.members = [m]
  -- rule/family.rs:559,688,1163–1166
  nonrecursive : b.recursive = false
  -- rule/family.rs:21–42
  formed : ∃ u, HasSort before m.former.type u
  independent : Occurs m.former.type [.const m.former.index []] false
  shape : ∃ (result blockLevel : Level) (params indices paramDomains indexDomains minors : List Expr)
      (motiveDepth majorDepth : Nat) (shifted terminal motiveType : Expr) (erasure : List Bool),
    let majorType := apps (.const m.former.index (universes b.numUniverses b.large.toNat)) (params ++ indices)
    let motive := Expr.fvar motiveDepth motiveType
    let prefixVars := params ++ motive :: minors
    let major := Expr.fvar majorDepth majorType
    let ΓF := withTypes before b roles b.formers
    let ΓR := withTypes before b roles b.entries
    IndexedFormerOpening annotations ΓF b m params indices paramDomains indexDomains shifted terminal result blockLevel ∧
    IndexedElimination b m blockLevel erasure ∧
    -- rule/family.rs:546–553,565–576
    minors.length = m.ctors.length ∧ erasure.length = m.ctors.length ∧
    (∀ (i : Nat) c x flag, m.ctors[i]? = some c → minors[i]? = some x → erasure[i]? = some flag →
      IndexedConstructor annotations ΓF ΓR b m c params prefixVars motive x blockLevel flag) ∧
    IndexedRecursorShape ΓR b m prefixVars indices motive major majorType motiveType

end VLean.Core.Families
