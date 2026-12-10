/-
The recursive branch of the public, single-member family rule. This is
the direct, non-nested block path through family.rs at 1c75dc83. It uses
the same staged contexts, sort checks and elimination flags as the
nonrecursive family rule. The structural premises that distinguish the
two paths are the uniformity check and the fold that pairs recursive
fields with induction hypotheses and calls. The recursive opening also
records LocalsAfter on parameters and fields (rule/family.rs:867); the Rust
checks it on both paths, while the nonrecursive certificate leaves it implicit.

The added RecursiveSeparation premise mirrors con-leche's U4 guard
(Kernel/Inductives/Positivity.lean:716–722 and CoreDefs.lean::structUsedLater)
on the walked constructor telescope. It excludes a recursive field from
all later walked domains and the result indices. Erased fields are ordinary
for this test.
The header of Families.lean records where the circuit enforces it.

The proof records ordered terms instead of arrays and fold rows. Ranks,
spans, sealing, publication buses, declaration commitments and axiom-set
bookkeeping are left to the circuit link. The specialized recursive
constructor of the direct rule in inductive.rs and mutual or nested
families are outside this certificate.
-/
import Spec.Rules.Families.Indexed

set_option autoImplicit false
namespace VLean.Core.Families

/-- The selected block member and its family universe instance. -/
def recursiveFamily (b : Block) (m : Member) : Expr :=
  .const m.former.index (universes b.numUniverses b.large.toNat)

/-- Occurrence of an opened local, ignoring its carried annotation. -/
def usesLocal (depth : Nat) : Expr → Bool
  | .fvar d _ => depth == d
  | .app a b | .lam a b | .pi a b => usesLocal depth a || usesLocal depth b
  | .letE t a b => usesLocal depth t || usesLocal depth a || usesLocal depth b
  | .proj _ _ a => usesLocal depth a
  | _ => false

/-- Abstract the selected opened local at a binder position. -/
def abstractLocal (depth index : Nat) : Expr → Expr
  | .fvar d A => if depth == d then .bvar index else .fvar d A
  | .app a b => .app (abstractLocal depth index a) (abstractLocal depth index b)
  | .lam a b => .lam (abstractLocal depth index a) (abstractLocal depth (index+1) b)
  | .pi a b => .pi (abstractLocal depth index a) (abstractLocal depth (index+1) b)
  | .letE t a b => .letE (abstractLocal depth index t) (abstractLocal depth index a) (abstractLocal depth (index+1) b)
  | .proj c i a => .proj c i (abstractLocal depth index a)
  | e => e

/-- Close a walked function field over its actual Pi domains, in order. -/
def closeArguments : List Expr → List Expr → Expr → Expr
  | .fvar d _ :: args, A :: domains, terminal =>
    .pi A (abstractLocal d 0 (closeArguments args domains terminal))
  | [], _, terminal | _, [], terminal => terminal
  | _ :: args, _ :: domains, terminal => closeArguments args domains terminal

/-- U4 on the walked telescope: no later field or result reads a
recursive field. Earlier and later are the list positions i < j. -/
def RecursiveSeparation (fields walked recursiveFields resultIndices : List Expr) : Prop :=
  (∀ (i j : Nat) (depth : Nat) (A D : Expr), fields[i]? = some (.fvar depth A) →
    .fvar depth A ∈ recursiveFields → i < j → walked[j]? = some D → usesLocal depth D = false) ∧
  ∀ (depth : Nat) (A : Expr), .fvar depth A ∈ recursiveFields →
    ∀ index ∈ resultIndices, usesLocal depth index = false

structure RecursiveFieldView (annotations : Nat → Option Nat) (ΓF : Context)
    (b : Block) (m : Member) (params : List Expr) (minDepth : Nat) (domain terminal : Expr)
    (args domains : List Expr) (cursor : Expr) : Prop where
  -- rule/family.rs:1213–1222
  occurs : Occurs domain [recursiveFamily b m] true
  uniform : Uniform domain [recursiveFamily b m] params (universes b.numUniverses b.large.toNat)
  -- rule/family.rs:1223–1241
  order : LocalsAfter args minDepth
  opens : Opens annotations ΓF false 0 domain args domains cursor
  reduces : Reduces ΓF cursor terminal
  independentDomains : ∀ a ∈ domains, Occurs a [recursiveFamily b m] false

-- rule/family.rs:1112–1202. A single fold collects hypotheses and calls
-- in field order. An erased occurrence sets the recursive flag but
-- supplies neither a hypothesis nor a call.
inductive RecursiveFields (annotations : Nat → Option Nat) (ΓF : Context)
    (b : Block) (m : Member) (params : List Expr) (minDepth : Nat)
    (motive recApplied : Expr) : List Expr → List Expr → List Expr → List Expr → List Expr → List Expr → Bool → Prop
  | nil : RecursiveFields annotations ΓF b m params minDepth motive recApplied [] [] [] [] [] [] false
  | plain (fields domains hyps calls walked recursiveFields : List Expr) (x domain : Expr) (wasRecursive : Bool)
      (step : RecursiveFields annotations ΓF b m params minDepth motive recApplied fields domains hyps calls walked recursiveFields wasRecursive)
      (absent : Occurs domain [recursiveFamily b m] false) :
      RecursiveFields annotations ΓF b m params minDepth motive recApplied
        (fields ++ [x]) (domains ++ [domain]) hyps calls (walked ++ [domain]) recursiveFields wasRecursive
  | erased (fields domains hyps calls walked recursiveFields args argumentDomains : List Expr) (x domain terminal cursor : Expr) (wasRecursive : Bool)
      (step : RecursiveFields annotations ΓF b m params minDepth motive recApplied fields domains hyps calls walked recursiveFields wasRecursive)
      (view : RecursiveFieldView annotations ΓF b m params minDepth domain terminal args argumentDomains cursor)
      (absent : Occurs terminal [recursiveFamily b m] false) :
      RecursiveFields annotations ΓF b m params minDepth motive recApplied
        (fields ++ [x]) (domains ++ [domain]) hyps calls (walked ++ [closeArguments args argumentDomains terminal]) recursiveFields true
  -- rule/family.rs:1244–1300. The target has the same parameters.
  | recursive (fields domains hyps calls walked recursiveFields args argumentDomains indices : List Expr)
      (x domain terminal cursor hypType call : Expr) (hypDepth : Nat) (wasRecursive : Bool)
      (step : RecursiveFields annotations ΓF b m params minDepth motive recApplied fields domains hyps calls walked recursiveFields wasRecursive)
      (view : RecursiveFieldView annotations ΓF b m params minDepth domain terminal args argumentDomains cursor)
      (target : terminal = apps (recursiveFamily b m) (params ++ indices))
      (result : IndApp terminal [recursiveFamily b m] 0 (universes b.numUniverses b.large.toNat) params m.numIndices)
      (hyp : ClosePi Abs (.app (apps motive indices) (apps x args)) args hypType)
      (recur : CloseLam Abs (.app (apps recApplied indices) (apps x args)) args call) :
      RecursiveFields annotations ΓF b m params minDepth motive recApplied
        (fields ++ [x]) (domains ++ [domain]) (hyps ++ [.fvar hypDepth hypType]) (calls ++ [call])
        (walked ++ [closeArguments args argumentDomains terminal]) (recursiveFields ++ [x]) true

structure RecursiveConstructorOpening (annotations : Nat → Option Nat) (ΓF : Context)
    (b : Block) (m : Member) (c : Constructor) (params fields prefixVars paramDomains domains resultIndices : List Expr)
    (shifted : Expr) : Prop where
  -- rule/family.rs:843–852
  shift : LInst c.type (universes b.numUniverses b.large.toNat) shifted
  -- rule/family.rs:864–901, rule.rs:546–572
  telescope : Opens annotations ΓF true params.length shifted (params ++ fields) (paramDomains ++ domains)
    (apps (recursiveFamily b m) (params ++ resultIndices))
  paramCount : paramDomains.length = params.length
  fieldCount : fields.length = c.numFields
  indexCount : resultIndices.length = m.numIndices
  -- rule/family.rs:867,1055–1056
  order : LocalsAfter (params ++ fields) 0
  fieldOrder : LocalsAfter fields (arrayFvb prefixVars)
  -- rule.rs:934–945,546–572
  independentParams : ∀ a ∈ paramDomains, Occurs a [recursiveFamily b m] false
  independentIndices : ∀ a ∈ resultIndices, Occurs a [recursiveFamily b m] false

structure RecursiveMinor (fields prefixVars resultIndices hyps calls : List Expr)
    (motive minor ctorApp : Expr) (minorDepth : Nat) (minorType rhs : Expr) : Prop where
  -- rule/family.rs:1052–1054,1067–1089
  localExpr : minor = .fvar minorDepth minorType
  orderedHyps : LocalsAfter hyps (max (arrayFvb fields) (arrayFvb prefixVars))
  typeShape : ClosePi Abs (.app (apps motive resultIndices) ctorApp) (fields ++ hyps) minorType
  -- rule/family.rs:1103–1109
  equationBody : CloseLam Abs (apps (apps minor fields) calls) (prefixVars ++ fields) rhs

structure RecursiveConstructor (annotations : Nat → Option Nat) (ΓF ΓR : Context)
    (b : Block) (m : Member) (c : Constructor) (params prefixVars : List Expr)
    (motive minor : Expr) (blockLevel : Level) (erasable recursive : Bool) : Prop where
  -- rule/family.rs:842
  formed : ∃ u, HasSort ΓF c.type u
  shape : ∃ (shifted : Expr) (fields paramDomains domains resultIndices hyps calls walked recursiveFields : List Expr)
      (minorDepth : Nat) (minorType : Expr) (sorts : List Level),
    let ctorApp := apps (.const c.index (universes b.numUniverses b.large.toNat)) (params ++ fields)
    let arity := b.numUniverses+b.large.toNat
    let recHead := Expr.const m.recursor.index (universes arity 0)
    RecursiveConstructorOpening annotations ΓF b m c params fields prefixVars paramDomains domains resultIndices shifted ∧
    IndexedFieldSorts ΓF fields domains resultIndices blockLevel sorts erasable ∧
    RecursiveFields annotations ΓF b m params (max (arrayFvb fields) (arrayFvb prefixVars))
      motive (apps recHead prefixVars) fields domains hyps calls walked recursiveFields recursive ∧
    -- added: con-leche's U4 guard on the walked constructor telescope.
    -- The existing block-absence checks and typing of honest walked forms imply this condition.
    -- rule/family.rs:1070–1071,1112–1201 (LocalsArrayAbsent, rule/separation.rs).
    RecursiveSeparation fields walked recursiveFields resultIndices ∧
    RecursiveMinor fields prefixVars resultIndices hyps calls motive minor ctorApp minorDepth minorType c.rhs ∧
    IndexedEquation ΓR arity prefixVars fields resultIndices recHead ctorApp c.rhs

structure RecursiveMember (roles : Roles) (annotations : Nat → Option Nat) (before : Context)
    (b : Block) (m : Member) : Prop where
  single : b.members = [m]
  -- rule/family.rs:559,688,935–936
  recursive : b.recursive = true
  -- rule/family.rs:21–42
  formed : ∃ u, HasSort before m.former.type u
  independent : Occurs m.former.type [recursiveFamily b m] false
  shape : ∃ (result blockLevel : Level) (params indices paramDomains indexDomains minors : List Expr)
      (motiveDepth majorDepth : Nat) (shifted terminal motiveType : Expr) (erasure recursion : List Bool),
    let majorType := apps (recursiveFamily b m) (params ++ indices)
    let motive := Expr.fvar motiveDepth motiveType
    let prefixVars := params ++ motive :: minors
    let major := Expr.fvar majorDepth majorType
    let ΓF := withTypes before b roles b.formers
    let ΓR := withTypes before b roles b.entries
    IndexedFormerOpening annotations ΓF b m params indices paramDomains indexDomains shifted terminal result blockLevel ∧
    IndexedElimination b m blockLevel erasure ∧
    -- rule/family.rs:546–553,565–576,935–936
    minors.length = m.ctors.length ∧ erasure.length = m.ctors.length ∧ recursion.length = m.ctors.length ∧
    b.recursive = recursion.any id ∧
    (∀ (i : Nat) c x erased rec, m.ctors[i]? = some c → minors[i]? = some x → erasure[i]? = some erased →
      recursion[i]? = some rec → RecursiveConstructor annotations ΓF ΓR b m c params prefixVars motive x blockLevel erased rec) ∧
    IndexedRecursorShape ΓR b m prefixVars indices motive major majorType motiveType

end VLean.Core.Families
