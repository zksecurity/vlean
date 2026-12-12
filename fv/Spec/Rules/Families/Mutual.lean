/-
The public family rule for a non-nested mutual block of two or
more members, recursive or not. Inspected against
crates/vlean-circuit/src/rule/family.rs and rule.rs at
1c75dc83a7f77f1c51035f0cab3f3c6b8bbd29e4.

The single-member relations (IndexedMember, RecursiveMember) are unchanged.
This file adds a separate relation. Compared with the single recursive
relation it changes the following.

* Occurrence, uniformity and target checks range over the whole block,
  `blockHeads b`, in member order (the circuit's `block` array).
* All members share the parameters, the block level and the global
  recursor prefix: parameters, then one motive per member in member order,
  then every constructor minor, member by member in constructor order
  (family_block, rule/family.rs:315–343). Each member's minors therefore
  start after the minors of all earlier members (rule/family.rs:603–609,827–834).
* The first former opens its parameters as fresh binders. Every later
  former shares them: those binders are not stripped, open to the same
  locals and have block-free domains (rule/family.rs:519–540,
  rule.rs:927–954). Each actual domain is definitionally equal to the
  shared local's carried annotation, by equality or an ordinary-grade
  DefEq row (rule.rs:926).
* A recursive field may target any member. Its hypothesis uses that
  member's motive and its call that member's recursor applied to the
  shared prefix (rule/family.rs:1242–1298).
* The model gives every recursor and equation the whole prefix and all
  staged entries. Former checks precede every staged family type
  (rule/family.rs:21–40,483–486). The model makes every former available to
  former openings and constructor premises; it makes every entry available
  to recursor type and equation checks (rule/family.rs:542,634–635,915–916).
* With two or more members, large elimination is exactly a positive block
  level and no recursor has K (rule/family.rs:383–391,616–623).
* The published recursive flag is the OR of every constructor flag of
  every member (rule/family.rs:372–382,392–395,557–560,593–597,686,721).

Added premises carried over from the single recursive rule, enforced by the
same circuit rows that the header of Families.lean lists: the carried
annotation is a type and opened index domains are types (inside Opens and
MutualFormerOpening), and the U4 separation of recursive fields
(RecursiveSeparation in MutualConstructor). The closure of generated
equations belongs to the mutual FamilyStep arm (Families.lean), as in
the existing arms, and is not part of this relation. No other premise
is added.

Ranks, spans, seals, publication buses, name tables, commitments and
axiom-set bookkeeping are omitted, as in the single-member relations.
-/
import Spec.Rules.Families.Recursive

set_option autoImplicit false
namespace VLean.Core.Families

/-- The block's member families, in member order. Rust stores empty universe
instances in its block array; the membership tests compare only the slot indices. -/
def blockHeads (b : Block) : List Expr := b.members.map (recursiveFamily b)

/-- The recursor head of a member, at the recursor's universe parameters. -/
def recursorHead (b : Block) (m : Member) : Expr :=
  .const m.recursor.index (universes (b.numUniverses+b.large.toNat) 0)

/-- Chosen syntax of one constructor. -/
structure MutualConstructorLayout where
  shifted : Expr
  fields : List Expr
  paramDomains : List Expr
  domains : List Expr
  resultIndices : List Expr
  sorts : List Level
  erasable : Bool
  hyps : List Expr
  calls : List Expr
  walked : List Expr
  recursiveFields : List Expr
  recursive : Bool
  minorDepth : Nat
  minorType : Expr

/-- Chosen syntax of one member's former and recursor. -/
structure MutualMemberLayout where
  shifted : Expr
  indices : List Expr
  paramDomains : List Expr
  indexDomains : List Expr
  terminal : Expr
  result : Level
  motiveDepth : Nat
  motiveType : Expr
  majorDepth : Nat
  ctors : List MutualConstructorLayout

/-- Chosen syntax of the block: shared parameters, block level, members in order. -/
structure MutualLayout where
  params : List Expr
  blockLevel : Level
  members : List MutualMemberLayout

def MutualConstructorLayout.minor (cl : MutualConstructorLayout) : Expr :=
  .fvar cl.minorDepth cl.minorType

def MutualMemberLayout.motive (ml : MutualMemberLayout) : Expr :=
  .fvar ml.motiveDepth ml.motiveType

def MutualLayout.motives (L : MutualLayout) : List Expr :=
  L.members.map (·.motive)

def MutualLayout.minors (L : MutualLayout) : List Expr :=
  L.members.flatMap fun ml => ml.ctors.map (·.minor)

def MutualLayout.prefixVars (L : MutualLayout) : List Expr :=
  L.params ++ L.motives ++ L.minors

structure MutualFieldView (annotations : Nat → Option Nat) (ΓF : Context)
    (b : Block) (params : List Expr) (minDepth : Nat) (domain terminal : Expr)
    (args domains : List Expr) (cursor : Expr) : Prop where
  -- rule/family.rs:1211–1220
  occurs : Occurs domain (blockHeads b) true
  uniform : Uniform domain (blockHeads b) params (universes b.numUniverses b.large.toNat)
  -- rule/family.rs:1221–1239
  order : LocalsAfter args minDepth
  opens : Opens annotations ΓF false 0 domain args domains cursor
  reduces : Reduces ΓF cursor terminal
  independentDomains : ∀ a ∈ domains, Occurs a (blockHeads b) false

-- rule/family.rs:1110–1200. One fold collects hypotheses and calls in field
-- order. An erased occurrence sets the recursive flag but supplies neither
-- a hypothesis nor a call.
inductive MutualFields (annotations : Nat → Option Nat) (ΓF : Context)
    (b : Block) (params prefixVars motives : List Expr) (minDepth : Nat) :
    List Expr → List Expr → List Expr → List Expr → List Expr → List Expr → Bool → Prop
  -- rule/family.rs:1118–1129
  | nil : MutualFields annotations ΓF b params prefixVars motives minDepth [] [] [] [] [] [] false
  -- rule/family.rs:1161–1164
  | plain (fields domains hyps calls walked recursiveFields : List Expr) (x domain : Expr) (wasRecursive : Bool)
      (step : MutualFields annotations ΓF b params prefixVars motives minDepth fields domains hyps calls walked recursiveFields wasRecursive)
      (absent : Occurs domain (blockHeads b) false) :
      MutualFields annotations ΓF b params prefixVars motives minDepth
        (fields ++ [x]) (domains ++ [domain]) hyps calls (walked ++ [domain]) recursiveFields wasRecursive
  -- rule/family.rs:1165–1169
  | erased (fields domains hyps calls walked recursiveFields args argumentDomains : List Expr)
      (x domain terminal cursor : Expr) (wasRecursive : Bool)
      (step : MutualFields annotations ΓF b params prefixVars motives minDepth fields domains hyps calls walked recursiveFields wasRecursive)
      (view : MutualFieldView annotations ΓF b params minDepth domain terminal args argumentDomains cursor)
      (absent : Occurs terminal (blockHeads b) false) :
      MutualFields annotations ΓF b params prefixVars motives minDepth
        (fields ++ [x]) (domains ++ [domain]) hyps calls
        (walked ++ [closeArguments args argumentDomains terminal]) recursiveFields true
  -- rule/family.rs:1170–1179,1242–1298. The target is any member, at the
  -- shared parameters. Its motive and recursor are looked up by position.
  | recursive (fields domains hyps calls walked recursiveFields args argumentDomains indices : List Expr)
      (x domain terminal cursor hypType call : Expr) (hypDepth : Nat) (wasRecursive : Bool)
      (t : Nat) (target : Member) (motive : Expr)
      (step : MutualFields annotations ΓF b params prefixVars motives minDepth fields domains hyps calls walked recursiveFields wasRecursive)
      (view : MutualFieldView annotations ΓF b params minDepth domain terminal args argumentDomains cursor)
      (member : b.members[t]? = some target)
      (motiveAt : motives[t]? = some motive)
      (shape : terminal = apps (recursiveFamily b target) (params ++ indices))
      (result : IndApp terminal (blockHeads b) t (universes b.numUniverses b.large.toNat) params target.numIndices)
      (hyp : ClosePi Abs (.app (apps motive indices) (apps x args)) args hypType)
      (recur : CloseLam Abs (.app (apps (apps (recursorHead b target) prefixVars) indices) (apps x args)) args call) :
      MutualFields annotations ΓF b params prefixVars motives minDepth
        (fields ++ [x]) (domains ++ [domain]) (hyps ++ [.fvar hypDepth hypType]) (calls ++ [call])
        (walked ++ [closeArguments args argumentDomains terminal]) (recursiveFields ++ [x]) true

structure MutualConstructorOpening (annotations : Nat → Option Nat) (ΓF : Context)
    (b : Block) (m : Member) (c : Constructor) (params prefixVars : List Expr)
    (cl : MutualConstructorLayout) : Prop where
  -- rule/family.rs:841–850
  shift : LInst c.type (universes b.numUniverses b.large.toNat) cl.shifted
  -- rule/family.rs:851–887, rule.rs:927–954. The result is the
  -- constructor's own member at the shared parameters (rule/family.rs:889–899).
  telescope : Opens annotations ΓF true params.length cl.shifted (params ++ cl.fields)
    (cl.paramDomains ++ cl.domains) (apps (recursiveFamily b m) (params ++ cl.resultIndices))
  paramCount : cl.paramDomains.length = params.length
  fieldCount : cl.fields.length = c.numFields
  -- rule/family.rs:889–899, rule.rs:552–578
  indexCount : cl.resultIndices.length = m.numIndices
  -- rule/family.rs:865,1053–1054
  order : LocalsAfter (params ++ cl.fields) 0
  fieldOrder : LocalsAfter cl.fields (arrayFvb prefixVars)
  -- rule.rs:951 (shared binders), rule.rs:556–561 (index arguments)
  independentParams : ∀ a ∈ cl.paramDomains, Occurs a (blockHeads b) false
  independentIndices : ∀ a ∈ cl.resultIndices, Occurs a (blockHeads b) false

structure MutualConstructor (annotations : Nat → Option Nat) (ΓF ΓR : Context)
    (b : Block) (L : MutualLayout) (m : Member) (motive : Expr) (c : Constructor)
    (cl : MutualConstructorLayout) : Prop where
  -- rule/family.rs:840
  formed : ∃ u, HasSort ΓF c.type u
  opening : MutualConstructorOpening annotations ΓF b m c L.params L.prefixVars cl
  -- rule/family.rs:900–912,185–242
  sorts : IndexedFieldSorts ΓF cl.fields cl.domains cl.resultIndices L.blockLevel cl.sorts cl.erasable
  -- rule/family.rs:1085–1100,1110–1298
  fold : MutualFields annotations ΓF b L.params L.prefixVars L.motives
    (max (arrayFvb cl.fields) (arrayFvb L.prefixVars))
    cl.fields cl.domains cl.hyps cl.calls cl.walked cl.recursiveFields cl.recursive
  -- added: con-leche's U4 guard on the walked constructor telescope.
  -- The existing block-absence checks and typing of honest walked forms imply this condition.
  -- rule/family.rs:1068–1069,1110–1199 (LocalsArrayAbsent, rule/separation.rs).
  separation : RecursiveSeparation cl.fields cl.walked cl.recursiveFields cl.resultIndices
  -- rule/family.rs:827–834,1050–1107. The minor is at the member's offset
  -- in the flattened minors; the motive is the member's own.
  minor : RecursiveMinor cl.fields L.prefixVars cl.resultIndices cl.hyps cl.calls motive cl.minor
    (apps (.const c.index (universes b.numUniverses b.large.toNat)) (L.params ++ cl.fields))
    cl.minorDepth cl.minorType c.rhs
  -- rule/family.rs:915–931, rule/inductive.rs:150–189
  equation : IndexedEquation ΓR (b.numUniverses+b.large.toNat) L.prefixVars cl.fields cl.resultIndices
    (recursorHead b m) (apps (.const c.index (universes b.numUniverses b.large.toNat)) (L.params ++ cl.fields)) c.rhs

structure MutualFormerOpening (annotations : Nat → Option Nat) (ΓF : Context)
    (b : Block) (i : Nat) (m : Member) (params : List Expr) (blockLevel : Level)
    (ml : MutualMemberLayout) : Prop where
  -- rule/family.rs:330,501–502 (binder counts)
  paramCount : params.length = b.numParams
  indexCount : ml.indices.length = m.numIndices
  -- Model-only split. Rust's former opening has one domains array over
  -- params ++ indices (rule/family.rs:517,537), with one domain per opened
  -- local (rule.rs:955–963), and no separate parameter-domain array.
  -- paramDomains is its first params.length entries; params has the
  -- block's count (rule/family.rs:501). The shared gate passes no shared
  -- parameters for the first member and the block's parameters for every
  -- later one (rule/family.rs:523–525).
  paramDomainCount : ml.paramDomains.length = params.length
  shift : LInst m.former.type (universes b.numUniverses b.large.toNat) ml.shifted
  -- rule/family.rs:516–540, rule.rs:927–954. The first member opens fresh
  -- parameters; every later member shares them.
  telescope : Opens annotations ΓF false (if i = 0 then 0 else params.length) ml.shifted
    (params ++ ml.indices) (ml.paramDomains ++ ml.indexDomains) ml.terminal
  -- rule.rs:951: a shared binder's domain is block-free.
  sharedIndependent : i ≠ 0 → ∀ a ∈ ml.paramDomains, Occurs a (blockHeads b) false
  -- added: the kernel checks the former's type, so each opened index domain is a type.
  -- rule.rs:929–936 checks these sorts in the former's telescope (index_start, rule/family.rs:535).
  indexDomainSorts : ∀ a ∈ ml.indexDomains, ∃ u, HasSort ΓF a u
  -- rule/family.rs:541
  resultSort : Reduces ΓF ml.terminal (.sort ml.result)
  -- rule/family.rs:510–516
  sameLevel : BlockLevel ml.result blockLevel

structure MutualMemberCheck (annotations : Nat → Option Nat) (ΓF ΓR : Context)
    (b : Block) (L : MutualLayout) (i : Nat) (m : Member) (ml : MutualMemberLayout) : Prop where
  former : MutualFormerOpening annotations ΓF b i m L.params L.blockLevel ml
  -- rule/family.rs:544–551,563–574
  ctorCount : ml.ctors.length = m.ctors.length
  ctors : ∀ (j : Nat) c cl, m.ctors[j]? = some c → ml.ctors[j]? = some cl →
    MutualConstructor annotations ΓF ΓR b L m ml.motive c cl
  -- rule/family.rs:482,625–635,744–806. The motive is the member's entry in
  -- the shared motives; the prefix is the whole block's.
  recursor : IndexedRecursorShape ΓR b m L.prefixVars ml.indices ml.motive
    (.fvar ml.majorDepth (apps (recursiveFamily b m) (L.params ++ ml.indices)))
    (apps (recursiveFamily b m) (L.params ++ ml.indices)) ml.motiveType
  -- rule/family.rs:616–623: K needs a single member.
  notK : m.isK = false

structure MutualFamily (roles : Roles) (annotations : Nat → Option Nat) (before : Context)
    (b : Block) (L : MutualLayout) : Prop where
  -- rule/family.rs:325 (a nonempty block); one member is the single-member rule.
  several : 2 ≤ b.members.length
  -- rule/family.rs:21–40
  formed : ∀ m ∈ b.members, ∃ u, HasSort before m.former.type u
  independent : ∀ m ∈ b.members, Occurs m.former.type (blockHeads b) false
  -- rule/family.rs:326–329,482 (one motive and one recursor per member)
  memberCount : L.members.length = b.members.length
  members : ∀ (i : Nat) m ml, b.members[i]? = some m → L.members[i]? = some ml →
    MutualMemberCheck annotations (withTypes before b roles b.formers)
      (withTypes before b roles b.entries) b L i m ml
  -- rule/family.rs:557–560,593–597,686,721
  recursive : b.recursive = L.members.any fun ml => ml.ctors.any (·.recursive)
  -- rule/family.rs:383–391: with two members subsingleton elimination is off.
  large : b.large = positive L.blockLevel

end VLean.Core.Families
