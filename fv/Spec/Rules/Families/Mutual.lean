/-
The public family rule for a non-nested mutual block of two or
more members, recursive or not. Inspected against
crates/vlean-circuit/src/rule/family.rs and rule.rs at
e26f0ca3b57a6b1eca4dfe93311a2ff3303f2845.

The single-member relations (IndexedMember, RecursiveMember) are unchanged.
This file adds a separate relation. Compared with the single recursive
relation it changes the following.

* Occurrence, uniformity and target checks range over the whole block,
  `blockHeads b`, in member order (the circuit's `block` array).
* All members share the parameters, the block level and the global
  recursor prefix: parameters, then one motive per member in member order,
  then every constructor minor, member by member in constructor order
  (family_block, rule/family.rs:317–345). Each member's minors therefore
  start after the minors of all earlier members (rule/family.rs:604–610,828–835).
* The first former opens its parameters as fresh binders. Every later
  former shares them: those binders are not stripped, open to the same
  locals and have block-free domains (rule/family.rs:521–541,
  rule.rs:938–956). Each actual domain is definitionally equal to the
  shared local's carried annotation, by equality or an ordinary-grade
  DefEq row (rule.rs:937).
* A recursive field may target any member. Its hypothesis uses that
  member's motive and its call that member's recursor applied to the
  shared prefix (rule/family.rs:1201–1257).
* The model gives every recursor and equation the whole prefix and all
  staged entries. Former checks precede every staged family type
  (rule/family.rs:21–42,485–488). The model makes every former available to
  former openings and constructor premises; it makes every entry available
  to recursor type and equation checks (rule/family.rs:543,635–636,915–916).
* With two or more members, large elimination is exactly a positive block
  level and no recursor has K (rule/family.rs:385–393,617–624).
* The published recursive flag is the OR of every constructor flag of
  every member (rule/family.rs:374–384,394–397,558–561,594–598,687,722).

Added premises carried over from the single recursive rule, with the same
circuit changes recorded in the header of Families.lean: the carried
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
    (args domains : List Expr) (cursor : Expr) (added : Bool := true) : Prop where
  -- rule/family.rs:1171–1180
  occurs : Occurs domain (blockHeads b) true
  uniform : Uniform domain (blockHeads b) params (universes b.numUniverses b.large.toNat)
  -- rule/family.rs:1181–1198
  order : LocalsAfter args minDepth
  opens : OpensWith annotations ΓF false added 0 domain args domains cursor
  reduces : Reduces ΓF cursor terminal
  independentDomains : ∀ a ∈ domains, Occurs a (blockHeads b) false

-- rule/family.rs:1104–1160. One fold collects hypotheses and calls in field
-- order. An erased occurrence sets the recursive flag but supplies neither
-- a hypothesis nor a call.
inductive MutualFieldsWith (annotations : Nat → Option Nat) (ΓF : Context) (added : Bool)
    (b : Block) (params prefixVars motives : List Expr) (minDepth : Nat) :
    List Expr → List Expr → List Expr → List Expr → List Expr → List Expr → Bool → Prop
  -- rule/family.rs:1111–1116
  | nil : MutualFieldsWith annotations ΓF added b params prefixVars motives minDepth [] [] [] [] [] [] false
  -- rule/family.rs:1127–1130
  | plain (fields domains hyps calls walked recursiveFields : List Expr) (x domain : Expr) (wasRecursive : Bool)
      (step : MutualFieldsWith annotations ΓF added b params prefixVars motives minDepth fields domains hyps calls walked recursiveFields wasRecursive)
      (absent : Occurs domain (blockHeads b) false) :
      MutualFieldsWith annotations ΓF added b params prefixVars motives minDepth
        (fields ++ [x]) (domains ++ [domain]) hyps calls (walked ++ [domain]) recursiveFields wasRecursive
  -- rule/family.rs:1131–1135
  | erased (fields domains hyps calls walked recursiveFields args argumentDomains : List Expr)
      (x domain terminal cursor : Expr) (wasRecursive : Bool)
      (step : MutualFieldsWith annotations ΓF added b params prefixVars motives minDepth fields domains hyps calls walked recursiveFields wasRecursive)
      (view : MutualFieldView annotations ΓF b params minDepth domain terminal args argumentDomains cursor added)
      (absent : Occurs terminal (blockHeads b) false) :
      MutualFieldsWith annotations ΓF added b params prefixVars motives minDepth
        (fields ++ [x]) (domains ++ [domain]) hyps calls
        (walked ++ [closeArguments args argumentDomains terminal]) recursiveFields true
  -- rule/family.rs:1136–1145,1201–1257. The target is any member, at the
  -- shared parameters. Its motive and recursor are looked up by position.
  | recursive (fields domains hyps calls walked recursiveFields args argumentDomains indices : List Expr)
      (x domain terminal cursor hypType call : Expr) (hypDepth : Nat) (wasRecursive : Bool)
      (t : Nat) (target : Member) (motive : Expr)
      (step : MutualFieldsWith annotations ΓF added b params prefixVars motives minDepth fields domains hyps calls walked recursiveFields wasRecursive)
      (view : MutualFieldView annotations ΓF b params minDepth domain terminal args argumentDomains cursor added)
      (member : b.members[t]? = some target)
      (motiveAt : motives[t]? = some motive)
      (shape : terminal = apps (recursiveFamily b target) (params ++ indices))
      (result : IndApp terminal (blockHeads b) t (universes b.numUniverses b.large.toNat) params target.numIndices)
      (hyp : ClosePi Abs (.app (apps motive indices) (apps x args)) args hypType)
      (recur : CloseLam Abs (.app (apps (apps (recursorHead b target) prefixVars) indices) (apps x args)) args call) :
      MutualFieldsWith annotations ΓF added b params prefixVars motives minDepth
        (fields ++ [x]) (domains ++ [domain]) (hyps ++ [.fvar hypDepth hypType]) (calls ++ [call])
        (walked ++ [closeArguments args argumentDomains terminal]) (recursiveFields ++ [x]) true

abbrev MutualFields (annotations : Nat → Option Nat) (ΓF : Context)
    (b : Block) (params prefixVars motives : List Expr) (minDepth : Nat) :=
  MutualFieldsWith annotations ΓF true b params prefixVars motives minDepth

structure MutualConstructorOpening (annotations : Nat → Option Nat) (ΓF : Context)
    (b : Block) (m : Member) (c : Constructor) (params prefixVars : List Expr)
    (cl : MutualConstructorLayout) (added : Bool := true) : Prop where
  -- rule/family.rs:842–851
  shift : LInst c.type (universes b.numUniverses b.large.toNat) cl.shifted
  -- rule/family.rs:852–887, rule.rs:938–956. The result is the
  -- constructor's own member at the shared parameters (rule/family.rs:889–899).
  telescope : OpensWith annotations ΓF true added params.length cl.shifted (params ++ cl.fields)
    (cl.paramDomains ++ cl.domains) (apps (recursiveFamily b m) (params ++ cl.resultIndices))
  paramCount : cl.paramDomains.length = params.length
  fieldCount : cl.fields.length = c.numFields
  -- rule/family.rs:889–899, rule.rs:545–571
  indexCount : cl.resultIndices.length = m.numIndices
  -- rule/family.rs:866,1050–1051
  order : LocalsAfter (params ++ cl.fields) 0
  fieldOrder : LocalsAfter cl.fields (arrayFvb prefixVars)
  -- rule.rs:953 (shared binders), rule.rs:549–554 (index arguments)
  independentParams : ∀ a ∈ cl.paramDomains, Occurs a (blockHeads b) false
  independentIndices : ∀ a ∈ cl.resultIndices, Occurs a (blockHeads b) false

structure MutualConstructor (annotations : Nat → Option Nat) (ΓF ΓR : Context)
    (b : Block) (L : MutualLayout) (m : Member) (motive : Expr) (c : Constructor)
    (cl : MutualConstructorLayout) (added : Bool := true) : Prop where
  -- rule/family.rs:841
  formed : ∃ u, HasSort ΓF c.type u
  opening : MutualConstructorOpening annotations ΓF b m c L.params L.prefixVars cl added
  -- rule/family.rs:900–912,187–244
  sorts : IndexedFieldSorts ΓF cl.fields cl.domains cl.resultIndices L.blockLevel cl.sorts cl.erasable
  -- rule/family.rs:1080–1094,1104–1257
  fold : MutualFieldsWith annotations ΓF added b L.params L.prefixVars L.motives
    (max (arrayFvb cl.fields) (arrayFvb L.prefixVars))
    cl.fields cl.domains cl.hyps cl.calls cl.walked cl.recursiveFields cl.recursive
  -- added: con-leche's U4 guard on the walked constructor telescope.
  -- The existing block-absence checks and typing of honest walked forms imply this condition.
  separation : if added then RecursiveSeparation cl.fields cl.walked cl.recursiveFields cl.resultIndices else True
  -- rule/family.rs:828–835,1047–1101. The minor is at the member's offset
  -- in the flattened minors; the motive is the member's own.
  minor : RecursiveMinor cl.fields L.prefixVars cl.resultIndices cl.hyps cl.calls motive cl.minor
    (apps (.const c.index (universes b.numUniverses b.large.toNat)) (L.params ++ cl.fields))
    cl.minorDepth cl.minorType c.rhs
  -- rule/family.rs:915–928, rule/inductive.rs:107–146
  equation : IndexedEquation ΓR (b.numUniverses+b.large.toNat) L.prefixVars cl.fields cl.resultIndices
    (recursorHead b m) (apps (.const c.index (universes b.numUniverses b.large.toNat)) (L.params ++ cl.fields)) c.rhs

structure MutualFormerOpening (annotations : Nat → Option Nat) (ΓF : Context)
    (b : Block) (i : Nat) (m : Member) (params : List Expr) (blockLevel : Level)
    (ml : MutualMemberLayout) (added : Bool := true) : Prop where
  -- rule/family.rs:332,503–504 (binder counts)
  paramCount : params.length = b.numParams
  indexCount : ml.indices.length = m.numIndices
  -- Model-only split. Rust's former opening has one domains array over
  -- params ++ indices (rule/family.rs:519,538), with one domain per opened
  -- local (rule.rs:957–965), and no separate parameter-domain array.
  -- paramDomains is its first params.length entries; params has the
  -- block's count (rule/family.rs:503). The shared gate passes no shared
  -- parameters for the first member and the block's parameters for every
  -- later one (rule/family.rs:525–527).
  paramDomainCount : ml.paramDomains.length = params.length
  shift : LInst m.former.type (universes b.numUniverses b.large.toNat) ml.shifted
  -- rule/family.rs:518–541, rule.rs:938–956. The first member opens fresh
  -- parameters; every later member shares them.
  telescope : OpensWith annotations ΓF false added (if i = 0 then 0 else params.length) ml.shifted
    (params ++ ml.indices) (ml.paramDomains ++ ml.indexDomains) ml.terminal
  -- rule.rs:953: a shared binder's domain is block-free.
  sharedIndependent : i ≠ 0 → ∀ a ∈ ml.paramDomains, Occurs a (blockHeads b) false
  -- added: the kernel checks the former's type, so each opened index domain is a type.
  -- Former-mode telescope rows read Check on the domain and optionally Red to a sort
  -- when the binder position is at least the parameter count.
  indexDomainSorts : if added then ∀ a ∈ ml.indexDomains, ∃ u, HasSort ΓF a u else True
  -- rule/family.rs:542
  resultSort : Reduces ΓF ml.terminal (.sort ml.result)
  -- rule/family.rs:512–518
  sameLevel : BlockLevel ml.result blockLevel

structure MutualMemberCheck (annotations : Nat → Option Nat) (ΓF ΓR : Context)
    (b : Block) (L : MutualLayout) (i : Nat) (m : Member) (ml : MutualMemberLayout) (added : Bool := true) : Prop where
  former : MutualFormerOpening annotations ΓF b i m L.params L.blockLevel ml added
  -- rule/family.rs:545–552,564–575
  ctorCount : ml.ctors.length = m.ctors.length
  ctors : ∀ (j : Nat) c cl, m.ctors[j]? = some c → ml.ctors[j]? = some cl →
    MutualConstructor annotations ΓF ΓR b L m ml.motive c cl added
  -- rule/family.rs:484,626–636,745–803. The motive is the member's entry in
  -- the shared motives; the prefix is the whole block's.
  recursor : IndexedRecursorShape ΓR b m L.prefixVars ml.indices ml.motive
    (.fvar ml.majorDepth (apps (recursiveFamily b m) (L.params ++ ml.indices)))
    (apps (recursiveFamily b m) (L.params ++ ml.indices)) ml.motiveType
  -- rule/family.rs:617–624: K needs a single member.
  notK : m.isK = false

def mutualStage (before : Context) (b : Block) (roles : Roles) (entries : List Entry)
    (privateStage : Bool) : Context :=
  let Γ := withTypes before b roles entries
  if privateStage then
    ({ Γ.1 with slotPrivate := fun i =>
      (b.entries.any fun e => e.constant.index == i) || before.1.slotPrivate i }, Γ.2)
  else Γ

structure MutualFamily (roles : Roles) (annotations : Nat → Option Nat) (before : Context)
    (b : Block) (L : MutualLayout) (added : Bool := true) (privateStage : Bool := false) : Prop where
  -- rule/family.rs:327 (a nonempty block); one member is the single-member rule.
  several : 2 ≤ b.members.length
  -- rule/family.rs:21–42
  formed : ∀ m ∈ b.members, ∃ u, HasSort before m.former.type u
  independent : ∀ m ∈ b.members, Occurs m.former.type (blockHeads b) false
  -- rule/family.rs:328–331,484 (one motive and one recursor per member)
  memberCount : L.members.length = b.members.length
  members : ∀ (i : Nat) m ml, b.members[i]? = some m → L.members[i]? = some ml →
    MutualMemberCheck annotations (mutualStage before b roles b.formers privateStage)
      (mutualStage before b roles b.entries privateStage) b L i m ml added
  -- rule/family.rs:558–561,594–598,687,722
  recursive : b.recursive = L.members.any fun ml => ml.ctors.any (·.recursive)
  -- rule/family.rs:385–393: with two members subsingleton elimination is off.
  large : b.large = positive L.blockLevel

end VLean.Core.Families
