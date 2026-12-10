/-
The family telescope and mutual-family relations with a switch `added` (`typedBinder` for the
telescope) that turns the premises marked `added:` off. Spec states these relations with the premises
always on (`Opens`, `MutualFamily` and its parts). The switched copies serve the proof-side audit of
the private nested pipeline, which checks a compiled mutual block without those premises. With the
switch on they are equivalent to the Spec relations (`Opens.toWith`, `OpensWith.toOpens`).
-/
import Spec.Rules.Families.Mutual

set_option autoImplicit false
namespace VLean.Core.Families
open VLean.Core

inductive OpensWith (annotations : Nat → Option Nat) (Γ : Context) (raw typedBinder : Bool) :
    Nat → Expr → List Expr → List Expr → Expr → Prop
  | nil (t : Expr) (closed : t.lbr = 0) : OpensWith annotations Γ raw typedBinder 0 t [] [] t
  | pi {t A X B body z : Expr} {d shared : Nat} {xs ds : List Expr}
      (head : t = .pi A B ∨ (raw = false ∧ Red Γ.1 Γ.2 t (.pi A B)))
      (stripped : shared = 0 → Strips annotations A X)
      (annotation : Converts Γ A X)
      -- added: the carried binder annotation is itself a type in the current context.
      (typed : if typedBinder then A = X ∨ ∃ u, HasSort Γ X u else True)
      (fresh : t.fvb ≤ d ∧ (Expr.pi A B).fvb ≤ d)
      (variableScope : Core.TermScoped (fun _ => True) (.fvar d X))
      (closed : t.lbr = 0)
      (inst : Inst B [.fvar d X] 0 body) (tail : OpensWith annotations Γ raw typedBinder (shared-1) body xs ds z) :
      OpensWith annotations Γ raw typedBinder shared t (.fvar d X :: xs) (A :: ds) z

structure MutualFieldViewWith (annotations : Nat → Option Nat) (ΓF : Context)
    (b : Block) (params : List Expr) (minDepth : Nat) (domain terminal : Expr)
    (args domains : List Expr) (cursor : Expr) (added : Bool := true) : Prop where
  -- rule/family.rs:1213–1222
  occurs : Occurs domain (blockHeads b) true
  uniform : Uniform domain (blockHeads b) params (universes b.numUniverses b.large.toNat)
  -- rule/family.rs:1223–1241
  order : LocalsAfter args minDepth
  opens : OpensWith annotations ΓF false added 0 domain args domains cursor
  reduces : Reduces ΓF cursor terminal
  independentDomains : ∀ a ∈ domains, Occurs a (blockHeads b) false

-- rule/family.rs:1112–1202. One fold collects hypotheses and calls in field
-- order. An erased occurrence sets the recursive flag but supplies neither
-- a hypothesis nor a call.
inductive MutualFieldsWith (annotations : Nat → Option Nat) (ΓF : Context) (added : Bool)
    (b : Block) (params prefixVars motives : List Expr) (minDepth : Nat) :
    List Expr → List Expr → List Expr → List Expr → List Expr → List Expr → Bool → Prop
  -- rule/family.rs:1120–1131
  | nil : MutualFieldsWith annotations ΓF added b params prefixVars motives minDepth [] [] [] [] [] [] false
  -- rule/family.rs:1163–1166
  | plain (fields domains hyps calls walked recursiveFields : List Expr) (x domain : Expr) (wasRecursive : Bool)
      (step : MutualFieldsWith annotations ΓF added b params prefixVars motives minDepth fields domains hyps calls walked recursiveFields wasRecursive)
      (absent : Occurs domain (blockHeads b) false) :
      MutualFieldsWith annotations ΓF added b params prefixVars motives minDepth
        (fields ++ [x]) (domains ++ [domain]) hyps calls (walked ++ [domain]) recursiveFields wasRecursive
  -- rule/family.rs:1167–1171
  | erased (fields domains hyps calls walked recursiveFields args argumentDomains : List Expr)
      (x domain terminal cursor : Expr) (wasRecursive : Bool)
      (step : MutualFieldsWith annotations ΓF added b params prefixVars motives minDepth fields domains hyps calls walked recursiveFields wasRecursive)
      (view : MutualFieldViewWith annotations ΓF b params minDepth domain terminal args argumentDomains cursor added)
      (absent : Occurs terminal (blockHeads b) false) :
      MutualFieldsWith annotations ΓF added b params prefixVars motives minDepth
        (fields ++ [x]) (domains ++ [domain]) hyps calls
        (walked ++ [closeArguments args argumentDomains terminal]) recursiveFields true
  -- rule/family.rs:1172–1181,1244–1300. The target is any member, at the
  -- shared parameters. Its motive and recursor are looked up by position.
  | recursive (fields domains hyps calls walked recursiveFields args argumentDomains indices : List Expr)
      (x domain terminal cursor hypType call : Expr) (hypDepth : Nat) (wasRecursive : Bool)
      (t : Nat) (target : Member) (motive : Expr)
      (step : MutualFieldsWith annotations ΓF added b params prefixVars motives minDepth fields domains hyps calls walked recursiveFields wasRecursive)
      (view : MutualFieldViewWith annotations ΓF b params minDepth domain terminal args argumentDomains cursor added)
      (member : b.members[t]? = some target)
      (motiveAt : motives[t]? = some motive)
      (shape : terminal = apps (recursiveFamily b target) (params ++ indices))
      (result : IndApp terminal (blockHeads b) t (universes b.numUniverses b.large.toNat) params target.numIndices)
      (hyp : ClosePi Abs (.app (apps motive indices) (apps x args)) args hypType)
      (recur : CloseLam Abs (.app (apps (apps (recursorHead b target) prefixVars) indices) (apps x args)) args call) :
      MutualFieldsWith annotations ΓF added b params prefixVars motives minDepth
        (fields ++ [x]) (domains ++ [domain]) (hyps ++ [.fvar hypDepth hypType]) (calls ++ [call])
        (walked ++ [closeArguments args argumentDomains terminal]) (recursiveFields ++ [x]) true

structure MutualConstructorOpeningWith (annotations : Nat → Option Nat) (ΓF : Context)
    (b : Block) (m : Member) (c : Constructor) (params prefixVars : List Expr)
    (cl : MutualConstructorLayout) (added : Bool := true) : Prop where
  -- rule/family.rs:843–852
  shift : LInst c.type (universes b.numUniverses b.large.toNat) cl.shifted
  -- rule/family.rs:853–889, rule.rs:921–948. The result is the
  -- constructor's own member at the shared parameters (rule/family.rs:891–901).
  telescope : OpensWith annotations ΓF true added params.length cl.shifted (params ++ cl.fields)
    (cl.paramDomains ++ cl.domains) (apps (recursiveFamily b m) (params ++ cl.resultIndices))
  paramCount : cl.paramDomains.length = params.length
  fieldCount : cl.fields.length = c.numFields
  -- rule/family.rs:891–901, rule.rs:546–572
  indexCount : cl.resultIndices.length = m.numIndices
  -- rule/family.rs:867,1055–1056
  order : LocalsAfter (params ++ cl.fields) 0
  fieldOrder : LocalsAfter cl.fields (arrayFvb prefixVars)
  -- rule.rs:945 (shared binders), rule.rs:550–555 (index arguments)
  independentParams : ∀ a ∈ cl.paramDomains, Occurs a (blockHeads b) false
  independentIndices : ∀ a ∈ cl.resultIndices, Occurs a (blockHeads b) false

structure MutualConstructorWith (annotations : Nat → Option Nat) (ΓF ΓR : Context)
    (b : Block) (L : MutualLayout) (m : Member) (motive : Expr) (c : Constructor)
    (cl : MutualConstructorLayout) (added : Bool := true) : Prop where
  -- rule/family.rs:842
  formed : ∃ u, HasSort ΓF c.type u
  opening : MutualConstructorOpeningWith annotations ΓF b m c L.params L.prefixVars cl added
  -- rule/family.rs:902–914,187–244
  sorts : IndexedFieldSorts ΓF cl.fields cl.domains cl.resultIndices L.blockLevel cl.sorts cl.erasable
  -- rule/family.rs:1087–1102,1112–1300
  fold : MutualFieldsWith annotations ΓF added b L.params L.prefixVars L.motives
    (max (arrayFvb cl.fields) (arrayFvb L.prefixVars))
    cl.fields cl.domains cl.hyps cl.calls cl.walked cl.recursiveFields cl.recursive
  -- added: con-leche's U4 guard on the walked constructor telescope.
  -- The existing block-absence checks and typing of honest walked forms imply this condition.
  separation : if added then RecursiveSeparation cl.fields cl.walked cl.recursiveFields cl.resultIndices else True
  -- rule/family.rs:829–836,1052–1109. The minor is at the member's offset
  -- in the flattened minors; the motive is the member's own.
  minor : RecursiveMinor cl.fields L.prefixVars cl.resultIndices cl.hyps cl.calls motive cl.minor
    (apps (.const c.index (universes b.numUniverses b.large.toNat)) (L.params ++ cl.fields))
    cl.minorDepth cl.minorType c.rhs
  -- rule/family.rs:917–933, rule/inductive.rs:150–189
  equation : IndexedEquation ΓR (b.numUniverses+b.large.toNat) L.prefixVars cl.fields cl.resultIndices
    (recursorHead b m) (apps (.const c.index (universes b.numUniverses b.large.toNat)) (L.params ++ cl.fields)) c.rhs

structure MutualFormerOpeningWith (annotations : Nat → Option Nat) (ΓF : Context)
    (b : Block) (i : Nat) (m : Member) (params : List Expr) (blockLevel : Level)
    (ml : MutualMemberLayout) (added : Bool := true) : Prop where
  -- rule/family.rs:332,503–504 (binder counts)
  paramCount : params.length = b.numParams
  indexCount : ml.indices.length = m.numIndices
  -- Model-only split. Rust's former opening has one domains array over
  -- params ++ indices (rule/family.rs:519,539), with one domain per opened
  -- local (rule.rs:949–957), and no separate parameter-domain array.
  -- paramDomains is its first params.length entries; params has the
  -- block's count (rule/family.rs:503). The shared gate passes no shared
  -- parameters for the first member and the block's parameters for every
  -- later one (rule/family.rs:525–527).
  paramDomainCount : ml.paramDomains.length = params.length
  shift : LInst m.former.type (universes b.numUniverses b.large.toNat) ml.shifted
  -- rule/family.rs:518–542, rule.rs:921–948. The first member opens fresh
  -- parameters; every later member shares them.
  telescope : OpensWith annotations ΓF false added (if i = 0 then 0 else params.length) ml.shifted
    (params ++ ml.indices) (ml.paramDomains ++ ml.indexDomains) ml.terminal
  -- rule.rs:945: a shared binder's domain is block-free.
  sharedIndependent : i ≠ 0 → ∀ a ∈ ml.paramDomains, Occurs a (blockHeads b) false
  -- added: the kernel checks the former's type, so each opened index domain is a type.
  -- Rust's telescope rows check these sorts from the parameter count on
  -- (rule.rs:923–930, index_start set by rule/family.rs:537).
  indexDomainSorts : if added then ∀ a ∈ ml.indexDomains, ∃ u, HasSort ΓF a u else True
  -- rule/family.rs:543
  resultSort : Reduces ΓF ml.terminal (.sort ml.result)
  -- rule/family.rs:512–518
  sameLevel : BlockLevel ml.result blockLevel

structure MutualMemberCheckWith (annotations : Nat → Option Nat) (ΓF ΓR : Context)
    (b : Block) (L : MutualLayout) (i : Nat) (m : Member) (ml : MutualMemberLayout) (added : Bool := true) : Prop where
  former : MutualFormerOpeningWith annotations ΓF b i m L.params L.blockLevel ml added
  -- rule/family.rs:546–553,565–576
  ctorCount : ml.ctors.length = m.ctors.length
  ctors : ∀ (j : Nat) c cl, m.ctors[j]? = some c → ml.ctors[j]? = some cl →
    MutualConstructorWith annotations ΓF ΓR b L m ml.motive c cl added
  -- rule/family.rs:484,627–637,746–804. The motive is the member's entry in
  -- the shared motives; the prefix is the whole block's.
  recursor : IndexedRecursorShape ΓR b m L.prefixVars ml.indices ml.motive
    (.fvar ml.majorDepth (apps (recursiveFamily b m) (L.params ++ ml.indices)))
    (apps (recursiveFamily b m) (L.params ++ ml.indices)) ml.motiveType
  -- rule/family.rs:618–625: K needs a single member.
  notK : m.isK = false

def mutualStageWith (before : Context) (b : Block) (roles : Roles) (entries : List Entry) : Context :=
  withTypes before b roles entries

structure MutualFamilyWith (roles : Roles) (annotations : Nat → Option Nat) (before : Context)
    (b : Block) (L : MutualLayout) (added : Bool := true) : Prop where
  -- rule/family.rs:327 (a nonempty block); one member is the single-member rule.
  several : 2 ≤ b.members.length
  -- rule/family.rs:21–42
  formed : ∀ m ∈ b.members, ∃ u, HasSort before m.former.type u
  independent : ∀ m ∈ b.members, Occurs m.former.type (blockHeads b) false
  -- rule/family.rs:328–331,484 (one motive and one recursor per member)
  memberCount : L.members.length = b.members.length
  members : ∀ (i : Nat) m ml, b.members[i]? = some m → L.members[i]? = some ml →
    MutualMemberCheckWith annotations (mutualStageWith before b roles b.formers)
      (mutualStageWith before b roles b.entries) b L i m ml added
  -- rule/family.rs:559–562,595–599,688,723
  recursive : b.recursive = L.members.any fun ml => ml.ctors.any (·.recursive)
  -- rule/family.rs:385–393: with two members subsingleton elimination is off.
  large : b.large = positive L.blockLevel


theorem Opens.toWith {annotations : Nat → Option Nat} {Γ : Context} {raw : Bool} {shared : Nat}
    {t : Expr} {xs ds : List Expr} {z : Expr} (h : Opens annotations Γ raw shared t xs ds z) :
    OpensWith annotations Γ raw true shared t xs ds z := by
  induction h with
  | nil t closed => exact .nil t closed
  | pi head stripped annotation typed fresh scope closed inst _ ih =>
    exact .pi head stripped annotation typed fresh scope closed inst ih

theorem OpensWith.toOpens {annotations : Nat → Option Nat} {Γ : Context} {raw : Bool} {shared : Nat}
    {t : Expr} {xs ds : List Expr} {z : Expr} (h : OpensWith annotations Γ raw true shared t xs ds z) :
    Opens annotations Γ raw shared t xs ds z := by
  induction h with
  | nil t closed => exact .nil t closed
  | pi head stripped annotation typed fresh scope closed inst _ ih =>
    exact .pi head stripped annotation (by simpa using typed) fresh scope closed inst ih

end VLean.Core.Families
