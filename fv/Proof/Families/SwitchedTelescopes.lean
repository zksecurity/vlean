/-
The historical private nested pipeline checked compiled mutual blocks without the premises
marked `added:`. With `added` (`typedBinder` for the telescope) enabled, these relations are
equivalent to the Spec relations (`Opens.toWith`, `OpensWith.toOpens`). See
`Spec/Rules/Families/Mutual.lean` for the Rust correspondence.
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
  occurs : Occurs domain (blockHeads b) true
  uniform : Uniform domain (blockHeads b) params (universes b.numUniverses b.large.toNat)
  order : LocalsAfter args minDepth
  opens : OpensWith annotations ΓF false added 0 domain args domains cursor
  reduces : Reduces ΓF cursor terminal
  independentDomains : ∀ a ∈ domains, Occurs a (blockHeads b) false

inductive MutualFieldsWith (annotations : Nat → Option Nat) (ΓF : Context) (added : Bool)
    (b : Block) (params prefixVars motives : List Expr) (minDepth : Nat) :
    List Expr → List Expr → List Expr → List Expr → List Expr → List Expr → Bool → Prop
  | nil : MutualFieldsWith annotations ΓF added b params prefixVars motives minDepth [] [] [] [] [] [] false
  | plain (fields domains hyps calls walked recursiveFields : List Expr) (x domain : Expr) (wasRecursive : Bool)
      (step : MutualFieldsWith annotations ΓF added b params prefixVars motives minDepth fields domains hyps calls walked recursiveFields wasRecursive)
      (absent : Occurs domain (blockHeads b) false) :
      MutualFieldsWith annotations ΓF added b params prefixVars motives minDepth
        (fields ++ [x]) (domains ++ [domain]) hyps calls (walked ++ [domain]) recursiveFields wasRecursive
  | erased (fields domains hyps calls walked recursiveFields args argumentDomains : List Expr)
      (x domain terminal cursor : Expr) (wasRecursive : Bool)
      (step : MutualFieldsWith annotations ΓF added b params prefixVars motives minDepth fields domains hyps calls walked recursiveFields wasRecursive)
      (view : MutualFieldViewWith annotations ΓF b params minDepth domain terminal args argumentDomains cursor added)
      (absent : Occurs terminal (blockHeads b) false) :
      MutualFieldsWith annotations ΓF added b params prefixVars motives minDepth
        (fields ++ [x]) (domains ++ [domain]) hyps calls
        (walked ++ [closeArguments args argumentDomains terminal]) recursiveFields true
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
  shift : LInst c.type (universes b.numUniverses b.large.toNat) cl.shifted
  telescope : OpensWith annotations ΓF true added params.length cl.shifted (params ++ cl.fields)
    (cl.paramDomains ++ cl.domains) (apps (recursiveFamily b m) (params ++ cl.resultIndices))
  paramCount : cl.paramDomains.length = params.length
  fieldCount : cl.fields.length = c.numFields
  indexCount : cl.resultIndices.length = m.numIndices
  order : LocalsAfter (params ++ cl.fields) 0
  fieldOrder : LocalsAfter cl.fields (arrayFvb prefixVars)
  independentParams : ∀ a ∈ cl.paramDomains, Occurs a (blockHeads b) false
  independentIndices : ∀ a ∈ cl.resultIndices, Occurs a (blockHeads b) false

structure MutualConstructorWith (annotations : Nat → Option Nat) (ΓF ΓR : Context)
    (b : Block) (L : MutualLayout) (m : Member) (motive : Expr) (c : Constructor)
    (cl : MutualConstructorLayout) (added : Bool := true) : Prop where
  formed : ∃ u, HasSort ΓF c.type u
  opening : MutualConstructorOpeningWith annotations ΓF b m c L.params L.prefixVars cl added
  sorts : IndexedFieldSorts ΓF cl.fields cl.domains cl.resultIndices L.blockLevel cl.sorts cl.erasable
  fold : MutualFieldsWith annotations ΓF added b L.params L.prefixVars L.motives
    (max (arrayFvb cl.fields) (arrayFvb L.prefixVars))
    cl.fields cl.domains cl.hyps cl.calls cl.walked cl.recursiveFields cl.recursive
  -- added: con-leche's U4 guard on the walked constructor telescope.
  separation : if added then RecursiveSeparation cl.fields cl.walked cl.recursiveFields cl.resultIndices else True
  minor : RecursiveMinor cl.fields L.prefixVars cl.resultIndices cl.hyps cl.calls motive cl.minor
    (apps (.const c.index (universes b.numUniverses b.large.toNat)) (L.params ++ cl.fields))
    cl.minorDepth cl.minorType c.rhs
  equation : IndexedEquation ΓR (b.numUniverses+b.large.toNat) L.prefixVars cl.fields cl.resultIndices
    (recursorHead b m) (apps (.const c.index (universes b.numUniverses b.large.toNat)) (L.params ++ cl.fields)) c.rhs

structure MutualFormerOpeningWith (annotations : Nat → Option Nat) (ΓF : Context)
    (b : Block) (i : Nat) (m : Member) (params : List Expr) (blockLevel : Level)
    (ml : MutualMemberLayout) (added : Bool := true) : Prop where
  paramCount : params.length = b.numParams
  indexCount : ml.indices.length = m.numIndices
  paramDomainCount : ml.paramDomains.length = params.length
  shift : LInst m.former.type (universes b.numUniverses b.large.toNat) ml.shifted
  telescope : OpensWith annotations ΓF false added (if i = 0 then 0 else params.length) ml.shifted
    (params ++ ml.indices) (ml.paramDomains ++ ml.indexDomains) ml.terminal
  sharedIndependent : i ≠ 0 → ∀ a ∈ ml.paramDomains, Occurs a (blockHeads b) false
  -- added: the kernel checks the former's type, so each opened index domain is a type.
  indexDomainSorts : if added then ∀ a ∈ ml.indexDomains, ∃ u, HasSort ΓF a u else True
  resultSort : Reduces ΓF ml.terminal (.sort ml.result)
  sameLevel : BlockLevel ml.result blockLevel

structure MutualMemberCheckWith (annotations : Nat → Option Nat) (ΓF ΓR : Context)
    (b : Block) (L : MutualLayout) (i : Nat) (m : Member) (ml : MutualMemberLayout) (added : Bool := true) : Prop where
  former : MutualFormerOpeningWith annotations ΓF b i m L.params L.blockLevel ml added
  ctorCount : ml.ctors.length = m.ctors.length
  ctors : ∀ (j : Nat) c cl, m.ctors[j]? = some c → ml.ctors[j]? = some cl →
    MutualConstructorWith annotations ΓF ΓR b L m ml.motive c cl added
  recursor : IndexedRecursorShape ΓR b m L.prefixVars ml.indices ml.motive
    (.fvar ml.majorDepth (apps (recursiveFamily b m) (L.params ++ ml.indices)))
    (apps (recursiveFamily b m) (L.params ++ ml.indices)) ml.motiveType
  notK : m.isK = false

def mutualStageWith (before : Context) (b : Block) (roles : Roles) (entries : List Entry) : Context :=
  withTypes before b roles entries

structure MutualFamilyWith (roles : Roles) (annotations : Nat → Option Nat) (before : Context)
    (b : Block) (L : MutualLayout) (added : Bool := true) : Prop where
  several : 2 ≤ b.members.length
  formed : ∀ m ∈ b.members, ∃ u, HasSort before m.former.type u
  independent : ∀ m ∈ b.members, Occurs m.former.type (blockHeads b) false
  memberCount : L.members.length = b.members.length
  members : ∀ (i : Nat) m ml, b.members[i]? = some m → L.members[i]? = some ml →
    MutualMemberCheckWith annotations (mutualStageWith before b roles b.formers)
      (mutualStageWith before b roles b.entries) b L i m ml added
  recursive : b.recursive = L.members.any fun ml => ml.ctors.any (·.recursive)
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
