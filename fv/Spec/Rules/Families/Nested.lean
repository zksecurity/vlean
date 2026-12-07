/-
Nested inductive admission. See rule/nested.rs and
rule/nested/{scan,expand,restore,recursor,publish}.rs in crates/vlean-circuit
at 0e63d942. NestedCompile checks the private worklist. Mutual checks one
ordinary private block. The public rule restores its records and checks
them without publishing the shadow.

The Rust certificate also authenticates group commitments, spans, ranks,
single-use seals, and axiom sets. Here the prior ordered public groups
are projected from the history and stage order is represented by scope.
Shadow names supply no public declarations. This relation does not
include the additional premises used by the ordinary mutual model proof.
-/
import Spec.Rules.Families.NestedCompile
import Spec.Rules.Families.Mutual

set_option autoImplicit false
namespace VLean.Core.Families.Nested

structure RuleRecord where
  ctor : Nat
  numFields : Nat
  rhs : Expr

structure RecursorRecord where
  constant : Constant
  numIndices : Nat
  rules : List RuleRecord

structure PublicBlock where
  original : Block
  auxiliary : List RecursorRecord

def PublicBlock.recursors (p : PublicBlock) : List RecursorRecord :=
  (p.original.members.map fun m =>
    ⟨m.recursor, m.numIndices, m.ctors.map fun k => ⟨k.index,k.numFields,k.rhs⟩⟩) ++ p.auxiliary

def PublicBlock.recPrefix (p : PublicBlock) : Nat :=
  p.original.numParams + p.recursors.length + (p.recursors.map (·.rules.length)).sum

def PublicBlock.constants (p : PublicBlock) : List Constant :=
  p.original.entries.map (·.constant) ++ p.auxiliary.map (·.constant)

-- names.rs, NamePrefix
def AllowsRoot : ConLeche.Name → Prop
  | .anonymous => True
  | .str .anonymous s => s ≠ "_nested"
  | .str p@(.str ..) _ | .str p@(.num ..) _ | .num p _ => AllowsRoot p

-- store.rs, slot name and type observations
def MacroScoped : ConLeche.Name → Prop
  | .anonymous => False
  | .str _ s => s = "_hyg"
  | .num p _ => MacroScoped p

def FormerName (c : Constant) : Prop :=
  c.name ≠ .anonymous ∧ (MacroScoped c.name → ∃ u, c.type = .sort u)

-- rule/nested/publish.rs:251–264,330–416. Auxiliaries contribute only
-- recursors. The earlier stage sets their slot observations but gives no type.
def PublicBlock.auxTypes (p : PublicBlock) (Γ : Context) (typed : Bool) : Context :=
  let find (i : Nat) := p.auxiliary.find? fun r => r.constant.index == i
  let column {A : Type} (old : Nat → A) (field : RecursorRecord → A) (i : Nat) :=
    ((find i).map field).getD (old i)
  let u := p.original.numUniverses + p.original.large.toNat
  ({ Γ.1 with
     kind := column Γ.1.kind fun _ => .recursorSlot
     slotType := column Γ.1.slotType (·.constant.type)
     slotPrivate := column Γ.1.slotPrivate fun _ => false
     eliminator := column Γ.1.eliminator fun _ => true
     natOpClass := column Γ.1.natOpClass fun _ => 0
     natAddress := column Γ.1.natAddress fun _ => false
     natCtorAddress := column Γ.1.natCtorAddress fun _ => none
     boolCtorAddress := column Γ.1.boolCtorAddress fun _ => none
     stringAddress := column Γ.1.stringAddress fun _ => none
     eagerReduce := column Γ.1.eagerReduce fun _ => false
     quotAddress := column Γ.1.quotAddress fun _ => none
     constType := fun i n t q => Γ.1.constType i n t q ∨
       typed = true ∧ ∃ a ∈ p.auxiliary, a.constant.index = i ∧ n = u ∧ t = a.constant.type },
   { Γ.2 with
     universeCount := column Γ.2.universeCount fun _ => u
     isInd := column Γ.2.isInd fun _ => false })

def PublicBlock.columns (p : PublicBlock) (before : Context) (roles : Roles) : Context :=
  p.auxTypes (withColumns before p.original roles) false

def PublicBlock.staged (p : PublicBlock) (before : Context) (roles : Roles) : Context :=
  p.auxTypes (withTypes before p.original roles p.original.entries) true

-- rule/nested/publish.rs:265–521. Keep the ordinary public former and
-- constructor facts, but replace the ordinary block's recursor prefix.
def PublicBlock.published (p : PublicBlock) (before : Context) (roles : Roles) : Context :=
  let Γ := p.auxTypes (Families.published roles before p.original) true
  ({ Γ.1 with recData := fun i pre ni q => before.1.recData i pre ni q ∨
      ∃ r ∈ p.recursors, r.constant.index = i ∧ pre = p.recPrefix ∧ ni = r.numIndices },
   { Γ.2 with recItem := fun i j nf k rhs => before.2.recItem i j nf k rhs ∨
      ∃ r ∈ p.recursors, ∃ item, r.rules[j]? = some item ∧
        r.constant.index = i ∧ nf = item.numFields ∧ k = item.ctor ∧ rhs = item.rhs })

def MentionsPrivate (hidden : List Nat) : Expr → Bool
  | .const c _ => hidden.contains c
  | .fvar _ t => MentionsPrivate hidden t
  | .app a b | .lam a b | .pi a b => MentionsPrivate hidden a || MentionsPrivate hidden b
  | .letE t v b => MentionsPrivate hidden t || MentionsPrivate hidden v || MentionsPrivate hidden b
  | .proj c _ t => hidden.contains c || MentionsPrivate hidden t
  | _ => false

-- Private declarations do not add types or rules to the public context.
def markPrivate (Γ : Context) (hidden : List Nat) : Context :=
  ({ Γ.1 with slotPrivate := fun i => hidden.contains i || Γ.1.slotPrivate i },
    { Γ.2 with exprPrivate := fun e => MentionsPrivate hidden e || Γ.2.exprPrivate e })

-- The private seal precedes public checking. This context is not published.
def shadowChecking (c : Compiler) (shadow : Block) : Context :=
  markPrivate (Families.published (fun _ _ => none) c.before shadow) c.hidden

structure Restoration where
  aliases : List (Nat × Nat)
  auxiliaries : List Auxiliary
  shifted : List Level
  numParams : Nat

def Restoration.auxSlots (r : Restoration) : List Nat :=
  r.auxiliaries.flatMap fun a => a.shadow.former.index :: a.shadow.ctors.map (·.index)

def Restoration.heads (r : Restoration) : List Expr :=
  (r.aliases.map Prod.fst ++ r.auxSlots).map fun i => .const i []

-- rule/nested/restore.rs:90–101. These are the levels of the PUBLIC
-- recursor, so specialization's simplifying LInstS is not used here.
def RecipeInstance (r : Restoration) (a : Auxiliary) (params : List Expr) (out : Expr) : Prop :=
  ∃ shifted body, LInst a.recipe r.shifted shifted ∧ LamTail shifted params.length body ∧
    Inst body params.reverse 0 out

-- rule/nested/restore.rs:47–174. At an auxiliary head the remaining
-- arguments are kept, not traversed. Descend at an application of an
-- ordinary head only. The scope checks rule out leaked shadow slots.
inductive Restore (r : Restoration) (params : List Expr) : Expr → Expr → Prop
  | plain (e : Expr) (absent : Occurs e r.heads false) : Restore r params e e
  | alias (i j : Nat) (us : List Level) (pair : (i,j) ∈ r.aliases) :
      Restore r params (.const i us) (.const j us)
  | former (e rebuilt : Expr) (a : Auxiliary) (us : List Level) (rest : List Expr)
      (member : a ∈ r.auxiliaries)
      (spine : Spine e (.const a.shadow.former.index us) (params ++ rest))
      (instanceOf : RecipeInstance r a params rebuilt) :
      Restore r params e (apps rebuilt rest)
  | ctor (e rebuilt : Expr) (a : Auxiliary) (j : Nat) (k : Constructor) (old : Constant)
      (us oldLevels : List Level) (oldParams rest : List Expr)
      (member : a ∈ r.auxiliaries) (shadowAt : a.shadow.ctors[j]? = some k)
      (sourceAt : a.source.ctors[j]? = some old)
      (spine : Spine e (.const k.index us) (params ++ rest))
      (instanceOf : RecipeInstance r a params rebuilt)
      (sourceSpine : Spine rebuilt (.const a.source.former.index oldLevels) oldParams) :
      Restore r params e (apps (.const old.index oldLevels) (oldParams ++ rest))
  | app (a b a' b' head : Expr) (args : List Expr) (spine : Spine (.app a b) head args)
      (ordinary : ∀ (i : Nat) (us : List Level), head = .const i us → i ∉ r.auxSlots)
      (left : Restore r params a a') (right : Restore r params b b') :
      Restore r params (.app a b) (.app a' b')
  | pi (a b a' b' : Expr) (left : Restore r params a a') (right : Restore r params b b') :
      Restore r params (.pi a b) (.pi a' b')
  | lam (a b a' b' : Expr) (left : Restore r params a a') (right : Restore r params b b') :
      Restore r params (.lam a b) (.lam a' b')
  | letE (a v b a' v' b' : Expr) (type : Restore r params a a') (value : Restore r params v v')
      (body : Restore r params b b') : Restore r params (.letE a v b) (.letE a' v' b')
  | proj (i j : Nat) (a a' : Expr) (target : Restore r params a a') :
      Restore r params (.proj i j a) (.proj i j a')

-- rule/nested/restore.rs:27–45. The input and output are closed over
-- the very same parameter locals, retaining the exact outer domains.
def RestoredType (r : Restoration) (e out : Expr) : Prop :=
  ∃ params body body', params.length = r.numParams ∧ LocalsAfter params 0 ∧
    ClosePi Abs body params e ∧ Restore r params body body' ∧ ClosePi Abs body' params out

def RestoredRule (r : Restoration) (e out : Expr) : Prop :=
  ∃ params body body', params.length = r.numParams ∧ LocalsAfter params 0 ∧
    CloseLam Abs body params e ∧ Restore r params body body' ∧ CloseLam Abs body' params out

-- rule/nested/map.rs:79–139. Alias original formers and constructors
-- by position, and alias ALL of the shadow recursors by position.
def restoration (c : Compiler) (p : PublicBlock) (shadow : Block)
    (aux : List Auxiliary) : Restoration :=
  let pairs (a b : List Constant) : List (Nat × Nat) := (a.zip b).map fun (x,y) => (x.index,y.index)
  ⟨pairs (c.originalShadows.map (·.former)) (p.original.members.map (·.former)) ++
     pairs (c.originalShadows.flatMap fun m => m.ctors.map (·.toConstant))
       (p.original.constructors.map (·.constant)) ++
     pairs (shadow.members.map (·.recursor)) (p.recursors.map (·.constant)),
   aux, universes p.original.numUniverses p.original.large.toNat, p.original.numParams⟩

def ctorKeys (p : PublicBlock) (aux : List Auxiliary) : List (List Nat) :=
  (p.original.members.map fun m => m.ctors.map (·.index)) ++
    aux.map fun a => a.source.ctors.map (·.index)

-- store.rs declaration_expr, rule/nested/recursor.rs:81–83,155–158.
def PublicSyntax (c : Compiler) (u : Nat) (e : Expr) : Prop :=
  e.lbr = 0 ∧ e.fvb = 0 ∧ exprLpb e ≤ u ∧ ScopeClear c.privateSlot e

-- rule/nested/{recursor,publish}.rs. The selected private rule and its
-- constructor field count determine the selected public rule.
structure RestoreRecord (r : Restoration) (key : List Nat) (s : Member) (out : RecursorRecord) : Prop where
  indices : out.numIndices = s.numIndices
  type : RestoredType r s.recursor.type out.constant.type
  count : out.rules.length = s.ctors.length
  rules : ∀ (j : Nat) k item, s.ctors[j]? = some k → out.rules[j]? = some item →
    key[j]? = some item.ctor ∧ item.numFields = k.numFields ∧ RestoredRule r k.rhs item.rhs

structure Certificate (roles : Roles) (ann : Nat → Option Nat) (c : Compiler)
    (p : PublicBlock) (shadow : Block) (layout : MutualLayout) (aux : List Auxiliary) (after : Context) : Prop where
  original : c.publicBlock = p.original
  -- rule/nested/scan.rs:159–180 and map.rs:91–108.
  originals : p.original.members ≠ []
  nested : aux ≠ []
  shadowMembers : shadow.members = c.originalShadows ++ aux.map (·.shadow)
  hidden : c.hidden = shadow.entries.map (·.constant.index)
  -- slot and name openings are represented by fresh indices and the
  -- ordered public block name records. The shadow has no public roles.
  fresh : let ids := p.original.entries.map (·.constant.index) ++ p.auxiliary.map (·.constant.index) ++ c.hidden
    ids.Nodup ∧ ∀ i ∈ ids, c.before.1.slotPrivate i = false ∧ ∀ u t q, ¬c.before.1.constType i u t q
  publicNamesDistinct : (p.constants.map (·.name)).Nodup
  rootNames : (∀ e ∈ p.constants, AllowsRoot e.name) ∧
    ∀ e ∈ shadow.entries, AllowsRoot e.constant.name
  formerNames : (∀ m ∈ p.original.members, FormerName m.former) ∧
    ∀ m ∈ shadow.members, FormerName m.former
  headers : shadow.numUniverses = p.original.numUniverses ∧ shadow.numParams = p.original.numParams ∧
    shadow.recursive = p.original.recursive ∧ shadow.large = p.original.large
  compiled : ∃ seen, ScanOriginals c c.publicBlock.members c.originalShadows [] seen ∧ ScanCopies c 0 seen aux
  shadowCheck : MutualFamily (fun _ _ => none) ann
    (markPrivate (withColumns (p.columns c.before roles) shadow (fun _ _ => none)) c.hidden)
      shadow layout false true
  shadowTypes : ∀ e ∈ shadow.entries, Closed e.universes e.constant.type
  shadowRecNames : ∀ m ∈ shadow.members, m.recursor.name = m.former.name.str "rec"
  prefixOrder : LocalsAfter layout.motives (arrayFvb layout.params) ∧
    LocalsAfter layout.minors (arrayFvb (layout.params ++ layout.motives))
  -- rule/nested/publish.rs:382–415,525–555.
  originalNames : ∀ m ∈ p.original.members, m.recursor.name = m.former.name.str "rec" ∧ m.isK = false
  auxNames : ∀ (i : Nat) a first, p.auxiliary[i]? = some a → p.original.members.head? = some first →
    a.constant.name = first.former.name.str ("rec_" ++ toString (i+1))
  count : p.auxiliary.length = aux.length ∧ aux.length ≤ 99
  -- Public constructor quantities come from the corresponding shadow
  -- rule, not from either the original public recursor or the source recursor.
  restored : ∀ (i : Nat) s out keys, shadow.members[i]? = some s → p.recursors[i]? = some out →
    (ctorKeys p aux)[i]? = some keys → RestoreRecord (restoration c p shadow aux) keys s out
  -- The auxiliary rule's key is a prior constructor read by nested-copy-ctor.
  sourceTypes : ∀ r ∈ p.auxiliary, ∀ item ∈ r.rules,
    ∃ u t q, c.before.1.constType item.ctor u t q
  -- rule/family.rs:21–42 (first stage) and rule/nested/publish.rs:396–403.
  formers : ∀ m ∈ p.original.members, Occurs m.former.type c.heads false ∧
    PublicSyntax c p.original.numUniverses m.former.type ∧
    ∃ l, HasSort (p.columns (shadowChecking c shadow) roles) m.former.type l
  recipes : ∀ a ∈ aux, ScopeClear c.privateSlot a.recipe ∧
    let Γ := p.staged (shadowChecking c shadow) roles
    ∃ t, Check Γ.1 Γ.2 a.recipe t
  -- rule/nested/publish.rs:334–340,457,497. These are checks in the
  -- public typed stage. The mutual certificate checks the shadow equations.
  constructors : ∀ k ∈ p.original.constructors, PublicSyntax c p.original.numUniverses k.constant.type ∧
    let Γ := p.staged (shadowChecking c shadow) roles
    ∃ t, Check Γ.1 Γ.2 k.constant.type t
  recursors : ∀ r ∈ p.recursors,
    let Γ := p.staged (shadowChecking c shadow) roles
    PublicSyntax c (p.original.numUniverses+p.original.large.toNat) r.constant.type ∧
      (∃ t, Check Γ.1 Γ.2 r.constant.type t) ∧
      ∀ item ∈ r.rules, PublicSyntax c (p.original.numUniverses+p.original.large.toNat) item.rhs ∧
        ∃ t, Check Γ.1 Γ.2 item.rhs t
  publication : after = p.published (markPrivate c.before c.hidden) roles

end VLean.Core.Families.Nested
