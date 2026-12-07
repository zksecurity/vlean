/-
Discovery and compilation of nested inductive declarations. Rust paths in
this file are relative to crates/vlean-circuit/src at 0e63d942. The nested
rule reads complete ordered groups projected from the admission history.
No hashes, stores, or ranks are represented here.
-/
import Spec.Rules.Families.Recursive

set_option autoImplicit false
namespace VLean.Core.Families.Nested

structure SourceMember where
  former : Constant
  numIndices : Nat
  ctors : List Constant

structure SourceGroup where
  numParams : Nat
  numUniverses : Nat
  members : List SourceMember
  recursive : Bool

def SourceGroup.ofBlock (b : Block) : SourceGroup :=
  ⟨b.numParams, b.numUniverses,
    b.members.map fun m => ⟨m.former, m.numIndices, m.ctors.map (·.toConstant)⟩,
    b.recursive⟩

-- names.rs, NestedNameChild
def ChildName (parent child : ConLeche.Name) : Prop :=
  (∃ n : Nat, child = .num parent n) ∨
  ∃ suffix : String, child = .str parent suffix ∧
    ∀ last, suffix.toList.getLast? = some last → '_' ∈ suffix.toList →
      ¬('0' ≤ last ∧ last ≤ '9')

-- rule/nested/{group.rs,../nested.rs} old ConstType, public slots,
-- IndData, complete ordered group and constructor openings.
structure SourceAvailable (before : Context) (group : SourceGroup) : Prop where
  formers : ∀ m ∈ group.members, ∃ q, before.1.constType m.former.index group.numUniverses m.former.type q
  data : ∀ m ∈ group.members,
    before.2.indData m.former.index group.numParams m.numIndices m.ctors.length group.recursive.toNat
  publicFormers : ∀ m ∈ group.members, before.1.slotPrivate m.former.index = false
  ctors : ∀ m ∈ group.members, ∀ (j : Nat) k, m.ctors[j]? = some k →
    ChildName m.former.name k.name ∧ before.2.ctorOf k.index m.former.index j ∧
      before.1.slotPrivate k.index = false ∧
      ∃ q, before.1.constType k.index group.numUniverses k.type q

-- ScopeClear differs from Occurs: projection owners and free-variable
-- annotations are read here. rule/nested/map.rs:4–29, store.rs ExprPrivate.
def ScopeClear (excluded : Nat → Prop) : Expr → Prop
  | .const c _ => ¬excluded c
  | .fvar _ t => ScopeClear excluded t
  | .app a b | .lam a b | .pi a b => ScopeClear excluded a ∧ ScopeClear excluded b
  | .letE t v b => ScopeClear excluded t ∧ ScopeClear excluded v ∧ ScopeClear excluded b
  | .proj c _ t => ¬excluded c ∧ ScopeClear excluded t
  | _ => True

structure Auxiliary where
  source : SourceMember
  shadow : Member
  recipe : Expr
  key : Expr
  rawCtors : List Expr

structure Compiler where
  before : Context
  sources : List SourceGroup
  publicBlock : Block
  originalShadows : List Member
  hidden : List Nat

def Compiler.renames (c : Compiler) : List (Nat × Nat) :=
  (c.publicBlock.members.zip c.originalShadows).map fun (m, s) => (m.former.index, s.former.index)

def Compiler.shadowSlot (c : Compiler) (slot : Nat) : Nat :=
  ((c.renames.find? fun p => p.1 == slot).map Prod.snd).getD slot

def Compiler.levels (c : Compiler) : List Level := universes c.publicBlock.numUniverses 0

def Compiler.heads (c : Compiler) : List Expr :=
  c.publicBlock.members.map fun m => Expr.const m.former.index []

def Compiler.privateSlot (c : Compiler) (i : Nat) : Prop :=
  i ∈ c.hidden ∨ c.before.1.slotPrivate i = true

def Compiler.outside (c : Compiler) (i : Nat) : Prop :=
  ∀ m ∈ c.publicBlock.members, m.former.index ≠ i

-- rule/nested.rs:74–145. Specialize at the old levels using LInstS,
-- substitute for the old parameters, then bind the new parameters.
def Specialize (type : Expr) (levels : List Level) (args params : List Expr)
    (out : Expr) : Prop :=
  ∃ shifted tail body, LInstS type levels shifted ∧ PiTail shifted args.length tail ∧
    Inst tail args.reverse 0 body ∧ ClosePi Abs body params out

-- rule/nested/group.rs:31–155. A new key copies every sibling, in order.
structure CopyOne (c : Compiler) (s : SourceMember)
    (levels : List Level) (args params : List Expr) (aux : Auxiliary) : Prop where
  source : aux.source = s
  former : Specialize s.former.type levels args params aux.shadow.former.type
  recipe : CloseLam Abs (apps (.const s.former.index levels) args) params aux.recipe
  key : LamTail aux.recipe params.length aux.key
  ctorCounts : aux.rawCtors.length = s.ctors.length ∧ aux.shadow.ctors.length = s.ctors.length
  publicSyntax : ScopeClear c.privateSlot aux.shadow.former.type

structure CopyGroup (c : Compiler) (group : SourceGroup) (levels : List Level)
    (args params : List Expr) (copies : List Auxiliary) : Prop where
  prior : group ∈ c.sources
  available : SourceAvailable c.before group
  arities : levels.length = group.numUniverses ∧ args.length = group.numParams
  locals : LocalsAfter params 0
  count : copies.length = group.members.length
  members : ∀ (i : Nat) s a, group.members[i]? = some s → copies[i]? = some a →
    CopyOne c s levels args params a

-- rule/nested.rs:143–205. Only the leading parameter arguments determine
-- a hit. A hit with a loose parameter has neither an expansion nor a miss.
def IsApp : Expr → Prop
  | .app .. => True
  | _ => False

inductive Site (c : Compiler) : Expr → Nat → List Level → List Expr → List Expr → Prop
  | hit (e : Expr) (slot np ni nctors recursive : Nat) (us : List Level) (args tail : List Expr)
      (app : IsApp e) (spine : Spine e (.const slot us) (args ++ tail))
      (outside : c.outside slot)
      (isPublic : c.before.1.slotPrivate slot = false)
      (data : c.before.2.indData slot np ni nctors recursive) (count : args.length = np)
      (occurs : ∃ t ∈ args, Occurs t c.heads true)
      (closed : arrayLbr args = 0) : Site c e slot us args tail

inductive Miss (c : Compiler) : Expr → Prop
  | nonconstant (e head : Expr) (args : List Expr) (spine : Spine e head args)
      (other : ∀ (i : Nat) (us : List Level), head ≠ .const i us) : Miss c e
  | internal (e : Expr) (m : Member) (us : List Level) (args : List Expr)
      (member : m ∈ c.publicBlock.members) (spine : Spine e (.const m.former.index us) args) : Miss c e
  | notInductive (e : Expr) (i : Nat) (us : List Level) (args : List Expr)
      (kind : c.before.2.isInd i = false) (spine : Spine e (.const i us) args) : Miss c e
  | short (e : Expr) (i np ni nc recFlag : Nat) (us : List Level) (args : List Expr)
      (outside : c.outside i)
      (isPublic : c.before.1.slotPrivate i = false) (data : c.before.2.indData i np ni nc recFlag)
      (spine : Spine e (.const i us) args) (short : args.length < np) : Miss c e
  | noOccurrence (e : Expr) (i np ni nc recFlag : Nat) (us : List Level) (args tail : List Expr)
      (outside : c.outside i)
      (isPublic : c.before.1.slotPrivate i = false) (data : c.before.2.indData i np ni nc recFlag)
      (spine : Spine e (.const i us) (args ++ tail)) (count : args.length = np)
      (absent : ∀ t ∈ args, Occurs t c.heads false) : Miss c e

-- rule/nested/expand.rs:12–196. The list is the discovered
-- prefix before and after the visit. Traversal is left to right.
inductive Expand (c : Compiler) (params : List Expr) : List Auxiliary → Expr → Expr → List Auxiliary → Prop
  | leaf (seen : List Auxiliary) (e : Expr) (leaf : occurrenceLeaf e = true) : Expand c params seen e e seen
  | constant (seen : List Auxiliary) (i : Nat) (us : List Level) :
      Expand c params seen (.const i us) (.const (c.shadowSlot i) us) seen
  | app (s₀ s₁ s₂ : List Auxiliary) (a b a' b' : Expr) (miss : Miss c (.app a b))
      (first : Expand c params s₀ a a' s₁) (second : Expand c params s₁ b b' s₂) :
      Expand c params s₀ (.app a b) (.app a' b') s₂
  | lam (s₀ s₁ s₂ : List Auxiliary) (a b a' b' : Expr)
      (first : Expand c params s₀ a a' s₁) (second : Expand c params s₁ b b' s₂) :
      Expand c params s₀ (.lam a b) (.lam a' b') s₂
  | pi (s₀ s₁ s₂ : List Auxiliary) (a b a' b' : Expr)
      (first : Expand c params s₀ a a' s₁) (second : Expand c params s₁ b b' s₂) :
      Expand c params s₀ (.pi a b) (.pi a' b') s₂
  | letE (s₀ s₁ s₂ s₃ : List Auxiliary) (t v b t' v' b' : Expr)
      (first : Expand c params s₀ t t' s₁) (second : Expand c params s₁ v v' s₂)
      (third : Expand c params s₂ b b' s₃) :
      Expand c params s₀ (.letE t v b) (.letE t' v' b') s₃
  | proj (s₀ s₁ : List Auxiliary) (owner j : Nat) (t t' : Expr)
      (target : Expand c params s₀ t t' s₁) : Expand c params s₀ (.proj owner j t) (.proj owner j t') s₁
  | reuse (seen : List Auxiliary) (e recipe : Expr) (slot : Nat) (us : List Level)
      (args tail : List Expr) (a : Auxiliary) (site : Site c e slot us args tail)
      (abstracted : CloseLam Abs (apps (.const slot us) args) params recipe)
      (known : a ∈ seen) (sameKey : LamTail recipe params.length a.key) :
      Expand c params seen e (apps (.const a.shadow.former.index c.levels) (params ++ tail)) seen
  | discover (seen copies : List Auxiliary) (e recipe key : Expr) (slot i : Nat) (us : List Level)
      (args tail : List Expr) (group : SourceGroup) (member : SourceMember) (a : Auxiliary)
      (site : Site c e slot us args tail)
      (abstracted : CloseLam Abs (apps (.const slot us) args) params recipe)
      (keyShape : LamTail recipe params.length key) (fresh : ∀ x ∈ seen, x.key ≠ key)
      (copied : CopyGroup c group us args params copies)
      (sourceAt : group.members[i]? = some member) (sourceSlot : member.former.index = slot)
      (copyAt : copies[i]? = some a) (copyKey : a.key = key) :
      Expand c params seen e (apps (.const a.shadow.former.index c.levels) (params ++ tail))
        (seen ++ copies)

-- rule/nested/scan.rs:19–147. Every constructor is opened over its
-- own copy of the parameters. Original constructors also read Uniform.
inductive ScanConstructors (c : Compiler) (original : Bool) :
    List Expr → List Constructor → List Auxiliary → List Auxiliary → Prop
  | nil (seen : List Auxiliary) : ScanConstructors c original [] [] seen seen
  | cons (raw opened rewritten : Expr) (ctor : Constructor) (raws : List Expr) (ctors : List Constructor)
      (params : List Expr) (seen found done : List Auxiliary)
      (count : params.length = c.publicBlock.numParams) (order : LocalsAfter params 0)
      (openRaw : ClosePi Abs opened params raw)
      (publicSyntax : ScopeClear c.privateSlot raw ∧
        ScopeClear c.privateSlot opened)
      (uniform : original = true → Uniform opened c.heads params c.levels)
      (expansion : Expand c params seen opened rewritten found)
      (closeShadow : ClosePi Abs rewritten params ctor.type)
      (rest : ScanConstructors c original raws ctors found done) :
      ScanConstructors c original (raw :: raws) (ctor :: ctors) seen done

-- rule/nested/scan.rs:149–260. Scan originals first, pairing each of
-- their unchanged former types with the corresponding shadow former.
inductive ScanOriginals (c : Compiler) :
    List Member → List Member → List Auxiliary → List Auxiliary → Prop
  | nil (seen : List Auxiliary) : ScanOriginals c [] [] seen seen
  | cons (m s : Member) (ms ss : List Member) (seen found done : List Auxiliary)
      (former : m.former.type = s.former.type)
      (ctors : ScanConstructors c true (m.ctors.map (·.type)) s.ctors seen found)
      (rest : ScanOriginals c ms ss found done) : ScanOriginals c (m :: ms) (s :: ss) seen done

-- Newly discovered copies extend the same queue. It closes only after
-- visiting every copy, including those appended during an earlier visit.
inductive ScanCopies (c : Compiler) : Nat → List Auxiliary → List Auxiliary → Prop
  | done (seen : List Auxiliary) : ScanCopies c seen.length seen seen
  | next (i : Nat) (a : Auxiliary) (seen found done : List Auxiliary)
      (selected : seen[i]? = some a)
      -- rule/nested/group.rs:104–155. The closed recipe links the
      -- constructor-copy opening to discovery, not the chosen local depths.
      (specialized : ∃ levels args params,
        CloseLam Abs (apps (.const a.source.former.index levels) args) params a.recipe ∧
        LocalsAfter params 0 ∧
        ∀ (j : Nat) old raw, a.source.ctors[j]? = some old → a.rawCtors[j]? = some raw →
          Specialize old.type levels args params raw)
      (ctors : ScanConstructors c false a.rawCtors a.shadow.ctors seen found)
      (rest : ScanCopies c (i + 1) found done) : ScanCopies c i seen done

end VLean.Core.Families.Nested
