/-
Admission of a single direct, nonrecursive, unindexed family by the
family rule. The constructor and minor lists are in declaration order.
The typing, conversion and reduction premises use the strengthened core
judgments in Spec.CoreSoundness.RecursiveRecursor.

Term rules from rule.rs:902–971 (telescope), rule/family.rs:187–244
(field sorts), :317–397 (large elimination), :486–543 (former telescope
and block level), :617–624 (K), :745–803 (recursor shape), and :1033–1102
(minors and equations), and rule/inductive.rs:110–146 (the family arm of
recursor_check), inspected at accc4236a265b9d4078b848cd3bd99dc85f6b112. The separate direct and empty
rules are outside this relation. This rule publishes a public block.
All slot observations are available throughout the step (store.rs:451–556).
The former's type is checked before new type facts. Its telescope and the
constructors see the former (rule/family.rs:21–42,539–543,915).
The recursor type and equation checks can see all the block's types
(rule/family.rs:635–636,917–928). The step then publishes the recursor equations.

The surrounding admission relation allocates fresh indices and names.
It supplies roles after resolving external references in the preceding
declarations. The caller supplies annotation arities from the same
history (vlean-hash/src/reserved.rs::binder_annotations). Fresh binders strip wrappers
at exact arity. Shared parameters reuse the former's variables
(rule.rs:929–957). The opening relation counts those parameters and
its caller supplies them as the first variables in the result.

Added admission premises

| Premise | Circuit change | Why an honest proof satisfies it |
| --- | --- | --- |
| The carried annotation is a type. | In rule.rs::Rule::telescope, when A differs from X, read Check(X, S) and read Red(S, Sort u) if S is not already that sort. Apply the same gate to fresh and shared binders. | The stripped wrapper argument is a type. Shared parameters carry the type from the former's binder. |

Slot ranks, spans, seals, declaration commitments and axiom bookkeeping
are omitted. So are the anonymous and macro-scoped name restrictions
(store.rs:491–496). The separate direct rule checks axiom-freedom of
its field domain (rule/inductive.rs:238–243), which belongs to the link.
-/
import Spec.Rules.Families.Block

set_option autoImplicit false
namespace VLean.Core.Families
open VLean.CoreSoundness.Checked

def Closed (n : Nat) (t : Expr) : Prop := t.fvb = 0 ∧ t.lbr = 0 ∧ exprLpb t ≤ n

def Converts (Γ : Context) (a b : Expr) : Prop := a = b ∨ DefEq Γ.1 Γ.2 a b false

def Reduces (Γ : Context) (a b : Expr) : Prop := a = b ∨ Red Γ.1 Γ.2 a b

def HasSort (Γ : Context) (t : Expr) (u : Level) : Prop :=
  ∃ a, Check Γ.1 Γ.2 t a ∧ Reduces Γ a (.sort u)

-- The block level and the level reached by opening the former can have
-- different syntax. The family row compares their normal forms.
def BlockLevel (terminal block : Level) : Prop :=
  terminal = block ∨ ∃ common, LNorm terminal common ∧ LNorm block common

-- rule/family.rs::Rule::annotation. Strip the first argument of a saturated wrapper
-- recursively. An under- or overapplied wrapper stays intact.
inductive Strips (annotations : Nat → Option Nat) : Expr → Expr → Prop
  | keep {e head : Expr} {args : List Expr} (spine : Spine e head args)
      (unmatched : ∀ c us, head = .const c us → annotations c ≠ some args.length) :
      Strips annotations e e
  | wrapper {e first out : Expr} {c : Nat} {us : List Level} {args : List Expr}
      (spine : Spine e (.const c us) (first :: args))
      (arity : annotations c = some (first :: args).length) (inner : Strips annotations first out) :
      Strips annotations e out

-- The first expression of Opens is the current cursor. Raw constructor
-- telescopes expose each Pi syntactically. Former telescopes
-- may first reduce the cursor to a Pi. Keep the actual domain for the
-- universe comparison and the carried annotation for the opened body.
inductive Opens (annotations : Nat → Option Nat) (Γ : Context) (raw : Bool) : Nat → Expr → List Expr → List Expr → Expr → Prop
  | nil (t : Expr) (closed : t.lbr = 0) : Opens annotations Γ raw 0 t [] [] t
  | pi {t A X B body z : Expr} {d shared : Nat} {xs ds : List Expr}
      (head : t = .pi A B ∨ (raw = false ∧ Red Γ.1 Γ.2 t (.pi A B)))
      (stripped : shared = 0 → Strips annotations A X)
      (annotation : Converts Γ A X)
      -- added: the carried binder annotation is itself a type in the current context.
      (typed : A = X ∨ ∃ u, HasSort Γ X u)
      (fresh : t.fvb ≤ d ∧ (Expr.pi A B).fvb ≤ d)
      (variableScope : CoreSoundness.StoreScoped (fun _ => True) (.fvar d X))
      (closed : t.lbr = 0)
      (inst : Inst B [.fvar d X] 0 body) (tail : Opens annotations Γ raw (shared-1) body xs ds z) :
      Opens annotations Γ raw shared t (.fvar d X :: xs) (A :: ds) z

def apps (head : Expr) (xs : List Expr) : Expr := xs.foldl .app head

def universes (n shift : Nat) : List Level := (List.range n).map fun i => .param (shift+i)

-- One entry of the ordered list of constructors. An erasable field of an
-- unindexed family must itself live in Prop.
structure PlainConstructor (annotations : Nat → Option Nat) (ΓF ΓR : Context) (b : Block) (m : Member) (c : Constructor)
    (params pre : List Expr) (motive minor : Expr) (result : Level) (erasable : Bool) : Prop where
  formed : ∃ u, HasSort ΓF c.type u
  shape : ∃ (shifted : Expr) (fields pdoms domains : List Expr) (minorDepth : Nat) (minorType : Expr)
      (sorts : List Level),
    let us := universes b.numUniverses b.large.toNat
    let ctorApp := apps (.const c.index us) (params ++ fields)
    let target := apps (.const m.former.index us) params
    let recHead := Expr.const m.recursor.index (universes (b.numUniverses+b.large.toNat) 0)
    LInst c.type us shifted ∧ Opens annotations ΓF true params.length shifted (params ++ fields) (pdoms ++ domains) target ∧
    pdoms.length = params.length ∧ fields.length = c.numFields ∧ LocalsAfter fields (arrayFvb pre) ∧
    (∀ a ∈ pdoms ++ domains, Occurs a [.const m.former.index []] false) ∧
    domains.length = sorts.length ∧ (∀ (i : Nat) a l, domains[i]? = some a → sorts[i]? = some l →
      HasSort ΓF a l ∧ (Zero result ∨ Leq l result)) ∧
    erasable = sorts.all Level.isZero ∧ minor = .fvar minorDepth minorType ∧
    ClosePi Abs (.app motive ctorApp) fields minorType ∧
    CloseLam Abs (apps minor fields) (pre ++ fields) c.rhs ∧
    ∃ shiftedRhs tail reduct actual expected,
      LInstS c.rhs (universes (b.numUniverses+b.large.toNat) 0) shiftedRhs ∧
      LamTail shiftedRhs (pre ++ fields).length tail ∧ Inst tail (pre ++ fields).reverse 0 reduct ∧
      Infer ΓR.1 ΓR.2 (.app (apps recHead pre) ctorApp) expected ∧
      Infer ΓR.1 ΓR.2 reduct actual ∧ Converts ΓR actual expected

-- Positivity at this level is the plain-field case: there is no recursive
-- occurrence and hence no induction hypothesis or recursive call.
structure PlainMember (roles : Roles) (annotations : Nat → Option Nat) (before : Context) (b : Block) (m : Member) : Prop where
  single : b.members = [m]
  nonrecursive : b.recursive = false
  indexFree : m.numIndices = 0
  formed : ∃ u, HasSort before m.former.type u
  independent : Occurs m.former.type [.const m.former.index []] false
  shape : ∃ (result blockLevel : Level) (params pdoms minors : List Expr) (motiveDepth majorDepth : Nat)
      (shifted terminal : Expr) (erasure : List Bool),
    let us := universes b.numUniverses b.large.toNat
    let majorType := apps (.const m.former.index us) params
    let motive := Expr.fvar motiveDepth (.pi majorType (.sort (if b.large then .param 0 else .zero)))
    let pre := params ++ motive :: minors
    let major := Expr.fvar majorDepth majorType
    let ΓF := withTypes before b roles b.formers
    let ΓR := withTypes before b roles b.entries
    params.length = b.numParams ∧ LocalsAfter (pre ++ [major]) 0 ∧
    LInst m.former.type us shifted ∧ Opens annotations ΓF false 0 shifted params pdoms terminal ∧
    Reduces ΓF terminal (.sort result) ∧
    BlockLevel result blockLevel ∧
    b.large = (positive blockLevel || m.ctors.isEmpty || (m.ctors.length == 1 && erasure.all id)) ∧
    m.isK = (blockLevel.isZero && m.ctors.length == 1 && m.ctors.all (fun c => c.numFields == 0)) ∧
    minors.length = m.ctors.length ∧ erasure.length = m.ctors.length ∧
    (∀ (i : Nat) c x flag, m.ctors[i]? = some c → minors[i]? = some x → erasure[i]? = some flag →
      PlainConstructor annotations ΓF ΓR b m c params pre motive x blockLevel flag) ∧
    ClosePi Abs (.app motive major) (pre ++ [major]) m.recursor.type ∧
    ∃ u, Check ΓR.1 ΓR.2 m.recursor.type (.sort u)

inductive FamilyStep (roles : Roles) (annotations : Nat → Option Nat) (before : Context) (b : Block) : Context → Prop
  | plain (m : Member)
      (family : PlainMember roles annotations (withColumns before b roles) b m)
      (indexNames : (b.entries.map (·.constant.index)).Nodup)
      (declNames : (b.entries.map (·.constant.name)).Nodup)
      (recName : m.recursor.name = .str m.former.name "rec")
      -- declaration_expr checks closed types and their universe arity (store.rs:123–127,476).
      (types : ∀ e ∈ b.entries, Closed e.universes e.constant.type)
      -- Closing the generated equations supplies the closed bodies (rule/family.rs:1095–1101).
      (bodies : ∀ c ∈ m.ctors, Closed (b.numUniverses+b.large.toNat) c.rhs) :
      FamilyStep roles annotations before b (published roles before b)

end VLean.Core.Families
