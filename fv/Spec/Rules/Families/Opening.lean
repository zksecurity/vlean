/- Telescope opening and wrapper stripping shared by the public family
rule. Families.lean records their link to the circuit's binder rules. -/
import Spec.Rules.Families.Block

set_option autoImplicit false
namespace VLean.Core.Families
open VLean.Core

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

abbrev Opens (annotations : Nat → Option Nat) (Γ : Context) (raw : Bool) :=
  OpensWith annotations Γ raw true

def apps (head : Expr) (xs : List Expr) : Expr := xs.foldl .app head

def universes (n shift : Nat) : List Level := (List.range n).map fun i => .param (shift+i)

end VLean.Core.Families
