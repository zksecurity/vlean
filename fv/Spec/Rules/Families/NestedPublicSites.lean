/-
Literal container discovery for the planned public nested rule. The current
Rust circuit still uses private compilation. This restriction applies only
to constructors of the block being declared, before any head reduction.
Specialised constructors of an earlier container are checked separately.
-/
import Spec.Rules.Families.NestedPublicWalk

set_option autoImplicit false
namespace VLean.Core.Families.Nested.PublicCheck

/-- A recursive field exposes its family or free-variable head literally.
A Pi domain cannot contain a member occurrence. No beta, let or definition
unfolding can expose a container at this site, with one exception: a `let`
whose body is its own bound variable and whose value has a container head.
The kernel's discovery replaces that closed value in place, so the identity
`let` is as literal as the value; a `let` whose body mentions the variable
(`let X := T; List X`) has a loose variable in the application and is not. -/
def literalSite (ctx : ConLeche.NestCtx) : Nat → Nat → ConLeche.Expr → Bool
  | 0, _, _ => false
  | fuel + 1, depth, e =>
    if !e.nestOcc ctx.names ctx.nP (ctx.hiAt 0) then true
    else match e with
      | .forallE domain body =>
        !domain.nestOcc ctx.names ctx.nP (ctx.hiAt 0) &&
          literalSite ctx fuel (depth + 1) (body.instantiate1 (.fvar depth domain))
      | .letE _ value (.bvar 0) => match value.getAppFn with
        | .const name _ => match ctx.find? name with
          | some (.indInfo _ _) => true
          | _ => false
        | _ => false
      | _ => match e.getAppFn with
        | .fvar _ _ => true
        | .const name _ => match ctx.find? name with
          | some (.indInfo _ _) => true
          | _ => false
        | _ => false

/-- All declared fields are checked after literal parameter/hole replacement
and syntactic telescope opening. The finite site fuel is a witness; it
cannot introduce a normalization step. -/
def RootSites (p : ConLeche.BlockShape) (ctx : ConLeche.NestCtx)
    (holes : List ConLeche.Expr) : Prop :=
  ∀ cs ∈ p.memberCtors, ∀ ctor ∈ cs, ∃ crest fields rest fuel,
    ConLeche.nestCrest ctx.names (ctx.lps.map .param) ctx.params holes
      (ctor.1.type.instantiateLevelParams ctor.1.levelParams (ctx.lps.map .param)) = some crest ∧
    ConLeche.openPisAtFvars ctor.2 crest (ctx.hiAt 0) = some (fields, rest) ∧
    ∀ (i : Nat) field, fields[i]? = some field →
      literalSite ctx fuel (ctx.hiAt 0 + i) field.fvarTypeD = true

end VLean.Core.Families.Nested.PublicCheck
