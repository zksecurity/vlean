/-
Interprets specifies how a con-leche model represents an admission history.
Evaluations use positional universe arguments and an empty variable assignment.
Sequential asks for an axiom value in each interpretation of the prefix that
respects earlier choices, with a satisfiable continuation for that value.
PublishedTypes expresses membership for each type published by the context.
-/
import Spec.Rules.Admitted
import Spec.CoreSoundness.Agreements.Environment
import ConLeche.Model.Env.EnvModel

set_option autoImplicit false
namespace VLean.TermAdmission
open Core Core.Admission CoreSoundness
open ConLeche.Model ConLeche.Sem ConLeche.SetTheory

noncomputable def evaluate (V : Type _) [ConLeche.SetTheory V] (M : ConLeche.Name → List Nat → V) (n : Names)
    (ps : List ConLeche.Name) (vs : List Nat) (e : Expr) : V :=
  eval M (ConLeche.Level.assign ps vs) ConLeche.σ₀ ConLeche.ρ₀ (term (declarationNames n ps) id e)

/-- An interpretation of the earlier declarations realizes each axiom by the
given value, interprets every point body by its denotation and stores each
declared type at its assigned name. Auxiliary declarations may also be present. -/
def Interprets (V : Type _) [ConLeche.SetTheory V] (prior : List Declaration) (n : Names)
    (E : ConLeche.Env) (m : EnvModel V E) (a : Nat → List Nat → V) : Prop :=
  (∀ i name, canonical prior i = some name → name ∈ Reserved.protectedNames → n.constant i = name) ∧
  (∀ i j, n.constant i = n.constant j → i = j) ∧
  ∀ p, Declaration.point p ∈ prior →
    ∃ ci, E.find? (n.constant p.index) = some ci ∧ ci.toConstantVal.levelParams.length = p.universes ∧
      ci.toConstantVal.type = term (declarationNames n ci.toConstantVal.levelParams) id p.type ∧
      ∀ vs, vs.length = p.universes → m.M (n.constant p.index) vs =
        match p.value.body? with
        | none => a p.index vs
        | some v => evaluate V m.M n ci.toConstantVal.levelParams vs v

/-- Process pending declarations from oldest to newest. The prior history is
newest first, as in Interprets. Only previous axiom choices are significant. -/
def Sequential (V : Type _) [ConLeche.SetTheory V] :
    List Declaration → List Declaration → (Nat → List Nat → V) → Prop
  | [], _, _ => True
  | d :: rest, prior, a =>
    match d with
    | .point p =>
      if p.value.body?.isNone then
        ∀ n E (m : EnvModel V E), Interprets V prior n E m a →
          ∃ v : List Nat → V, (∀ ps vs, ps.Nodup → ps.length = p.universes →
            vs.length = p.universes → v vs ∈ˢ evaluate V m.M n ps vs p.type) ∧
            Sequential V rest (d :: prior) (fun i => if i = p.index then v else a i)
      else Sequential V rest (d :: prior) a

/-- Ordinary points and the four authenticated protected definitions. -/
def Covered : Declaration → Prop
  | .point p => p.name ∈ Reserved.protectedNames →
      p.name ∈ [ConLeche.Name.str .anonymous "optParam", .str .anonymous "outParam",
        .str .anonymous "semiOutParam", ConLeche.eagerReduceName]

def PublishedTypes (V : Type _) [ConLeche.SetTheory V] (Γ : Context) (n : Names)
    (E : ConLeche.Env) (m : EnvModel V E) : Prop :=
  ∀ i u t q, Γ.1.constType i u t q →
    ∃ ci, E.find? (n.constant i) = some ci ∧ ci.toConstantVal.levelParams.length = u ∧
      ci.toConstantVal.type = term (declarationNames n ci.toConstantVal.levelParams) id t ∧
      ∀ vs, vs.length = u → m.M (n.constant i) vs ∈ˢ evaluate V m.M n ci.toConstantVal.levelParams vs t

end VLean.TermAdmission
