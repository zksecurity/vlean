/-
Interprets specifies how a con-leche model represents an admission history.
Evaluations use positional universe arguments and an empty variable assignment.
Sequential asks for an axiom value in each interpretation of the prefix that
respects earlier choices, with a satisfiable continuation for that value.
PublishedTypes expresses membership for each type published by the context.
-/
import Spec.TermAdmission.Admitted
import Spec.CoreSoundness.Agreements.Environment
import ConLeche.Model.Env.EnvModel

set_option autoImplicit false
namespace VLean.TermAdmission
open Core Core.Admission CoreSoundness
open ConLeche.Model ConLeche.Sem ConLeche.SetTheory

noncomputable def evaluate (V : Type _) [ConLeche.SetTheory V] (M : ConLeche.Name → List Nat → V) (n : Names)
    (ps : List ConLeche.Name) (vs : List Nat) (e : Expr) : V :=
  eval M (ConLeche.Level.assign ps vs) ConLeche.σ₀ ConLeche.ρ₀ (term (declarationNames n ps) id e)

/-- The declarations identify the family members, the owner of every constructor,
and the ordered equations of every recursor. The checker computes the firing
mode when installing a recursor. -/
def StoresFamily (n : Names) (E : ConLeche.Env) (b : Families.Block) : Prop :=
  ∀ e ∈ b.entries, ∃ ci, E.find? (n.constant e.constant.index) = some ci ∧
    let cv := ci.toConstantVal
    cv.levelParams.Nodup ∧ cv.levelParams.length = e.universes ∧
    cv.type = term (declarationNames n cv.levelParams) id e.constant.type ∧
    match e.position, ci with
    | .former i, .indInfo _ caps => ∃ m, b.members[i]? = some m ∧
        caps.all = b.members.map (fun x => n.constant x.former.index) ∧
        caps.nparams = b.numParams ∧ caps.nIdx = m.numIndices ∧ caps.eta = m.eta b ∧
        caps.ctors = m.ctors.map (fun x => n.constant x.index)
    | .ctor i j, .ctorInfo _ np nf parent => ∃ m c, b.members[i]? = some m ∧ m.ctors[j]? = some c ∧
        np = b.numParams ∧ nf = c.numFields ∧ parent = n.constant m.former.index
    | .recursor i, .recInfo _ major pre k rs => ∃ m, b.members[i]? = some m ∧
        pre = b.recPrefix ∧ major = pre + m.numIndices ∧ k = m.isK ∧
        rs.map (fun r => (r.ctor, r.nfields, r.rhs)) = m.ctors.map (fun c =>
          (n.constant c.index, c.numFields, term (declarationNames n cv.levelParams) id c.rhs))
    | _, _ => False

/-- An interpretation of the earlier declarations realizes each axiom by the
given value, interprets every point body by its denotation and stores each
declared type at its assigned name. Auxiliary declarations may also be present. -/
def Interprets (V : Type _) [ConLeche.SetTheory V] (prior : List Declaration) (n : Names)
    (E : ConLeche.Env) (m : EnvModel V E) (a : Nat → List Nat → V) : Prop :=
  (∀ i name, canonical prior i = some name → name ∈ Reserved.protectedNames → n.constant i = name) ∧
  (∀ i j, n.constant i = n.constant j → i = j) ∧
  (∀ b, Declaration.family b ∈ prior → StoresFamily n E b) ∧
  (∀ q, Declaration.quotient q ∈ prior → ∃ ci, E.find? (n.constant q.index) = some ci ∧
    ConLeche.quotPinHit q.quotKind ci.toConstantVal = true ∧
    ci = ConLeche.quotAt q.quotKind ci.toConstantVal) ∧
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
    | _ => Sequential V rest (d :: prior) a

/-- Every admitted family with only unprotected entries is covered. Admission
authenticates nonrecursive Eq and Bool and recursive Nat. Quotient steps
require canonical Eq. Nested admission is not yet covered. -/
def Covered : Declaration → Prop
  | .point p => p.name ∈ Reserved.protectedNames →
      p.name ∈ [ConLeche.Name.str .anonymous "optParam", .str .anonymous "outParam",
        .str .anonymous "semiOutParam", ConLeche.eagerReduceName, ConLeche.quotSoundName]
  | .quotient _ => True
  | .family b =>
      (∀ e ∈ b.entries, e.constant.name ∉ Reserved.protectedNames) ∨
      (b.recursive = false ∧ ∃ m ∈ b.members,
        m.former.name = ConLeche.eqName ∨ m.former.name = ConLeche.boolName) ∨
      (b.recursive = true ∧ ∃ m ∈ b.members, m.former.name = ConLeche.natName)
  | .nested _ => False

def PublishedTypes (V : Type _) [ConLeche.SetTheory V] (Γ : Families.Context) (n : Names)
    (E : ConLeche.Env) (m : EnvModel V E) : Prop :=
  ∀ i u t q, Γ.1.constType i u t q →
    ∃ ci, E.find? (n.constant i) = some ci ∧ ci.toConstantVal.levelParams.length = u ∧
      ci.toConstantVal.type = term (declarationNames n ci.toConstantVal.levelParams) id t ∧
      ∀ vs, vs.length = u → m.M (n.constant i) vs ∈ˢ evaluate V m.M n ci.toConstantVal.levelParams vs t

end VLean.TermAdmission
