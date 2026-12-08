/- The exported definition of rfl, used in actual library theorem bodies.
   LiteralAdmission expressions 2327 and 2332 carry its type and value. -/
import Proof.TermAdmission.NatModuloNamedPattern

set_option autoImplicit false
namespace VLean.TermAdmission.ExportedRfl
open Core Core.Admission Core.Families Core.Families.Example
open Core.Recursive (baseFull)
open NatAddWitness.PUnitBlock (piAt)
open EqualityElimination (lamCheck)
open NatModuloNamedPattern (eq typedEq)

private abbrev u : Level := .param 0
private abbrev A := Expr.fvar 0 (.sort u)
private abbrev a := Expr.fvar 1 A

def type (l : Level) : Expr :=
  .pi (.sort l) (.pi (.bvar 0) (eq l (.bvar 1) (.bvar 0) (.bvar 0)))

def value : Expr :=
  .lam (.sort u) (.lam (.bvar 0) (apps (.const 171 [u]) [.bvar 1,.bvar 0]))

def point (index : Nat) : Point := ⟨index,.str .anonymous "rfl",1,type u,.definition value⟩

theorem levels (l : Level) : LInstS (type u) [l] (type l) := by
  unfold type eq apps
  repeat' first
  | exact .linsts_skip _ _ rfl rfl
  | exact .lget_last [] _ _ rfl
  | apply LInstS.linsts_pi <;> try rfl
  | apply LInstS.linsts_app <;> try rfl
  | apply LInstS.linsts_const <;> try rfl
  | apply LInstS.linsts_sort <;> try rfl
  | refine LInstAS.linstas_snoc [] [] _ _ _ (.linstas_nil _) ?_
  | apply LInstLS.linstls_param

variable {G : Context}

private theorem typeA : Core.Check G.1 G.2 A (.sort u) :=
  baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
private theorem typea : Core.Check G.1 G.2 a A :=
  baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)

theorem formed (e : G.1.constType 170 1 QuotientPackage.eqType 0) : HasSort G (type u) .zero := by
  have hit := typedEq e u typeA typea typea rfl rfl rfl
  have tail := piAt (Γ := G) (d := 1) typeA hit (.limax_zero_r _) (by decide) (by decide) rfl rfl
  exact ⟨_,piAt (Γ := G) (d := 0) (baseFull (.check_sort _ ⟨rfl,rfl⟩)) tail
    (.limax_zero_r _) (by decide) (by decide) rfl rfl,.inl rfl⟩

theorem checked (r : G.1.constType 171 1 (type u) 0) : Core.Check G.1 G.2 value (type u) := by
  have c : Core.Check G.1 G.2 (.const 171 [u]) (type u) :=
    baseFull (.check_const _ _ 0 _ _ _ rfl r (levels u) ⟨rfl,rfl⟩)
  have hA := appCheck (Γ := G) (A := .sort u) (B := .pi (.bvar 0) (eq u (.bvar 1) (.bvar 0) (.bvar 0)))
    c typeA rfl (by decide) ⟨rfl,rfl⟩
  have ha := appCheck (Γ := G) (A := A) (B := eq u A (.bvar 0) (.bvar 0))
    hA typea rfl (by decide) ⟨rfl,rfl⟩
  have inner := lamCheck (Γ := G) (D := A) (d := 1)
    (b := apps (.const 171 [u]) [A,.bvar 0]) (T := eq u A a a)
    typeA ha (by decide) ⟨rfl,rfl⟩ (by simp [agrees,eq,apps]) (by decide)
  exact lamCheck (Γ := G) (D := .sort u) (d := 0)
    (b := .lam (.bvar 0) (apps (.const 171 [u]) [.bvar 1,.bvar 0]))
    (T := .pi A (eq u A (.bvar 0) (.bvar 0)))
    (baseFull (.check_sort _ ⟨rfl,rfl⟩)) inner (by decide) ⟨rfl,rfl⟩
    (by simp [agrees,eq,apps]) (by decide)

theorem step {i : Nat} {auth : Point → Prop} (e : G.1.constType 170 1 QuotientPackage.eqType 0)
    (r : G.1.constType 171 1 (type u) 0) (fresh : Fresh G i) (matched : auth (point i)) :
    PointStep auth G (point i) (publishPoint G (point i)) := by
  refine .admit fresh matched ⟨rfl,rfl,by change exprLpb (type u) ≤ 1; decide⟩
    .zero (formed e) ?_ (fun _ h => nomatch h)
  intro body h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by change exprLpb value ≤ 1; decide⟩,type u,checked r,.inl rfl⟩

end VLean.TermAdmission.ExportedRfl
