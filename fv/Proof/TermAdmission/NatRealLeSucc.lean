import Proof.TermAdmission.NatDivisionLtSuccReal
import Spec.ArithmeticCertificate.Data
import Proof.TermAdmission.NatDivisionLeReads

set_option autoImplicit false
namespace VLean.TermAdmission.NatRealLeSucc
open Core Core.Admission Core.Families Core.Families.Example
open Core.Recursive (baseFull)
open Core.Families.Example.Natural (N S L)
open NatAddWitnessCases (checkN checkS fixedConst)
open NatAddWitnessCases.MatchOne (piDefEq)
open EqualityElimination (lamCheck)
open NatDec (leApp)
open NatLeFamily (leAt)
open NatDivLtSucc (symm)
open NatDivisionLeReads (leEqLe)

def name : ConLeche.Name := ConLeche.natName.str "le_succ"
def declType : Expr := .pi N (leApp (.bvar 0) (.app S (.bvar 0)))
def declValue : Expr :=
  .lam N (apps (.const 67 []) [.bvar 0,.bvar 0,.app (.const 66 []) (.bvar 0)])
def point (i : Nat) : Point := ⟨i,name,0,declType,.theoremDecl declValue⟩

structure Reads (G : Context) : Prop where
  nat : NatAddWitnessCases.NatSlots G
  order : NatDivisionLeReads.Reads G
  refl : G.1.constType 66 0 NatLeFamily.reflType 0
  next : G.1.constType 67 0 NatLeFamily.stepType 0

variable {G : Context}
private def x : Expr := .fvar 0 N
private def sx : Expr := .app S x

private theorem typeX : Core.Check G.1 G.2 x N := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)

theorem formed (s : Reads G) : HasSort G declType .zero := by
  have tyS : Core.Check G.1 G.2 sx N := NatLeFamily.succChecked s.nat.succ typeX rfl
  exact ⟨_,piCheck (Γ := G) (A := N) (B := leApp (.bvar 0) (.app S (.bvar 0)))
    (checkN s.nat) (NatDec.typeLe s.order.typing typeX tyS rfl rfl) (.limax_zero_r _) rfl,.inl rfl⟩

theorem checked (s : Reads G) :
    ∃ T, Core.Check G.1 G.2 declValue T ∧ Converts G T declType := by
  have refl := appCheck (Γ := G) (A := N) (B := leAt (.bvar 0) (.bvar 0))
    (fixedConst s.refl rfl rfl rfl) typeX rfl (by decide) ⟨rfl,rfl⟩
  have a := appCheck (Γ := G) (A := N) (B := .pi N (.pi (leAt (.bvar 1) (.bvar 0))
    (leAt (.bvar 2) (.app S (.bvar 1))))) (fixedConst s.next rfl rfl rfl) typeX rfl (by decide)
    ⟨rfl,rfl⟩
  have b := appCheck (Γ := G) (A := N) (B := .pi (leAt x (.bvar 0)) (leAt x (.app S (.bvar 1))))
    a typeX rfl (by decide) ⟨rfl,rfl⟩
  have c := appCheck (Γ := G) (A := leAt x x) (B := leAt x sx)
    b refl rfl (by decide) ⟨rfl,rfl⟩
  have l := lamCheck (Γ := G) (d := 0) (D := N) (T := leAt x sx)
    (b := apps (.const 67 []) [.bvar 0,.bvar 0,.app (.const 66 []) (.bvar 0)])
    (checkN s.nat) c (by decide) ⟨rfl,rfl⟩
    (by simp [agrees,x,sx,N,S,leAt,NatLeFamily.F]) (by decide)
  refine ⟨_,l,.inr (piDefEq (d := 0) (mode := false) (by decide) (by decide)
    (by decide) (by decide) rfl rfl ?_)⟩
  exact symm (leEqLe s.order (x := x) (y := sx) rfl rfl) rfl rfl

theorem step {i : Nat} {auth : Point → Prop} (s : Reads G) (fresh : Fresh G i)
    (matching : auth (point i)) : PointStep auth G (point i) (publishPoint G (point i)) := by
  refine .admit fresh matching ⟨rfl,rfl,by change exprLpb declType ≤ 0; decide⟩ .zero (formed s)
    ?_ (fun _ _ => rfl)
  intro body h
  obtain rfl := Option.some.inj h
  obtain ⟨t,ck,cnv⟩ := checked s
  exact ⟨⟨rfl,rfl,by change exprLpb declValue ≤ 0; decide⟩,t,ck,cnv⟩

private def sourceNames : CoreSoundness.Names := ⟨fun i => match i with
  | 0 => ConLeche.natName
  | 2 => ConLeche.natSuccName
  | 66 => ConLeche.natName.str "le" |>.str "refl"
  | 67 => ConLeche.natName.str "le" |>.str "step"
  | 79 => (ConLeche.Name.str .anonymous "LT").str "lt"
  | 74 => (ConLeche.Name.str .anonymous "LE").str "le"
  | 75 => .str .anonymous "instLENat"
  | _ => .num .anonymous i,.num .anonymous⟩

set_option maxRecDepth 100000 in
example :
    ArithmeticCertificateData.declarations.find? (fun d => d.names.contains name) =
      some (inputPoint sourceNames (point 942)) := by decide

end VLean.TermAdmission.NatRealLeSucc
