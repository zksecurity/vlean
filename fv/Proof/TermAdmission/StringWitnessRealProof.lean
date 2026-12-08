/- The exported body of String.ofList._proof_1. It packages the original
   list as the UTF-8 witness and uses rfl on that very encoding
   (LiteralAdmission expression 8569). -/
import Proof.TermAdmission.StringWitnessEncode
import Proof.TermAdmission.ExportedRfl

set_option autoImplicit false
namespace VLean.TermAdmission.StringWitnessRealProof
open Core Core.Admission Core.Families Core.Families.Example
open Core.Recursive (baseFull)
open Core.Families.Example.Natural (L)
open EqualityElimination (lamCheck)
open NatAddWitnessCases (fixedConst)
open StringWitness (chars valid encode)
open StringWitnessValidity (byte utfEq ctorType)

def rflSlot : Nat := 397
def rflPoint := ExportedRfl.point rflSlot
def body : Expr :=
  .lam chars (apps (.const 205 []) [encode (.bvar 0),.bvar 0,
    apps (.const rflSlot [L]) [byte,encode (.bvar 0)]])
def point : Point :=
  ⟨396,StringWitnessEncode.proofName,0,StringWitnessEncode.proofType,.theoremDecl body⟩

structure Reads (G : Context) : Prop where
  valid : StringWitnessEncode.Validation G
  bytes : G.1.constType 203 0 (.sort L) 0
  ctor : G.1.constType 205 0 ctorType 0
  refl : G.1.constType rflSlot 1 (ExportedRfl.type (.param 0)) 0

private abbrev x := Expr.fvar 0 chars
private abbrev bytes := encode x

private theorem checked {G : Context} (s : Reads G) :
    Core.Check G.1 G.2 body StringWitnessEncode.proofType := by
  have tx : Core.Check G.1 G.2 x chars := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have tyBytes : Core.Check G.1 G.2 byte (.sort L) := fixedConst s.bytes rfl rfl rfl
  have data : Core.Check G.1 G.2 bytes byte :=
    appCheck (Γ := G) (A := chars) (B := byte) (fixedConst s.valid.encoded rfl rfl rfl) tx
      rfl (by decide) ⟨rfl,rfl⟩
  have reflHead : Core.Check G.1 G.2 (.const rflSlot [L]) (ExportedRfl.type L) :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.refl (ExportedRfl.levels L) ⟨rfl,rfl⟩)
  have reflBytes := appCheck (Γ := G) (A := .sort L)
    (B := .pi (.bvar 0) (NatModuloNamedPattern.eq L (.bvar 1) (.bvar 0) (.bvar 0)))
    reflHead tyBytes rfl (by decide) ⟨rfl,rfl⟩
  have reflValue : Core.Check G.1 G.2 (apps (.const rflSlot [L]) [byte,bytes]) (utfEq x bytes) :=
    appCheck (Γ := G) (A := byte) (B := NatModuloNamedPattern.eq L byte (.bvar 0) (.bvar 0))
      reflBytes data rfl (by decide) ⟨rfl,rfl⟩
  have c1 := appCheck (Γ := G) (A := byte)
    (B := .pi chars (.pi (utfEq (.bvar 0) (.bvar 1)) (valid (.bvar 2))))
    (fixedConst s.ctor rfl rfl rfl) data rfl (by decide) ⟨rfl,rfl⟩
  have c2 := appCheck (Γ := G) (A := chars) (B := .pi (utfEq (.bvar 0) bytes) (valid bytes))
    c1 tx rfl (by decide) ⟨rfl,rfl⟩
  have c3 := appCheck (Γ := G) (A := utfEq x bytes) (B := valid bytes)
    c2 reflValue rfl (by decide) ⟨rfl,rfl⟩
  exact lamCheck (Γ := G) (d := 0) (D := chars) (T := valid bytes)
    (b := apps (.const 205 []) [encode (.bvar 0),.bvar 0,
      apps (.const rflSlot [L]) [byte,encode (.bvar 0)]])
    (StringWitnessEncode.typeChars s.valid.list s.valid.char) c3
    (by decide) ⟨rfl,rfl⟩ (by simp [agrees,valid,encode]) (by decide)

theorem step {G : Context} {auth : Point → Prop} (s : Reads G)
    (fresh : Fresh G 396) (matched : auth point) : PointStep auth G point (publishPoint G point) := by
  refine .admit fresh matched ⟨rfl,rfl,by decide⟩ .zero (StringWitnessEncode.proofFormed s.valid)
    ?_ (fun _ _ => rfl)
  intro v h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by decide⟩,StringWitnessEncode.proofType,checked s,.inl rfl⟩

end VLean.TermAdmission.StringWitnessRealProof
