import Proof.TermAdmission.QuotientTyping
import Proof.TermAdmission.QuotientPrefix
import Proof.TermAdmission.OrdinaryModel
import ConLeche.Model.BasisEq

set_option autoImplicit false
namespace VLean.TermAdmission.QuotientExample
open Core Core.Admission CoreSoundness
open VLean.AdmissionSoundness.QuotientPackage (Part template memberName eqType templateType templateCheckable)
open ConLeche.Model

def decl (i : Nat) (k : Part) : QuotientEntry := ⟨i,k,0,1,2⟩
def known (count i : Nat) : Option ConLeche.Name :=
  ([ConLeche.eqName,ConLeche.quotName,ConLeche.quotMkName,ConLeche.quotLiftName].take count)[i]?
def names : Names := ⟨fun i => match i with
  | 0 => ConLeche.eqName | 1 => ConLeche.quotName | 2 => ConLeche.quotMkName
  | 3 => ConLeche.quotLiftName | 4 => ConLeche.quotIndName | _ => .num .anonymous i,
  .num .anonymous⟩

private def start : Families.Context := ({empty.1 with
  constType := fun i u t _ => i = 0 ∧ u = 1 ∧ t = eqType
  slotType := fun i => if i = 0 then eqType else .sort .zero},
  {empty.2 with isInd := fun i => i == 0, universeCount := fun i => if i = 0 then 1 else 0})

private def g1 := publishQuotient start (decl 1 .former)
private def g2 := publishQuotient g1 (decl 2 .ctor)
private def g3 := publishQuotient g2 (decl 3 .lift)
private def g4 := publishQuotient g3 (decl 4 .ind)

private theorem former : QuotientStep (known 1) start (decl 1 .former) g1 := by
  apply QuotientStep.admit
  · intro u t q h; exact (by decide : _ ≠ _) h.1
  · rfl
  · rfl
  · exact ⟨0,rfl,rfl,rfl⟩
  · exact fun h => (h rfl).elim
  · intro h; cases h
  · exact ⟨_,templateCheckable .former _ (by intro h; cases h) (by intro h; exact (h rfl).elim) (by intro h; cases h)⟩
  · intro h; cases h

private theorem ctor : QuotientStep (known 2) g1 (decl 2 .ctor) g2 := by
  apply QuotientStep.admit
  · rintro u t q (h | h) <;> exact (by decide : _ ≠ _) h.1
  · rfl
  · rfl
  · exact ⟨0,.inl ⟨rfl,rfl,rfl⟩⟩
  · intro; rfl
  · intro h; cases h
  · exact ⟨_,templateCheckable .ctor _ (by intro h; cases h) (fun _ => ⟨0,.inr ⟨rfl,rfl,rfl⟩⟩)
          (by intro h; cases h)⟩
  · intro h; cases h

private theorem lift : QuotientStep (known 3) g2 (decl 3 .lift) g3 := by
  apply QuotientStep.admit
  · rintro u t q ((h | h) | h) <;> exact (by decide : _ ≠ _) h.1
  · rfl
  · rfl
  · exact ⟨0,.inl (.inl ⟨rfl,rfl,rfl⟩)⟩
  · intro; rfl
  · intro h; cases h
  · exact ⟨_,templateCheckable .lift _ (fun _ => ⟨0,.inl (.inl ⟨rfl,rfl,rfl⟩)⟩)
      (fun _ => ⟨0,.inl (.inr ⟨rfl,rfl,rfl⟩)⟩) (by intro h; cases h)⟩
  · exact fun _ => ⟨rfl,rfl,0,.inr ⟨rfl,rfl,rfl⟩⟩

private theorem indStep : QuotientStep (known 4) g3 (decl 4 .ind) g4 := by
  apply QuotientStep.admit
  · rintro u t q (((h | h) | h) | h) <;> exact (by decide : _ ≠ _) h.1
  · rfl
  · rfl
  · exact ⟨0,.inl (.inl (.inl ⟨rfl,rfl,rfl⟩))⟩
  · intro; rfl
  · intro; rfl
  · exact ⟨_,templateCheckable .ind _ (by intro h; cases h)
      (fun _ => ⟨0,.inl (.inl (.inr ⟨rfl,rfl,rfl⟩))⟩)
      (fun _ => ⟨0,.inl (.inr ⟨rfl,rfl,rfl⟩)⟩)⟩
  · intro h; cases h

private theorem nameFound (k i : Nat) (n : ConLeche.Name) (h : known k i = some n) :
    names.constant i = n := by
  unfold known at h
  rw [List.getElem?_take] at h
  split at h
  · match i with
    | 0 | 1 | 2 | 3 => exact Option.some.inj h
    | i+4 => cases h
  · cases h

private def eqEnv := eqEnv₃ ConLeche.Env.empty

private theorem startAg : Recursive.Agreements start.1 start.2 names eqEnv := by
  have envAg : EnvironmentAgreement start.1 names eqEnv := by
    constructor
    · intro _ _ _ k cls pos; change 0 = k at cls; omega
    · intros; contradiction
    · intros; contradiction
    · intros; contradiction
    · rintro _ _ _ _ ⟨pin,_⟩; contradiction
    · intros; contradiction
    · rintro _ _ _ _ ⟨rfl,rfl,rfl⟩
      exact ⟨ConLeche.eqI,rfl,rfl,by decide,rfl⟩
    · intros; contradiction
  refine ⟨envAg,⟨?_⟩,?_,⟨?_⟩,⟨?_,?_,?_,?_⟩,⟨?_⟩,?_,noLift (fun _ => rfl),noInd (fun _ => rfl)⟩
  all_goals first | (intros; contradiction) | (unfold ProjectionBodiesAgree; intros; contradiction) | (unfold RecursorKAgreement; intros; contradiction)

private theorem startOwners : OwnersTyped start := by
  constructor
  · exact fun _ _ _ _ h => ⟨_,_,_,h⟩
  all_goals intros <;> contradiction

private theorem model (V : Type _) [ConLeche.SetTheory V] :
    let E := (((eqEnv.consC ConLeche.quotA).consC ConLeche.quotMkA).consC ConLeche.quotLiftA).consC ConLeche.quotIndA
    ∃ m : EnvModel V E, Recursive.Agreements g4.1 g4.2 names E := by
  obtain ⟨_,m0,_,blocks⟩ := declBasisEq consTransport (EnvModel.empty (V := V))
    (env₃ := eqEnv) ⟨rfl,rfl,rfl,rfl⟩
  have cover := basisCover_eqK (block := ConLeche.BasisKind.eqK.decls)
    (lfpCover_empty (m := EnvModel.empty (V := V)) rfl) (by decide)
    (by exact ⟨rfl,rfl,rfl,rfl⟩) blocks
  obtain ⟨m1,_,_,c1,_,a1,o1⟩ := extendQuotient former (fun i nm h _ => nameFound 1 i nm h) rfl m0 startAg startOwners rfl rfl rfl rfl cover
  obtain ⟨m2,_,_,c2,_,a2,o2⟩ := extendQuotient ctor (fun i nm h _ => nameFound 2 i nm h) rfl m1 a1 o1 rfl rfl rfl rfl c1
  obtain ⟨m3,_,_,c3,_,a3,o3⟩ := extendQuotient lift (fun i nm h _ => nameFound 3 i nm h) rfl m2 a2 o2 rfl rfl rfl rfl c2
  obtain ⟨m4,_,_,_,_,a4,_⟩ := extendQuotient indStep (fun i nm h _ => nameFound 4 i nm h) rfl m3 a3 o3 rfl rfl rfl rfl c3
  exact ⟨m4,a4⟩

theorem witness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (g₀ g₁ g₂ g₃ g₄ : Families.Context) (n : Names) (E : ConLeche.Env) (m : EnvModel V E),
      QuotientStep (known 1) g₀ (decl 1 .former) g₁ ∧ QuotientStep (known 2) g₁ (decl 2 .ctor) g₂ ∧
      QuotientStep (known 3) g₂ (decl 3 .lift) g₃ ∧ QuotientStep (known 4) g₃ (decl 4 .ind) g₄ ∧
      E.find? (n.constant 0) = some ConLeche.eqI ∧
      (∀ i k, (i,k) ∈ [(1,.former),(2,.ctor),(3,.lift),(4,.ind)] →
        E.find? (n.constant i) = some (ConLeche.quotPin (decl i k).quotKind)) ∧
      PublishedTypes V g₄ n E m ∧ ∀ φ r, Recursive.FullClaims V g₄.1 g₄.2 n E m φ r := by
  obtain ⟨m,a⟩ := model V
  refine ⟨start,g1,g2,g3,g4,names,_,m,former,ctor,lift,indStep,rfl,?_,Ordinary.publishedTypes m a.environment,
    fun φ r => CoreSoundness.soundness V _ _ names _ m φ a r⟩
  intro i k mem
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
  rcases mem with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rfl

end VLean.TermAdmission.QuotientExample
