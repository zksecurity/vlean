import Proof.Families.DirectAccess
import Proof.Families.Recursor
import ConLeche.Model.Inductives.GenClsData

set_option autoImplicit false
namespace VLean.Core.Families
open VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.SetTheory.Tower

variable {V : Type _} [ConLeche.SetTheory V]

noncomputable def directIH (fs : List V) : GenIh V :=
  ⟨0,0,.nil,fun _ => [],fun _ => fs.getD 0 empty⟩

noncomputable def directCallData (recursive : Nat → Bool) (j : Nat) (fs : List V) : List (GenIh V) :=
  if recursive j then [directIH fs] else []

noncomputable def directRecursorFamily {E : ConLeche.Env} (m : EnvModel V E)
    (D : LfpDatum V) (recorded : D ∈ m.lfpBlocks) (member : 0 < D.k)
    (ψ : ConLeche.Name → Nat) (type : ConLeche.Expr) (ℓ : Nat) (recursive : Nat → Bool) :
    GenFam V m.M 1 (fun _ => D.nP + 1 + D.nctors 0) :=
  { plainRecursorFamily m D recorded member ψ type ℓ with
    ihd := fun _ _ j fs => directCallData recursive j fs }

/-- The recursive calls of a direct recursor have exactly one argument
from the hole of the constructor's field. This gives genuine fixed-point
induction, including at a proof-valued least fixed point. -/
theorem directClassInd {E : ConLeche.Env} (m : EnvModel V E)
    (D : LfpDatum V) (recorded : D ∈ m.lfpBlocks) (member : 0 < D.k)
    (ψ : ConLeche.Name → Nat) (type : ConLeche.Expr) (ℓ : Nat) (recursive : Nat → Bool) (xs : List V)
    (np : D.nP = 0) (ni : D.nIdx 0 = 0)
    (self : ∀ Y, InTupleSpace (D.w ψ) D.N (D.idx ψ []) Y →
      ∀ j t fs, recursive j = true → D.HFits ψ [] Y t 0 j fs →
      fs.getD 0 empty ∈ˢ app (Y 0) (unitAt (D.u 0 ψ))) :
    let G := directRecursorFamily m D recorded member ψ type ℓ recursive
    G.C.ClassInd 1 (G.call xs) xs := by
  intro G
  let ps := fun xs : List V => xs.take D.nP
  change (TgtCls.single D ψ ps (fun _ => 0) (fun _ _ => True)).ClassInd 1 (G.call xs) xs
  apply TgtCls.classInd_single G.ok
  intro Y hy _ c hc live t _ j fs fit v pred
  obtain rfl : c = 0 := by omega
  obtain ⟨_,q,hq,bs,hbs,rfl⟩ := mem_famPred.mp pred
  change q ∈ directCallData recursive j fs at hq
  have yes : recursive j = true := by
    cases e : recursive j
    · simp [directCallData,e] at hq
    · rfl
  have hit : q ∈ [directIH fs] := by simpa [directCallData,yes] using hq
  obtain rfl := List.mem_singleton.mp hit
  have emp : ps xs = [] := by simp [ps,np]
  have atField := self Y (emp ▸ hy) j t fs yes (emp ▸ fit)
  have root := (directEmptyIndex D ψ [] Y ni).1
  have inIndex : (unitAt (D.u 0 ψ) : V) ∈ˢ D.idx ψ (xs.take D.nP) 0 := by
    change _ ∈ˢ D.idx ψ (ps xs) 0
    rw [emp]; exact root
  refine ⟨0,unitAt (D.u 0 ψ),fs.getD 0 empty,by decide,live,inIndex,atField,?_⟩
  change tagged 0 (ptAt (D.u 0 ψ) (mkTower [])) (fs.getD 0 empty) =
    tagged 0 (unitAt (D.u 0 ψ)) (fs.getD 0 empty)
  rfl

end VLean.Core.Families
