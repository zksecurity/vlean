import Proof.Families.RecursiveRecursor

set_option autoImplicit false
namespace VLean.TermAdmission
open ConLeche (Name)
open ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.SetTheory.Tower

variable {V : Type _} [ConLeche.SetTheory V]

/-- The shared recursor prefix contains parameters, one motive per
member, and every constructor minor in member order. -/
def mutualRecursorPrefix (D : LfpDatum V) : Nat :=
  D.nP + D.k + ((List.range D.k).map D.nctors).sum

def mutualMinorOffset (D : LfpDatum V) (c : Nat) : Nat :=
  D.nP + D.k + ((List.range c).map D.nctors).sum

noncomputable def mutualRecursorFamily {E : ConLeche.Env} (m : EnvModel V E)
    (D : LfpDatum V) (recorded : D ∈ m.lfpBlocks) (ψ : Name → Nat)
    (types : Nat → ConLeche.Expr) (ℓ : Nat)
    (calls : List V → Nat → Nat → List V → List (GenIh V)) :
    GenFam V m.M D.k (fun c => mutualRecursorPrefix D + D.nIdx c) where
  C := TgtCls.single D ψ (fun xs => xs.take D.nP) id (fun _ _ => True)
  ok := ⟨fun _ _ => (m.lfp_ok D recorded).1,fun _ h => h⟩
  ℓ := ℓ
  rP := mutualRecursorPrefix D
  hrP := fun _ _ => Nat.le_add_right ..
  T := fun c => evalTele m.M ψ ConLeche.σ₀ _ ConLeche.ρ₀ (types c)
  mot := fun xs c is x => appList (xs.getD (D.nP+c) empty) (is ++ [x])
  mn := fun xs c j => xs.getD (mutualMinorOffset D c+j) empty
  ihd := calls

/-- Simultaneous fixed-point induction justifies calls to any member of
one recorded mutual block. -/
theorem mutualClassInd {E : ConLeche.Env} (m : EnvModel V E)
    (D : LfpDatum V) (recorded : D ∈ m.lfpBlocks) (ψ : Name → Nat)
    (types : Nat → ConLeche.Expr) (ℓ : Nat)
    (calls : List V → Nat → Nat → List V → List (GenIh V)) (front : List V)
    (crest : GenCallCrest (mutualRecursorFamily m D recorded ψ types ℓ calls).C D.k D ψ
      (fun xs => xs.take D.nP) calls front) :
    let G := mutualRecursorFamily m D recorded ψ types ℓ calls
    G.C.ClassInd D.k (G.call front) front := by
  intro G
  exact classInd_genCall G.ok (fun _ _ => ⟨rfl,rfl,rfl⟩) crest

/-- The same call rows place each cross-member recursive call in the
callee's carrier at its own result indices. -/
theorem mutualCallLanding {E : ConLeche.Env} (m : EnvModel V E)
    (D : LfpDatum V) (recorded : D ∈ m.lfpBlocks) (ψ : Name → Nat)
    (types : Nat → ConLeche.Expr) (ℓ : Nat)
    (calls : List V → Nat → Nat → List V → List (GenIh V)) (front : List V)
    (crest : GenCallCrest (mutualRecursorFamily m D recorded ψ types ℓ calls).C D.k D ψ
      (fun xs => xs.take D.nP) calls front) :
    let G := mutualRecursorFamily m D recorded ψ types ℓ calls
    ∀ c, c < D.k → ∀ j, j < G.C.nCt c → ∀ (i : V) (fs : List V),
      i ∈ˢ G.C.Is front c → G.C.fit front c i j fs → ∀ q ∈ calls front c j fs, q.t < D.k ∧
        ∀ bs, FitsS q.tele bs →
          tagged q.t (G.C.tupOf q.t (q.is bs)) (q.x bs) ∈ˢ unionSet D.k (G.C.Is front) (G.C.Cr front) := by
  intro G c hc j _ i fs index fit q atCall
  have live := TgtCls.live_of_mem_Is index
  have atIndex : i ∈ˢ D.idx ψ (front.take D.nP) c := TgtCls.idx_of_mem_Is index
  have sized := lfpTuple_mem (D.w ψ) D.N (D.idx ψ (front.take D.nP)) (D.Φ ψ (front.take D.nP))
  obtain ⟨target,callee,memberAt,field,values,inField⟩ := crest (D.carrier ψ (front.take D.nP)) sized
    (fun _ _ _ _ _ h => h) c hc live i atIndex j fs fit q atCall
  refine ⟨target,?_⟩
  intro bs fits
  obtain ⟨indices,applied⟩ := values bs fits
  apply tagged_mem_unionSet target (G.C.tupOf_mem_Is callee indices)
  have value := appList_mem _ inField fits
  have hole : (D.holes ψ (front.take D.nP) (D.carrier ψ (front.take D.nP))).getD q.t empty =
      D.holeVal ψ (front.take D.nP) (D.carrier ψ (front.take D.nP)) q.t := by
    rw [LfpDatum.holes,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range target,
      Option.map_some,Option.getD_some]
  change appList (fs.getD field empty) bs ∈ˢ appList
    ((D.holes ψ (front.take D.nP) (D.carrier ψ (front.take D.nP))).getD q.t empty) (q.is bs) at value
  change FitsS (D.ids q.t ψ (front.take D.nP)) (q.is bs) at indices
  rw [hole,LfpDatum.holeVal_app indices,← applied] at value
  exact value

end VLean.TermAdmission
