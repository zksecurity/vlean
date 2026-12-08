import Proof.Families.TreeExample
import Proof.Families.SingleBlock
import Proof.Families.RecursiveFunctionAccess

set_option autoImplicit false
namespace VLean.Core.Families.Example.FunctionTree
open CoreSoundness ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.SetTheory.Tower

/-- This carrier uses the actual function-field declaration. Its domain
is the value of the earlier unprotected tag constant. -/
def shape (n : Names) : ConLeche.BlockShape := singleBlock block member n
  (member.former.translate n []).type (.succ .zero)

private def hole : ConLeche.Expr := .fvar 0 (.sort .zero)

theorem nodeCrest (n : Names) (apart : n.constant 4 ≠ n.constant 0) : blkCrest (shape n) 0 0 =
    .forallE (.forallE (.const (n.constant 0) []) hole) hole := by
  simp [blkCrest,blkCtor,blkMem,shape,singleBlock,member,ctor,block,Constant.translate,Constructor.toConstant,
    familyFormals,term,tree,fieldType,tag,hole,ConLeche.nestCanonCrest,ConLeche.nestCanonSub,
    ConLeche.BlockShape.memberNames,ConLeche.BlockShape.lps,declarationNames,
    ConLeche.instPisWith,ConLeche.nestPhs,ConLeche.Expr.replaceApps,ConLeche.Expr.appHole?,
    ConLeche.Expr.phApp?,apart,Ne.symm apart]

variable {V : Type _} [ConLeche.SetTheory V]

theorem nodeFields (n : Names) (apart : n.constant 4 ≠ n.constant 0) (M : ConLeche.Name → List Nat → V)
    (φ : ConLeche.Name → Nat) (X : Nat → V) :
    let d := BlockData.ofRun M (shape n) [[]]
    d.fields φ 0 0 [] (d.toLfp.holes φ [] X) =
      .cons (piV (M (n.constant 0) []) fun _ => app (X 0) (unitAt 0)) fun _ => .nil := by
  intro d
  change evalTele M φ (crestVal [] (d.toLfp.holes φ [] X)) 1 ConLeche.ρ₀
    (blkCrest (shape n) 0 0) = _
  rw [nodeCrest n apart]
  simp only [evalTele,eval_forallE,eval_const,eval_fvar,hole]
  have root : crestVal [] (d.toLfp.holes φ [] X) 0 = app (X 0) (unitAt 0) := rfl
  rw [root]
  rfl

private theorem indexMember (n : Names) (M : ConLeche.Name → List Nat → V)
    (φ : ConLeche.Name → Nat) :
    let D := (BlockData.ofRun M (shape n) [[]]).toLfp
    (unitAt 0 : V) ∈ˢ D.idx φ [] 0 := by
  intro D
  change (unitAt 0 : V) ∈ˢ towerSet 0 TeleS.nil
  rw [towerSet_nil]
  exact unitAt_mem_unitSetAt _

/-- At the root, a candidate frame's hole is a type in the block universe. -/
private theorem rootSmall (n : Names) (M : ConLeche.Name → List Nat → V)
    (φ : ConLeche.Name → Nat) (σ τ : Nat → V)
    (related : liftRel 0 1 [] [] ((BlockData.ofRun M (shape n) [[]]).toLfp.accRel φ []) σ τ) :
    σ 0 ∈ˢ (univ 1 : V) ∧ τ 0 ∈ˢ (univ 1 : V) := by
  obtain ⟨hs,hs',⟨X,Y,sizedX,sizedY,rfl,rfl⟩,rfl,rfl⟩ := related
  constructor
  · change app (X 0) (unitAt 0) ∈ˢ (univ 1 : V)
    exact famSpace_app_univ (sizedX 0 (Nat.zero_lt_succ _)) (indexMember n M φ)
  · change app (Y 0) (unitAt 0) ∈ˢ (univ 1 : V)
    exact famSpace_app_univ (sizedY 0 (Nat.zero_lt_succ _)) (indexMember n M φ)

/-- The actual function-tree carrier has accessible constructor fibres.
The support bound ranges over Tag, rather than over a finite list of
recursive arguments. -/
theorem accessible (n : Names) (apart : n.constant 4 ≠ n.constant 0)
    (M : ConLeche.Name → List Nat → V) (φ : ConLeche.Name → Nat)
    (tagType : M (n.constant 0) [] ∈ˢ (univ 1 : V)) :
    let D := (BlockData.ofRun M (shape n) [[]]).toLfp
    ∃ B, SmallAt (D.w φ) B ∧ D.FitAcc φ [] B := by
  let d := BlockData.ofRun M (shape n) [[]]
  let D := d.toLfp
  let A := M (n.constant 0) []
  let input : (Nat → V) → V := fun _ => A
  let target : (Nat → V) → V := holeAppF 0 []
  let Dom : Nat → Nat → Nat → (Nat → V) → V := fun _ _ _ => piF 1 input target
  let bound : Nat → Nat → Nat → (Nat → V) → V := fun _ _ _ => piBoundF 1 1 input (fun _ => unitSet)
  let ctx : ConLeche.NestCtx := ⟨[n.constant 4],[],0,[0],[],.succ .zero,fun _ => none,[]⟩
  let R : FrameRel V := liftRel 0 1 [] [] (D.accRel φ [])
  have rootRelation : HoleRelA (D.w φ) ctx []
      (fun σ => ∃ X, InTupleSpace (D.w φ) D.N (D.idx φ []) X ∧
        σ = blockFrame D.nP D.k [] (D.holes φ [] X) []) R :=
    D.holeRelAS_accRel (by change 1 ≤ 1; omega) rfl rfl (fun t ht => by
      have zero : t = 0 := by change t < 1 at ht; omega
      subst t; rfl)
  have targets : ∀ i count, HoleQ ctx [] i count → i < 1 := by
    intro i count q
    have := holeQS_lt q
    change 0 ≤ i ∧ i < 1 at this
    exact this.2
  have atTarget : HoleQ ctx [] 0 0 := .inl ⟨0,by change 0 < 1; omega,rfl,rfl⟩
  have typed : FibTyOnF R 1 input target := by
    intro σ τ related
    have pair := rootSmall n M φ σ τ related
    constructor
    · intro x _
      change IsTy (setF σ 1 x 0)
      simpa [setF] using IsTy_of_mem_univ pair.1
    · intro x _
      change IsTy (setF τ 1 x 0)
      simpa [setF] using IsTy_of_mem_univ pair.2
  have inputs : RecursivePiInputs R (fun _ => False) 1 [input] target :=
    ⟨fun _ _ _ => rfl,InvOnF.const _ _,typed,trivial⟩
  obtain ⟨acc,size,_,_⟩ := recursiveFunctionAccessible 1 1 (HoleQ ctx []) R (fun _ => False)
    [input] 0 [] inputs targets atTarget (by simp) (fun hw => rootRelation.ptFree hw)
  have memberZero (c : Nat) (hc : c < D.N) : c = 0 := by change c < 1 at hc; omega
  have ctorZero (j : Nat) (hj : j < D.nctors 0) : j = 0 := by change j < 1 at hj; omega
  apply D.fitAcc_of_teleAccF (Q := HoleQ ctx []) (by change 1 ≤ 1; omega) Dom ?_ (fun _ _ _ => false) bound ?_ ?_
    (fun i count q => D.holeQS_root (ctx := ctx) rfl rfl (fun t ht => by
      have zero : t = 0 := by change t < 1 at ht; omega
      subst t; rfl) q) ?_ ?_
  · intro c hc j hj X sized
    obtain rfl := memberZero c hc
    obtain rfl := ctorZero j hj
    change TeleEq (d.fields φ 0 0 [] (D.holes φ [] X))
      (TeleS.cons (Dom 0 0 0 (blockFrame 0 1 [] (D.holes φ [] X) [])) (fun _ => TeleS.nil))
    rw [nodeFields n apart M φ X]
    apply TeleEq_cons.mpr
    exact ⟨rfl,fun _ _ => trivial⟩
  · intro c hc j hj l
    exact InvOnF.pi (InvOnF.const _ _) (InvOnF.const _ _)
  · intro c hc j hj l impossible
    contradiction
  · intro c hc j hj
    obtain rfl := memberZero c hc
    obtain rfl := ctorZero j hj
    change TeleAccF 1 (bound 0 0) (HoleQ ctx []) (Dom 0 0) 1 0 1 R
    refine ⟨acc,size,?_,trivial⟩
    intro σ τ related _
    have small := (rootSmall n M φ σ τ related).1
    apply mem_tg_of_mem_univ
    exact piV_mem_univ_same tagType (fun _ _ => small)
  · intro c hc j hj X Y _ _ fs _ _
    obtain rfl := memberZero c hc
    obtain rfl := ctorZero j hj
    have noIndices : blkIdxArgs (shape n) 0 0 = [] := by
      rw [blkIdxArgs,nodeCrest n apart]
      rfl
    change (blkIdxArgs (shape n) 0 0).map _ = (blkIdxArgs (shape n) 0 0).map _
    simp only [noIndices,List.map_nil]

end VLean.Core.Families.Example.FunctionTree
