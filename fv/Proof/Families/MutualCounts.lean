import Proof.Families.MutualBlock

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model

/-- Constructor entries keep the member and constructor declaration order. -/
theorem Block.constructorCount (b : Block) :
    b.constructors.length = (b.members.map (fun m => m.ctors.length)).sum := by
  simp only [Block.constructors,List.length_flatMap,List.length_map,List.length_zipIdx]
  have same : b.members.zipIdx.map (fun p => p.1.ctors.length) = b.members.map (fun m => m.ctors.length) := by
    calc
      _ = (b.members.zipIdx.map Prod.fst).map (fun m => m.ctors.length) := by rw [List.map_map]; rfl
      _ = _ := by rw [List.zipIdx_map_fst]
  rw [same]

theorem mutualBlock_memberCount (b : Block) (n : Names) (normalized : Nat → ConLeche.Expr)
    (result : ConLeche.Level) : (mutualBlock b n normalized result).k = b.members.length := by
  simp [mutualBlock,ConLeche.BlockShape.k]

theorem mutualBlock_constructorCounts (b : Block) (n : Names) (normalized : Nat → ConLeche.Expr)
    (result : ConLeche.Level) {V : Type _} [ConLeche.SetTheory V]
    (M : ConLeche.Name → List Nat → V) (isorts : List (List ConLeche.Level)) :
    let D := (BlockData.ofRun M (mutualBlock b n normalized result) isorts).toLfp
    (List.range D.k).map D.nctors = b.members.map (fun m => m.ctors.length) := by
  intro D
  have count : D.k = b.members.length := mutualBlock_memberCount b n normalized result
  apply List.ext_getElem
  · simp [count]
  · intro i hi hj
    have bound : i < b.members.length := by simpa [count] using hi
    simp only [List.getElem_map,List.getElem_range]
    change (blkMem (mutualBlock b n normalized result) i).ctors.length = b.members[i].ctors.length
    rw [mutualBlock_memberAt b n normalized result ⟨i,bound⟩]
    simp

theorem mutualBlock_prefix (b : Block) (n : Names) (normalized : Nat → ConLeche.Expr)
    (result : ConLeche.Level) {V : Type _} [ConLeche.SetTheory V]
    (M : ConLeche.Name → List Nat → V) (isorts : List (List ConLeche.Level)) :
    mutualRecursorPrefix (BlockData.ofRun M (mutualBlock b n normalized result) isorts).toLfp = b.recPrefix := by
  unfold mutualRecursorPrefix
  rw [mutualBlock_constructorCounts b n normalized result M isorts]
  change b.numParams+(mutualBlock b n normalized result).k+_ = _
  rw [mutualBlock_memberCount,← Block.constructorCount]
  rfl

theorem mutualBlock_minorOffset (b : Block) (n : Names) (normalized : Nat → ConLeche.Expr)
    (result : ConLeche.Level) {V : Type _} [ConLeche.SetTheory V]
    (M : ConLeche.Name → List Nat → V) (isorts : List (List ConLeche.Level))
    (i : Nat) (bound : i ≤ b.members.length) :
    mutualMinorOffset (BlockData.ofRun M (mutualBlock b n normalized result) isorts).toLfp i =
      b.numParams+b.members.length+((b.members.take i).map (fun m => m.ctors.length)).sum := by
  let D := (BlockData.ofRun M (mutualBlock b n normalized result) isorts).toLfp
  have count : D.k = b.members.length := mutualBlock_memberCount b n normalized result
  have front :=  congrArg (List.take i) (mutualBlock_constructorCounts b n normalized result M isorts)
  rw [← List.map_take,List.take_range,count,Nat.min_eq_left bound,← List.map_take] at front
  change b.numParams+D.k+((List.range i).map D.nctors).sum = _
  rw [count,front]

end VLean.Core.Families
