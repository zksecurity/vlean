import Proof.Families.DirectRecursiveBranches
import Proof.Families.FiredConstructor

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.SetTheory.Tower

variable {V : Type _} [ConLeche.SetTheory V]

/-- At a fired direct equation the recorded constructor gives the graph's
decoding. The computed RHS is the selected minor applied to the fields
and the graph values of the branch's recursive calls. -/
theorem directRecursiveGraph {ann Γ b member} {o : FormerOpening ann Γ b member}
    {j : Fin member.ctors.length} (single : b.members = [member])
    (np : b.numParams = 0) (ni : member.numIndices = 0)
    (n : Names) {E : ConLeche.Env} (m : EnvModel V E)
    (M₀ : ConLeche.Name → List Nat → V)
    (recorded : (BlockData.ofRun M₀ (o.blockShape n) [[]]).toLfp ∈ m.lfpBlocks)
    (recursive : Nat → Bool)
    (ψ : ConLeche.Name → Nat) (xs fs : List V) (x rhs : V)
    (hx : xs.length = b.recPrefix) (hf : fs.length = member.ctors[j].numFields)
    (fired : x = appList (m.M (n.constant member.ctors[j].index) ((familyFormals b.numUniverses).map ψ)) fs)
    (formed : WellDenoted m.M ψ ConLeche.σ₀ ConLeche.ρ₀ (member.recursor.translate n b.recFormals).type)
    (fitR : FitsS (teleS m.M ψ (b.recPrefix+1) (member.recursor.translate n b.recFormals).type) (xs ++ [x]))
    (fitC : FitsS (teleS m.M ψ fs.length (member.ctors[j].toConstant.translate n (familyFormals b.numUniverses)).type) fs)
    (read : let D := (BlockData.ofRun M₀ (o.blockShape n) [[]]).toLfp
      FitsS (teleS m.M ψ fs.length (member.ctors[j].toConstant.translate n (familyFormals b.numUniverses)).type) fs →
        FitsS (D.fields ψ 0 j [] (D.holes ψ [] (D.carrier ψ []))) fs)
    (indices : blkIdxArgs (o.blockShape n) 0 j = [])
    {ds : List ConLeche.Expr} {body : ConLeche.Expr}
    (major : (member.recursor.translate n b.recFormals).type.stripPis b.recPrefix = some (ds,.forallE
      (.const (n.constant member.former.index) ((familyFormals b.numUniverses).map .param)) body))
    (split : (directRecursorFamily m _ recorded (Nat.zero_lt_succ _) ψ
      (member.recursor.translate n b.recFormals).type (b.motiveUniverse n ψ) recursive).Split)
    (callFit : recursive j = true →
      FitsS ((directRecursorFamily m _ recorded (Nat.zero_lt_succ _) ψ
        (member.recursor.translate n b.recFormals).type (b.motiveUniverse n ψ) recursive).T 0)
        (xs ++ [fs.getD 0 empty]))
    (compute :
      let G := directRecursorFamily m _ recorded (Nat.zero_lt_succ _) ψ
        (member.recursor.translate n b.recFormals).type (b.motiveUniverse n ψ) recursive
      appList rhs (xs ++ fs) = appList (xs.getD (1+j.val) empty) (fs ++
        if recursive j then [appList ((G.fam split).leaf 0) (xs ++ [fs.getD 0 empty])] else [])) :
    let G := directRecursorFamily m _ recorded (Nat.zero_lt_succ _) ψ
      (member.recursor.translate n b.recFormals).type (b.motiveUniverse n ψ) recursive
    appList ((G.fam split).leaf 0) (xs ++ [x]) = appList rhs (xs ++ fs) := by
  intro G
  let D := (BlockData.ofRun M₀ (o.blockShape n) [[]]).toLfp
  let cv := member.recursor.translate n b.recFormals
  have nc : D.nctors 0 = member.ctors.length := o.countCtors n
  have num : D.nP+1+D.nctors 0 = b.recPrefix := by
    rw [nc]; simp [Block.recPrefix,Block.constructors,single,List.zipIdx]; rfl
  have np' : D.nP = 0 := np
  have ord : j.val < D.nctors 0 := by rw [nc]; exact j.isLt
  have enough : D.nP ≤ b.recPrefix := by omega
  have raw : (cv.type.stripPis b.recPrefix).isSome = true := by rw [major]; rfl
  have pre := (fitsS_evalTele_split b.recPrefix 1 ConLeche.ρ₀ _ raw fitR).1
  rw [List.take_left' hx] at pre
  have major' : cv.type.stripPis b.recPrefix = some (ds,.forallE
      (ConLeche.Expr.mkAppN (.const (n.constant member.former.index) ((familyFormals b.numUniverses).map .param))
        ((List.range D.nP).map (fun i => .bvar (b.recPrefix-1-i)))) body) := by
    simpa [np',ConLeche.Expr.mkAppN] using major
  obtain ⟨_,maj⟩ := gradedMajorPrefix m recorded (i := 0) (Nat.zero_lt_succ _) enough
    major' ψ ConLeche.σ₀ ConLeche.ρ₀ xs formed pre
  have name : D.ctorName 0 j = n.constant member.ctors[j].index :=
    congrArg (fun z => z.1.name) (o.ctorAt n j j.isLt)
  have noTake : xs.take D.nP = [] := by simp [np']
  have majIn := (maj x).mp fitR
  rw [noTake] at majIn
  have ctorEq : x = appList (m.M (D.ctorName 0 j) (D.lps.map ψ)) ([] ++ fs) := by
    rw [name,show D.lps = familyFormals b.numUniverses from rfl,List.nil_append]
    exact fired
  have pars : FitsS (D.params ψ) [] := FitsS_nil_of_len_zero _ np'
  obtain ⟨tag,hole⟩ := firedConstructor (m.lfp_ok _ recorded).1 (Nat.zero_lt_succ _) ni
    ord pars pars (read fitC) (fun params holes => by
      change (blkIdxArgs (o.blockShape n) 0 j).map _ = _
      rw [indices]; rfl) (ctorEq ▸ majIn) (fun _ => rfl)
  have full : FitsS (G.T 0) (xs ++ [] ++ [x]) := by
    simp only [List.append_nil]
    change FitsS (teleS _ _ (D.nP+1+D.nctors 0+1) _) _
    rw [num]
    exact fitR
  have hx' : xs.length = G.rP := hx.trans num.symm
  suffices he : appList ((G.fam split).leaf 0) (xs ++ [] ++ [x]) = appList rhs (xs ++ fs) by
    rw [List.append_nil] at he; exact he
  apply recLeaf_iota_rule (G.fam split) (by decide : 0 < 1) (j := j.val) (is := []) (fs := fs) hx' full
  · have fitD : G.C.fit xs 0 (G.C.tupOf 0 []) j fs := by
      change D.HFits ψ (xs.take D.nP) (D.carrier ψ (xs.take D.nP)) (unitAt (D.u 0 ψ)) 0 j fs
      rw [noTake]
      exact hole
    exact GenFam.iota_dec split (by decide) hx' full ord fitD (ctorEq.trans tag)
  · have steps := (GenFam.iota_step (G := G) (c := 0) (j := j.val) (fs := fs) split hx' (by
      intro q mem
      change q ∈ directCallData recursive j fs at mem
      cases tag : recursive j with
      | false => simp [directCallData,tag] at mem
      | true =>
        have only : q ∈ [directIH fs] := by simpa [directCallData,tag] using mem
        obtain rfl := List.mem_singleton.mp only
        exact ⟨by change 0 < 1; decide,fun _ _ => by simpa only [directIH,List.append_nil] using callFit tag⟩)).symm
    rw [compute]
    change appList (xs.getD (1+j.val) empty) _ = _
    have head : G.mn xs 0 j.val = xs.getD (1+j.val) empty := by
      change xs.getD (D.nP+1+j.val) empty = _
      rw [np',Nat.zero_add]
    rw [head] at steps
    change appList _ (fs ++ (directCallData recursive j fs).map _) = _ at steps
    cases tag : recursive j <;> simpa [directCallData,tag,directIH,lamTele_nil] using steps

end VLean.Core.Families
