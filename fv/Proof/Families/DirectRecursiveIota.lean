import Proof.Families.DirectRecursiveGraph
import Proof.Families.DirectRecursiveCallRead
import Proof.Families.RecursorIota

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.SetTheory.Tower

theorem directRecursiveIota {ann Γ b member} {o : FormerOpening ann Γ b member}
    {j : Fin member.ctors.length} (single : b.members = [member]) (np0 : b.numParams = 0) (indexFree : member.numIndices = 0)
    (n : Names) (rc : Closed (b.numUniverses+b.large.toNat) member.recursor.type)
    (rhsClosed : Closed (b.numUniverses+b.large.toNat) member.ctors[j].rhs)
    {V : Type _} [ConLeche.SetTheory V] {E F : ConLeche.Env} (m : EnvModel V E)
    (M₀ : ConLeche.Name → List Nat → V)
    (recorded : (BlockData.ofRun M₀ (o.blockShape n) [[]]).toLfp ∈ m.lfpBlocks)
    (recursive : Nat → Bool)
    (read : ∀ ψ fs, fs.length = member.ctors[j].numFields →
      let D := (BlockData.ofRun M₀ (o.blockShape n) [[]]).toLfp
      FitsS (teleS m.M ψ fs.length (member.ctors[j].translate n (familyFormals b.numUniverses)).type) fs →
        FitsS (D.fields ψ 0 j [] (D.holes ψ [] (D.carrier ψ []))) fs)
    (indices : blkIdxArgs (o.blockShape n) 0 j = [])
    (split : ∀ ψ, (directRecursorFamily m _ recorded (Nat.zero_lt_succ _) ψ
      (member.recursor.translate n b.recFormals).type (b.motiveUniverse n ψ) recursive).Split)
    (extended : EnvExtS E F) {M : ConLeche.Name → List Nat → V} (agree : AgreeOn E m.M M)
    (leaf : ∀ vals : List Nat, let ψ := ConLeche.Level.assign b.recFormals vals
      M (n.constant member.recursor.index) vals =
        ((directRecursorFamily m _ recorded (Nat.zero_lt_succ _) ψ
          (member.recursor.translate n b.recFormals).type (b.motiveUniverse n ψ) recursive).fam (split ψ)).leaf 0)
    (stored : E.find? (n.constant member.ctors[j].index) = some (.ctorInfo
      (member.ctors[j].translate n (familyFormals b.numUniverses)) b.numParams member.ctors[j].numFields
      (n.constant member.former.index)))
    (resolved : (member.recursor.translate n b.recFormals).type.constsResolve E = true)
    (graded : ∀ ψ, WellDenoted m.M ψ ConLeche.σ₀ ConLeche.ρ₀ (member.recursor.translate n b.recFormals).type)
    {ds : List ConLeche.Expr} {endBody : ConLeche.Expr}
    (major : (member.recursor.translate n b.recFormals).type.stripPis b.recPrefix = some (ds,.forallE
      (.const (n.constant member.former.index) ((familyFormals b.numUniverses).map .param)) endBody))
    (selfField : ∀ ψ fs, recursive j = true → fs.length = member.ctors[j].numFields →
      FitsS (teleS m.M ψ fs.length (member.ctors[j].translate n (familyFormals b.numUniverses)).type) fs →
      fs.getD 0 empty ∈ˢ m.M (n.constant member.former.index) ((familyFormals b.numUniverses).map ψ))
    (computes : ∀ vals : List Nat, vals.length = b.recFormals.length →
      let ψ := ConLeche.Level.assign b.recFormals vals
      ∀ xs fs, fs.length = member.ctors[j].numFields → FitsS (teleS m.M ψ b.recPrefix (member.recursor.translate n b.recFormals).type) xs →
      FitsS (teleS m.M ψ fs.length (member.ctors[j].translate n (familyFormals b.numUniverses)).type) fs →
      let G := directRecursorFamily m _ recorded (Nat.zero_lt_succ _) ψ
        (member.recursor.translate n b.recFormals).type (b.motiveUniverse n ψ) recursive
      let rhs := evalS M ψ (blockRule b n member.ctors[j]).rhs
      appList rhs (xs ++ fs) = appList (xs.getD (1+j.val) empty) (fs ++
        if recursive j then [appList ((G.fam (split ψ)).leaf 0) (xs ++ [fs.getD 0 empty])] else []) ∧
        SpineOk rhs (xs ++ fs))
    (φ : ConLeche.Name → Nat) : GenIotaLaw F M φ (n.constant member.recursor.index)
      (member.recursor.translate n b.recFormals) b.recPrefix b.recPrefix (blockRule b n member.ctors[j]) := by
  let D := (BlockData.ofRun M₀ (o.blockShape n) [[]]).toLfp
  let cv := member.recursor.translate n b.recFormals
  let ctor := member.ctors[j].toConstant.translate n (familyFormals b.numUniverses)
  let rl := blockRule b n member.ctors[j]
  have present : 0 < D.k := Nat.zero_lt_succ _
  have ct := o.ctorAt n j j.isLt
  have name : D.ctorName 0 j = rl.ctor := congrArg (fun z => z.1.name) ct
  have count : D.nctors 0 = member.ctors.length := o.countCtors n
  have ordinal : j.val < D.nctors 0 := by rw [count]; exact j.isLt
  have rp : b.recPrefix = D.nP+1+D.nctors 0 := by
    rw [count]; simp [Block.recPrefix,Block.constructors,single,List.zipIdx]; rfl
  have plenty : D.nP ≤ b.recPrefix := by omega
  have uq (q : ConLeche.Name) (hq : q ∈ D.lps) : q ∈ cv.levelParams := by
    change q ∈ familyFormals b.numUniverses at hq
    change q ∈ b.recFormals; unfold Block.recFormals; split <;> simp [hq]
  have lev := plainRuleLevels m D recorded present cv (b.motiveUniverse n) extended φ
    ordinal name.symm (by rfl : rl.fire = .plain) (familyFormalsDistinct _) uq
  have levels := (genLv_of (recRuleLevelsS_plain (rl := rl) rfl) lev).1
  have arity : b.recFormals.length = b.numUniverses+b.large.toNat := by
    cases flag : b.large <;> simp [Block.recFormals,flag,familyFormals]
  have slot := m.wf.consts _ (ConLeche.Env.find?_mem stored)
  have ext := extended.find _ _ stored
  change F.find? rl.ctor = some (.ctorInfo ctor _ _ _) at ext
  intro us hus _ cj np nf parent hit usj xs ys hx hy husj sub _ _ _ fr fy pa
  change F.find? rl.ctor = _ at hit
  rw [ext] at hit
  cases hit
  let ψ := ConLeche.Level.assign cv.levelParams (lv φ us)
  let x := ctorApp M φ rl usj ys
  have inst : lv φ usj = D.lps.map ψ := levels us hus ctor _ _ _ ext usj husj (by change _ = ConLeche.Level.substFn φ ctor.levelParams (cmpLevels rl b.numParams cv ctor (D.nP+1+D.nctors 0) us); rw [← rp]; exact sub)
  have fired : x = appList (m.M rl.ctor (D.lps.map ψ)) ys := by
    unfold x ctorApp
    rw [inst,agree rl.ctor (by change (E.find? (n.constant member.ctors[j].index)).isSome = true; rw [stored]; rfl)]
  have formed : FitsS (teleS m.M ψ (b.recPrefix+1) cv.type) (xs ++ [x]) := by
    change FitsS (teleS M φ _ (cv.type.instantiateLevelParams cv.levelParams us)) _ at fr
    rw [earlierTelescope agree hus (ψ := ψ) (fun _ _ => rfl) resolved
      (templateLevels n _ _ (arity ▸ rc.2.2))] at fr
    exact fr
  have fitted : FitsS (teleS m.M ψ ys.length ctor.type) ys := by
    change FitsS (teleS M φ ys.length (ctor.type.instantiateLevelParams ctor.levelParams usj)) ys at fy
    rw [earlierTelescope agree husj (ψ := ψ) (t := ctor.type) (φ := φ) (fun q hq => by rw [inst]; exact assign_map_of_mem ψ hq)
      slot.2.2.1 slot.2.1] at fy
    exact fy
  have raw : (cv.type.stripPis b.recPrefix).isSome = true := by rw [major]; rfl
  have pre := (fitsS_evalTele_split b.recPrefix 1 ConLeche.ρ₀ _ raw formed).1
  rw [List.take_left' hx] at pre
  have len := List.length_map (f := ConLeche.Level.eval φ) (as := us) |>.trans hus
  have tyLen : ys.length = member.ctors[j].numFields := by
    change ys.length = b.numParams + member.ctors[j].numFields at hy
    simpa only [np0,Nat.zero_add] using hy
  obtain ⟨calcRule,spine⟩ := computes (lv φ us) len xs ys tyLen pre fitted
  have callFit (yes : recursive j = true) :
      FitsS (teleS m.M ψ (b.recPrefix+1) cv.type) (xs ++ [ys.getD 0 empty]) :=
    directRecursiveCallFit np0 n m M₀ recorded ψ xs _ (graded ψ) major pre (selfField ψ ys yes tyLen fitted)
  have graph := directRecursiveGraph (o := o) (j := j) single np0 indexFree n m M₀ recorded recursive
    ψ xs ys x (evalS M ψ rl.rhs) hx tyLen fired (graded ψ) formed fitted
    (read ψ ys tyLen) indices major (split ψ)
    (fun yes => by change FitsS (teleS m.M ψ (D.nP+1+D.nctors 0+1) cv.type) _; rw [← rp]; exact callFit yes)
    calcRule
  have rhsVal : evalS M φ (rl.rhs.instantiateLevelParams cv.levelParams us) = evalS M ψ rl.rhs := by
    unfold evalS
    have defined : rl.rhs.allLevelParamsDefined cv.levelParams = true :=
      templateLevels n b.recFormals member.ctors[j].rhs (arity ▸ rhsClosed.2.2)
    exact eval_instLevels_assign hus defined ConLeche.ρ₀
  change appList (M _ (lv φ us)) (xs ++ [x]) =
    appList (evalS M φ (rl.rhs.instantiateLevelParams cv.levelParams us)) (xs.take b.recPrefix ++ ys.drop b.numParams) ∧ _
  rw [leaf,rhsVal,← hx,List.take_length,np0,List.drop_zero]
  exact ⟨graph,spine⟩

end VLean.Core.Families
