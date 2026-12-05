import Proof.Families.DirectRecursiveMinor
import Proof.Families.DirectPushed
import Proof.Families.RecursorRecord

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.SetTheory.Tower

variable {V : Type _} [ConLeche.SetTheory V]

theorem directRecFormals (b : Block) (n : Names) :
    (universes (b.numUniverses+b.large.toNat) 0).map (level (declarationNames n b.recFormals)) =
      b.recFormals.map .param := by
  apply List.ext_getElem
  · simp [universes,b.recArity]
  · intro j h h'
    have lt : j < b.recFormals.length := by simpa using h'
    simp [universes,declarationNames,level,lt]

theorem directRecursiveCall (b : Block) (m : Member) (n : Names)
    (M : ConLeche.Name → List Nat → V) (φ : ConLeche.Name → Nat) (xs : List V) (x : V)
    (length : xs.length = m.ctors.length+1)
    (spine : SpineOk (M (n.constant m.recursor.index) (b.recFormals.map φ)) (xs ++ [x])) :
    let ns := declarationNames n b.recFormals
    let recHead := Expr.const m.recursor.index (universes (b.numUniverses+b.large.toNat) 0)
    let e := term ns id (apps recHead ((List.range (m.ctors.length+2)).reverse.map Expr.bvar))
    let ρ := ConLeche.push x (pushList xs ConLeche.ρ₀)
    WellDenoted M φ ConLeche.σ₀ ρ e ∧
      eval M φ ConLeche.σ₀ ρ e = appList (M (n.constant m.recursor.index) (b.recFormals.map φ)) (xs ++ [x]) := by
  intro ns recHead e ρ
  have nArgs : (xs ++ [x]).length = m.ctors.length+2 := by simp [length]
  have args : (List.range (m.ctors.length+2)).reverse.map ρ = xs ++ [x] := by
    change (List.range _).reverse.map (pushList [x] (pushList xs ConLeche.ρ₀)) = _
    rw [← pushList_append,← nArgs,directPushedArguments]
  have recVal : eval M φ ConLeche.σ₀ ρ (term ns id recHead) = M (n.constant m.recursor.index) (b.recFormals.map φ) := by
    change M (n.constant m.recursor.index) (((universes _ 0).map (level ns)).map (ConLeche.Level.eval φ)) = _
    rw [directRecFormals]
    simp only [List.map_map,Function.comp_def,ConLeche.Level.eval]
  change WellDenoted M φ ConLeche.σ₀ ρ (term ns id (apps recHead _)) ∧ eval M φ ConLeche.σ₀ ρ (term ns id (apps recHead _)) = _
  unfold apps
  rw [RecursorProof.translateApps,eval_mkAppN_appList]
  have values : (((List.range (m.ctors.length+2)).reverse.map Expr.bvar).map (term ns id)).map
      (eval M φ ConLeche.σ₀ ρ) = xs ++ [x] := by
    simp only [List.map_map,Function.comp_def,term,eval_bvar]
    exact args
  refine ⟨WD_mkAppN_of_spineOk _ (by simp [recHead,term]) ?_ (by rwa [values,recVal]),by rw [values,recVal]⟩
  intro a ha
  obtain ⟨original,mem,rfl⟩ := List.mem_map.mp ha
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
  simp [term]

/-- At the literal prefix the recursive equation's body applies the selected
minor to its field and to the recursor at that field. -/
theorem directRecursiveBodyComputation (b : Block) (m : Member) (c : Constructor)
    (n : Names) (M : ConLeche.Name → List Nat → V) (φ : ConLeche.Name → Nat)
    (xs : List V) {j : Nat} (ordinal : j < m.ctors.length) (len : xs.length = m.ctors.length+1)
    (count : c.numFields = 1)
    (raw : let head := Expr.const m.former.index (universes b.numUniverses 0)
      c.type = .pi head head)
    (minor : let ρ := pushList (xs.take (j+1)) ConLeche.ρ₀
      let t := term (declarationNames n b.recFormals) id
        (directRecursiveMinor (directMajor b m) (.const c.index (universes b.numUniverses b.large.toNat)) j)
      WellDenotedTy M φ ConLeche.σ₀ ρ t ∧ xs.getD (j+1) empty ∈ˢ eval M φ ConLeche.σ₀ ρ t)
    (call : ∀ x, x ∈ˢ M (n.constant m.former.index) ((familyFormals b.numUniverses).map φ) →
      let f := M (n.constant m.recursor.index) (b.recFormals.map φ)
      SpineOk f (xs ++ [x]) ∧ appList f (xs ++ [x]) ∈ˢ app (xs.getD 0 empty) x) :
    let ρ := pushList xs ConLeche.ρ₀
    let r := Expr.const m.recursor.index (universes (b.numUniverses+b.large.toNat) 0)
    let rhs := term (declarationNames n b.recFormals) id
      (directRecursiveBody (directMajor b m) r m.ctors.length j)
    WellDenoted M φ ConLeche.σ₀ ρ rhs ∧
      ∀ fs, FitsS (teleS M φ c.numFields (c.toConstant.translate n (familyFormals b.numUniverses)).type) fs →
        appList (eval M φ ConLeche.σ₀ ρ rhs) fs = appList (xs.getD (1+j) empty)
          (fs ++ [appList (M (n.constant m.recursor.index) (b.recFormals.map φ)) (xs ++ fs)]) ∧
        SpineOk (eval M φ ConLeche.σ₀ ρ rhs) fs := by
  intro ρ r rhs
  let ns := declarationNames n b.recFormals
  let ρm := pushList (xs.take (j+1)) ConLeche.ρ₀
  let A := term ns id (directMajor b m)
  let recFn := M (n.constant m.recursor.index) (b.recFormals.map φ)
  have readA (ρ' : Nat → V) : eval M φ ConLeche.σ₀ ρ' A =
      M (n.constant m.former.index) ((familyFormals b.numUniverses).map φ) := by
    change M (n.constant m.former.index)
      (((universes b.numUniverses b.large.toNat).map (level ns)).map (ConLeche.Level.eval φ)) = _
    rw [selectedFormals b n]
    simp only [List.map_map,Function.comp_def,ConLeche.Level.eval]
  have At : WellDenotedTy M φ ConLeche.σ₀ ρ A := by
    have read := (WD_forallE _ _ _ _ A _).mp minor.1.1
    refine ⟨by simp [A,directMajor,term],?_⟩
    rw [readA,← readA ρm]
    exact read.2.1
  have mot : ρm j = xs.getD 0 empty := readPushedMotive xs ConLeche.ρ₀ j (by omega)
  have domain (x : V) (mem : x ∈ˢ eval M φ ConLeche.σ₀ ρ A) :
      IsTy (app (xs.getD 0 empty) x) := by
    have parts := (WD_forallE _ _ _ _ A _).mp minor.1.1
    have hm : x ∈ˢ eval M φ ConLeche.σ₀ ρm A := by rwa [readA,← readA ρ]
    have inside := (WD_forallE _ _ _ _ _ _).mp (parts.2.2.1 x hm)
    have ret := inside.2.1
    change IsTy (app (ρm j) x) at ret
    rwa [mot] at ret
  have prefixRead : ρ (m.ctors.length-1-j) = xs.getD (j+1) empty := by
    have h := readPushedOrdinal xs ConLeche.ρ₀ (j+1) (by omega)
    rw [len,show m.ctors.length+1-1-(j+1) = m.ctors.length-1-j by omega] at h
    exact h
  have minorLookup (x : V) : ConLeche.push x ρ (m.ctors.length-j) = xs.getD (j+1) empty := by
    rw [show m.ctors.length-j = (m.ctors.length-1-j)+1 by omega]
    exact prefixRead
  have branch (x : V) (xIn : x ∈ˢ eval M φ ConLeche.σ₀ ρ A) :
      let rho := ConLeche.push x ρ
      let e := term ns id (apps r ((List.range (m.ctors.length+2)).reverse.map Expr.bvar))
      WellDenoted M φ ConLeche.σ₀ rho e ∧
      eval M φ ConLeche.σ₀ rho e = appList recFn (xs ++ [x]) ∧
      AppliesTo (xs.getD (j+1) empty) x ∧
      AppliesTo (app (xs.getD (j+1) empty) x) (appList recFn (xs ++ [x])) := by
    intro rho e
    rw [readA] at xIn
    obtain ⟨spine,ihIn⟩ := call x xIn
    obtain ⟨wd,compute⟩ := directRecursiveCall b m n M φ xs x len spine
    have atMinor := minor.2
    rw [directRecursiveMinorValue b m c n M φ xs j (by omega)] at atMinor
    have first := app_mem_piV (B := fun x => piV (app (xs.getD 0 empty) x) fun _ =>
      app (xs.getD 0 empty) (app (M (n.constant c.index) ((familyFormals b.numUniverses).map φ)) x)) atMinor xIn
    refine ⟨wd,compute,appliesTo_of_mem_piV atMinor ?_ xIn,
      appliesTo_of_mem_piV first (domain x (by rwa [readA])) ihIn⟩
    exact readA ρ ▸ At.2
  constructor
  · change WellDenoted M φ ConLeche.σ₀ ρ (.lam A (.app (.app (.bvar (m.ctors.length-j))
      (.bvar 0)) (term ns id (apps r ((List.range (m.ctors.length+2)).reverse.map Expr.bvar)))))
    rw [WD_lam]
    refine ⟨At.1,At.2,fun x mem => ?_⟩
    obtain ⟨wd,compute,hx,hcall⟩ := branch x mem
    simp only [WD_app,WD_bvar,true_and,eval_app,eval_bvar]
    rw [minorLookup,compute]
    exact ⟨hx,wd,hcall⟩
  · intro fs fit
    obtain ⟨x,rfl,xin⟩ := directRecursiveFieldMember b m c n M φ count raw fit
    have mem : x ∈ˢ eval M φ ConLeche.σ₀ ρ A := by rwa [readA]
    have atX := branch x mem
    change app (lamV (eval M φ ConLeche.σ₀ ρ A) (fun x =>
      app (app (ConLeche.push x ρ (m.ctors.length-j)) x)
        (eval M φ ConLeche.σ₀ (ConLeche.push x ρ)
          (term ns id (apps r ((List.range (m.ctors.length+2)).reverse.map Expr.bvar)))))) x = _ ∧ _
    rw [app_lamV mem,minorLookup,atX.2.1,Nat.add_comm 1 j]
    exact ⟨rfl,⟨appliesTo_lamV At.2 mem,trivial⟩⟩

end VLean.Core.Families
