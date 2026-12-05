import Spec.Rules.Families.RecursiveDirect
import Proof.Families.DirectAccess
import Proof.Families.DirectSyntax

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.SetTheory.Tower

private def selfHole : ConLeche.Expr := .fvar 0 (.sort .zero)

/-- For direct-unary the stored type and its canonical crest are both
literal arrows. Canonicalization replaces the former on both sides. -/
theorem directSelfCrest {b : Block} {m : Member} (n : Names) (l : Level) (j : Nat)
    (hj : j < m.ctors.length) (np : b.numParams = 0)
    (nf : m.ctors[j].numFields = 1)
    (rawType : let head := Expr.const m.former.index (universes b.numUniverses 0)
      m.ctors[j].type = .pi head head) :
    let p := directBlock b m n l
    let ct := blkCtor p 0 j
    let head := ConLeche.Expr.const (n.constant m.former.index) (p.lps.map .param)
    ct.2 = 1 ∧ ct.1.type = .forallE head head ∧
    ConLeche.nestCanonCrest p.memberNames (p.lps.map .param) p.nP ct.1.type =
      some (.forallE selfHole selfHole) ∧
    blkCrest p 0 j = .forallE selfHole selfHole ∧ blkIdxArgs p 0 j = [] := by
  intro p ct head
  have atCtor := directBlock.ctorAt (b := b) n l j hj
  change ct = _ at atCtor
  have fields : ct.2 = 1 := (congrArg Prod.snd atCtor).trans nf
  have ty : ct.1.type = .forallE head head := by
    rw [atCtor]
    change term (declarationNames n p.lps) id m.ctors[j].type = _
    rw [rawType]
    have read : term (declarationNames n p.lps) id
        (.const m.former.index (universes b.numUniverses 0)) = head :=
      congrArg (ConLeche.Expr.const _) (rawLevels n b.numUniverses)
    change ConLeche.Expr.forallE
      (term (declarationNames n p.lps) id (.const m.former.index (universes b.numUniverses 0)))
      (term (declarationNames n p.lps) id (.const m.former.index (universes b.numUniverses 0))) = _
    rw [read]
  have np' : p.nP = 0 := np
  have members : p.memberNames = [n.constant m.former.index] := rfl
  have canonical : ConLeche.nestCanonCrest p.memberNames (p.lps.map .param) p.nP ct.1.type =
      some (.forallE selfHole selfHole) := by
    rw [members,np',ty]
    simp [head,ConLeche.nestCanonCrest,ConLeche.nestPhs,ConLeche.instPisWith,ConLeche.Expr.replaceApps,
      ConLeche.Expr.appHole?,ConLeche.Expr.phApp?,ConLeche.nestCanonSub,selfHole]
  have crest : blkCrest p 0 j = .forallE selfHole selfHole := by
    unfold blkCrest
    rw [canonical]
    rfl
  refine ⟨fields,ty,canonical,crest,?_⟩
  unfold blkIdxArgs
  change (piBody ct.2 (blkCrest p 0 j)).getAppArgs = []
  rw [fields,crest]
  rfl

variable {V : Type _} [ConLeche.SetTheory V]

/-- At every candidate tuple, the recursive field is precisely its
empty-index fibre, so the tuple-space invariant supplies universe
smallness before a least fixed point is even known. -/
theorem directSelfFieldRead {b : Block} {m : Member} (n : Names) (l : Level) (j : Nat)
    (hj : j < m.ctors.length) (np : b.numParams = 0) (ni : m.numIndices = 0)
    (nf : m.ctors[j].numFields = 1)
    (rawType : let head := Expr.const m.former.index (universes b.numUniverses 0)
      m.ctors[j].type = .pi head head)
    (M : ConLeche.Name → List Nat → V) (φ : ConLeche.Name → Nat) (X : Nat → V) :
    let D := (BlockData.ofRun M (directBlock b m n l) [[]]).toLfp
    let root : V := unitAt (D.u 0 φ)
    (∀ fs, FitsS (D.fields φ 0 j [] (D.holes φ [] X)) fs ↔
      (DirectFitView.recursive : DirectFitView V).fits (app (X 0) root) fs) ∧
    (InTupleSpace (D.w φ) D.N (D.idx φ []) X →
      TeleIn (D.w φ) (D.fields φ 0 j [] (D.holes φ [] X))) := by
  intro D root
  obtain ⟨fields,_,_,crest,_⟩ := directSelfCrest n l j hj np nf rawType
  have noIdx : D.nIdx 0 = 0 := ni
  have hole := directHoleRead D φ X rfl noIdx
  let p := directBlock b m n l
  have count : (blkCtor p 0 j).2 = 1 := fields
  have shape : blkCrest p 0 j = .forallE selfHole selfHole := crest
  have read (k : Nat) (z : ConLeche.Expr)
      (cnt : k = 1) (eq : z = .forallE selfHole selfHole) :
      ∀ fs, FitsS (evalTele M φ (crestVal [] (D.holes φ [] X)) k ConLeche.ρ₀ z) fs ↔
        (DirectFitView.recursive : DirectFitView V).fits (app (X 0) root) fs := by
    subst k z
    intro fs
    change FitsS (.cons (crestVal [] (D.holes φ [] X) 0) (fun _ => .nil)) fs ↔ _
    rw [hole]
    constructor
    · intro fit
      obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp fit.length_eq
      exact ⟨x,rfl,(FitsS_cons.mp fit).1⟩
    · rintro ⟨x,rfl,mem⟩
      exact FitsS_cons.mpr ⟨mem,trivial⟩
  refine ⟨read _ _ count shape,?_⟩
  intro fits
  have fiber := famSpace_app_univ (fits 0 (Nat.zero_lt_succ _)) (directEmptyIndex D φ [] X noIdx).1
  have small (k : Nat) (z : ConLeche.Expr) (cnt : k = 1) (eq : z = .forallE selfHole selfHole) :
      TeleIn (D.w φ) (evalTele M φ (crestVal [] (D.holes φ [] X)) k ConLeche.ρ₀ z) := by
    subst k z
    change crestVal [] (D.holes φ [] X) 0 ∈ˢ (univ (D.w φ) : V) ∧ _
    rw [hole]
    exact ⟨fiber,fun _ _ => trivial⟩
  exact small _ _ count shape

end VLean.Core.Families
