import Proof.Families.TelescopeModel
import Proof.Families.Constructor
import ConLeche.Semantics.EvalGen

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness ConLeche.Sem ConLeche.Model ConLeche.SetTheory ConLeche.SetModel

private def outside : World := ⟨fun _ => False,id,0,fun _ h => h.elim,fun _ _ h => h.elim⟩

private theorem binderCount {annotations Γ raw shared t xs ds z}
    (h : Opens annotations Γ raw shared t xs ds z) (n : Names) (w : World) :
    (binderDomains n w xs).length = xs.length := by
  induction h generalizing w with
  | nil => rfl
  | pi _ _ _ _ _ _ _ _ _ ih => simp [binderDomains,ih]

private theorem stripSortAbstract {k : Nat} {e : ConLeche.Expr} {ds : List ConLeche.Expr}
    {u : ConLeche.Level} (st : e.stripPis k = some (ds,.sort u)) (d i : Nat) :
    ∃ qs, (e.abstract1 d i).stripPis k = some (qs,.sort u) := by
  induction k generalizing ds e i with
  | zero =>
    change some ([],e) = some (ds,.sort u) at st
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj st)
    exact ⟨[],rfl⟩
  | succ k ih =>
    cases e <;> try contradiction
    case forallE a body =>
      obtain ⟨⟨qs,r⟩,hp,h⟩ := Option.map_eq_some_iff.mp st
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      obtain ⟨tail,ht⟩ := ih hp (i+1)
      exact ⟨a.abstract1 d i :: tail, by simp only [ConLeche.Expr.abstract1,ConLeche.Expr.stripPis,ht]; rfl⟩

private theorem normalizedSpine (domains : List ConLeche.Expr) (u : ConLeche.Level) (i : Nat) :
    ∃ ds, (ConLeche.closeTelescope domains i (.sort u)).stripPis domains.length = some (ds,.sort u) := by
  induction domains generalizing i with
  | nil => exact ⟨[],rfl⟩
  | cons a rest ih =>
    obtain ⟨ds,h⟩ := ih (i+1)
    obtain ⟨xs,hs⟩ := stripSortAbstract h i 0
    exact ⟨a :: xs, by simp only [ConLeche.closeTelescope,List.length_cons,ConLeche.Expr.stripPis,hs]; rfl⟩

theorem normalizedFormer {annotations : Nat → Option Nat} {Γ : Context}
    {t z : Expr} {xs ds : List Expr} {u : Level} (h : Opens annotations Γ false 0 t xs ds z)
    (terminal : Reduces Γ z (.sort u)) (n : Names) {V : Type _} [ConLeche.SetTheory V]
    {E : ConLeche.Env} (m : EnvModel V E) (ag : CoreSoundness.Recursive.Agreements Γ.1 Γ.2 n E)
    (closed : t.fvb = 0 ∧ t.lbr = 0)
    (formation : ∀ φ, WellDenotedTy m.M φ ConLeche.σ₀ ConLeche.ρ₀ (term n id t)) :
    let normalized := ConLeche.closeTelescope (binderDomains n outside xs) 0 (.sort (level n u))
    (∃ ps, normalized.stripPis xs.length = some (ps,.sort (level n u))) ∧
    ∀ φ, evalS m.M φ (term n id t) = evalS m.M φ normalized := by
  dsimp only
  constructor
  · rw [← binderCount h n outside]
    exact normalizedSpine _ _ _
  · intro φ
    obtain ⟨fr,leaves⟩ := closedFrame n id 0 t closed.1 closed.2
    have sc := closedScope (P := outside.available) t closed.1
    have fit : FvarsOk m.M φ ConLeche.σ₀ (term n id t) := by
      intro l hl
      have empty := leaves (.sort .zero) l hl
      simp [ConLeche.Expr.fvarLeaves] at empty
    have eq := h.formerValue terminal m ag φ outside ConLeche.σ₀ sc fr fit (formation φ)
    refine eq.trans ?_
    symm
    apply eval_closeTelescope
    apply closeOk_closeTelescope_of_scoped _ (ConLeche.ScB.sort _ _)
    intro k a mem
    have f := h.domainFrames m ag outside sc fr k a mem
    exact ⟨f.1,f.2.1⟩

private theorem sameBinders {Γ : Context} {n : Names} {E : ConLeche.Env}
    (ag : CoreSoundness.Recursive.Agreements Γ.1 Γ.2 n E) (ps : List ConLeche.Name) :
    CoreSoundness.Recursive.Agreements Γ.1 Γ.2 (declarationNames n ps) E :=
  ⟨⟨ag.environment.primitiveLookup,ag.environment.boolCtorLookup,ag.environment.natCtorLookup,
    ag.environment.stringLookup,ag.environment.stringHead,ag.environment.natLookup,
    ag.environment.typeLookup,ag.environment.definitionLookup⟩,
    ⟨ag.projection.tableLookup⟩,ag.projectionBodies,⟨ag.structureEta.etaFlag⟩,
    ⟨ag.recursor.recLookup,ag.recursor.ctorLookup,ag.recursor.familyLookup,ag.recursor.itemLookup⟩,
    ⟨ag.recursorDomain.domain⟩,ag.recursorK,⟨ag.quotientLift.liftLookup,ag.quotientLift.mkLookup⟩,
    ⟨ag.quotientInd.indLookup⟩⟩

-- The two premises formerly supplied by the block reader (exposed Pi
-- telescope and semantic equality to the declared former) follow from
-- the staged term rule, including when a cursor reduces before opening.
theorem PlainMember.installFormer {roles annotations Γ b member}
    (family : PlainMember roles annotations Γ b member) (closed : Closed b.numUniverses member.former.type)
    (n : Names) {V : Type _} [ConLeche.SetTheory V] {env : ConLeche.Env} (m : EnvModel V env)
    (ag : CoreSoundness.Recursive.Agreements Γ.1 Γ.2 n env)
    (fresh : env.find? (n.constant member.former.index) = none)
    (ordinary : ConLeche.reservedBasisNames.contains (n.constant member.former.index) = false)
    (literal : ConLeche.litGuardNames.contains (n.constant member.former.index) = false)
    (op : n.constant member.former.index ∉ ConLeche.natOpNames)
    (divmod : n.constant member.former.index ∉ ConLeche.natDivModNames)
    (off : OffBase env m.M) (cover : LfpCover m []) :
    let cv := member.former.translate n (familyFormals b.numUniverses)
    ∃ (normalized : ConLeche.Expr) (result : ConLeche.Level) (domains : List ConLeche.Expr),
      normalized.stripPis b.numParams = some (domains,.sort result) ∧
      (∀ φ, evalS m.M φ cv.type = evalS m.M φ normalized) ∧
      let p := singleBlock b member n normalized result
      let caps := ConLeche.blockCapsAt p 0 b.recursive
      let E := env.consC (.indInfo cv caps)
      ∃ m' : EnvModel V E, AgreeOn env m.M m'.M ∧ OffBase E m'.M ∧
        LfpCover m' [cv.name] ∧ m'.M cv.name = (BlockData.ofRun m.M p [[]]).formerLeaf 0 ∧
        E.find? cv.name = some (.indInfo cv caps) ∧ m'.lfpBlocks = m.lfpBlocks := by
  intro cv
  obtain ⟨w,params,pd,minors,md,k,shifted,endTy,erase,np,_,subst,opening,endSort,_⟩ := family.shape
  let ns := declarationNames n b.recFormals
  let norm := ConLeche.closeTelescope (binderDomains ns outside params) 0 (.sort (level ns w))
  have instEq : term ns id shifted = cv.type := translatedShift b n id subst
  have shiftBounds {e e' : Expr} {us : List Level} (h : LInst e us e') :
      e'.fvb = e.fvb ∧ e'.lbr = e.lbr := by
    induction h <;> simp_all [Expr.lbr,Expr.fvb]
  have cb := shiftBounds subst
  obtain ⟨_,formed⟩ := family.formed
  have checked := formed.closedDenotation m (sameBinders (Γ := Γ) ag (familyFormals b.numUniverses)) closed
  obtain ⟨⟨ds,st⟩,ev⟩ := normalizedFormer opening endSort ns m (sameBinders (Γ := Γ) ag b.recFormals)
    ⟨cb.1.trans closed.1,cb.2.trans closed.2.1⟩ (fun φ => instEq.symm ▸ checked φ)
  change norm.stripPis params.length = _ at st
  rw [np] at st
  rw [instEq] at ev
  refine ⟨norm,level ns w,ds,st,ev,?_⟩
  apply VLean.Core.Families.installFormer family closed (singleBlock b member n norm (level ns w)) [[]]
    (Nat.zero_lt_succ 0) n cv rfl (by change (familyFormals _).length = _; simp [familyFormals])
    rfl ds (level ns w) _ (fun _ => rfl) m ev (sameBinders (Γ := Γ) ag (familyFormals b.numUniverses)) fresh ordinary literal op divmod off cover
  change norm.stripPis (b.numParams + member.numIndices) = _
  simpa only [family.indexFree,Nat.add_zero] using st

end VLean.Core.Families
