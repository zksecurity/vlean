import Proof.Families.TelescopeModel
import Proof.Families.VisibleFormer
import Proof.Families.FormalLevels
import ConLeche.Semantics.EvalGen

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness ConLeche.Sem ConLeche.Model ConLeche.SetTheory ConLeche.SetModel

def emptyWorld : World := ⟨fun _ => False,id,0,fun _ h => h.elim,fun _ _ h => h.elim⟩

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
    let normalized := ConLeche.closeTelescope (binderDomains n emptyWorld xs) 0 (.sort (level n u))
    (∃ ps, normalized.stripPis xs.length = some (ps,.sort (level n u))) ∧
    ∀ φ, evalS m.M φ (term n id t) = evalS m.M φ normalized := by
  dsimp only
  constructor
  · rw [← h.binderCount n emptyWorld]
    exact normalizedSpine _ _ _
  · intro φ
    obtain ⟨fr,leaves⟩ := closedFrame n id 0 t closed.1 closed.2
    have sc := closedScope (P := emptyWorld.available) t closed.1
    have fit : FvarsOk m.M φ ConLeche.σ₀ (term n id t) := by
      intro l hl
      have empty := leaves (.sort .zero) l hl
      simp [ConLeche.Expr.fvarLeaves] at empty
    have eq := h.formerValue terminal m ag φ emptyWorld ConLeche.σ₀ sc fr fit (formation φ)
    refine eq.trans ?_
    symm
    apply eval_closeTelescope
    apply closeOk_closeTelescope_of_scoped _ (ConLeche.ScB.sort _ _)
    intro k a mem
    have f := h.domainFrames m ag emptyWorld sc fr k a mem
    exact ⟨f.1,f.2.1⟩

theorem agreementsAtFormals {Γ : Context} {n : Names} {E : ConLeche.Env}
    (ag : CoreSoundness.Recursive.Agreements Γ.1 Γ.2 n E) (ps : List ConLeche.Name) :
    CoreSoundness.Recursive.Agreements Γ.1 Γ.2 (declarationNames n ps) E :=
  ⟨⟨ag.environment.primitiveLookup,ag.environment.boolCtorLookup,ag.environment.natCtorLookup,
    ag.environment.stringLookup,ag.environment.stringHead,ag.environment.natLookup,
    ag.environment.typeLookup,ag.environment.definitionLookup⟩,
    ⟨ag.projection.tableLookup⟩,ag.projectionBodies,⟨ag.structureEta.etaFlag⟩,
    ⟨ag.recursor.recLookup,ag.recursor.ctorLookup,ag.recursor.familyLookup,ag.recursor.itemLookup⟩,
    ⟨ag.recursorDomain.domain⟩,ag.recursorK,⟨ag.quotientLift.liftLookup,ag.quotientLift.mkLookup⟩,
    ⟨ag.quotientInd.indLookup⟩⟩

def preparedFormer (b : Block) (n : Names) (t : Expr) (xs : List Expr) (w : Level) : ConLeche.Expr :=
  let ps := familyFormals b.numUniverses
  let ns := declarationNames n b.recFormals
  let original := term (declarationNames n ps) id t
  formalTerm ps (if (ConLeche.formerResSort original).isSome then original else
    ConLeche.closeTelescope (binderDomains ns emptyWorld xs) 0 (.sort (level ns w)))

def preparedLevel (b : Block) (n : Names) (w : Level) : ConLeche.Level :=
  formalLevel (familyFormals b.numUniverses) (level (declarationNames n b.recFormals) w)

theorem normalizeFormer {annotations : Nat → Option Nat} {Γ : Context} {b : Block} {member : Member} {shifted terminal : Expr} {params pd : List Expr}
    {w : Level} {k : Nat} (count : params.length = k)
    (formed : ∃ u, HasSort Γ member.former.type u) (closed : Closed b.numUniverses member.former.type)
    (subst : LInst member.former.type (universes b.numUniverses b.large.toNat) shifted)
    (opening : Opens annotations Γ false 0 shifted params pd terminal) (endSort : Reduces Γ terminal (.sort w))
    (n : Names) {V : Type _} [ConLeche.SetTheory V] {env : ConLeche.Env} (m : EnvModel V env)
    (ag : CoreSoundness.Recursive.Agreements Γ.1 Γ.2 n env) :
    let cv := member.former.translate n (familyFormals b.numUniverses)
    let normalized := preparedFormer b n member.former.type params w
    let result := preparedLevel b n w
    ∃ domains, normalized.stripPis k = some (domains,.sort result) ∧
      (∀ φ, evalS m.M φ cv.type = evalS m.M φ normalized) ∧
      (ConLeche.formerDefHeaded cv = false → cv.type = normalized) := by
  intro cv normalized result
  let ps := familyFormals b.numUniverses
  let ns := declarationNames n b.recFormals
  let norm := ConLeche.closeTelescope (binderDomains ns emptyWorld params) 0 (.sort (level ns w))
  have instEq : term ns id shifted = cv.type := translatedShift b n id subst
  have shiftBounds {e e' : Expr} {us : List Level} (h : LInst e us e') :
      e'.fvb = e.fvb ∧ e'.lbr = e.lbr := by
    induction h <;> simp_all [Expr.lbr,Expr.fvb]
  have cb := shiftBounds subst
  obtain ⟨_,formed⟩ := formed
  have checked := formed.closedDenotation m (agreementsAtFormals (Γ := Γ) ag (familyFormals b.numUniverses)) closed
  obtain ⟨⟨ds,st⟩,ev⟩ := normalizedFormer opening endSort ns m (agreementsAtFormals (Γ := Γ) ag b.recFormals)
    ⟨cb.1.trans closed.1,cb.2.trans closed.2.1⟩ (fun φ => instEq.symm ▸ checked φ)
  change norm.stripPis params.length = _ at st
  rw [count] at st
  rw [instEq] at ev
  let selected := if (ConLeche.formerResSort cv.type).isSome then cv.type else norm
  have declared : ConLeche.formerDefHeaded cv = false → cv.type = selected := by
    cases hr : ConLeche.formerResSort cv.type <;> simp [ConLeche.formerDefHeaded,selected,hr]
  have selectedSpine : ∃ doms, selected.stripPis k = some (doms,.sort (level ns w)) := by
    unfold selected
    split
    next h =>
      rw [← count]
      exact visibleFormer subst opening endSort n h
    next => exact ⟨ds,st⟩
  have selectedEval (φ) : evalS m.M φ cv.type = evalS m.M φ selected := by
    unfold selected
    split
    · rfl
    · exact ev φ
  obtain ⟨doms,hdoms⟩ := selectedSpine
  have bounded : cv.type.allLevelParamsDefined ps = true :=
    templateLevels n ps _ (by simpa [ps,familyFormals] using closed.2.2)
  have read (φ) : evalS m.M φ cv.type = evalS m.M φ normalized := by
    change _ = evalS _ _ (formalTerm ps selected)
    rw [show evalS m.M φ (formalTerm ps selected) = evalS m.M (restrictLv ps φ) selected from formalTerm_eval ..,
      ← selectedEval]
    exact eval_congr_φ (fun p hp => by simp [restrictLv,hp]) _ bounded
  have raw (h : ConLeche.formerDefHeaded cv = false) : cv.type = normalized := by
    change cv.type = formalTerm ps selected
    rw [← declared h,formalTerm_id ps cv.type bounded]
  have spine := formalTerm_spine hdoms ps
  exact ⟨_,spine,read,raw⟩

theorem BlockLevel.eval {u v : Level} (same : BlockLevel u v) (n : Names) (φ : ConLeche.Name → Nat) :
    (level n u).eval φ = (level n v).eval φ := by
  rcases same with rfl | ⟨_,left,right⟩
  · rfl
  · rw [readLevel,readLevel]
    exact (normValue _ left).trans (normValue _ right).symm

-- The two premises formerly supplied by the block reader (exposed Pi
-- telescope and semantic equality to the declared former) follow from
-- the staged term rule, including when a cursor reduces before opening.
theorem PlainMember.installFormer {roles annotations Γ b member}
    (family : PlainMember roles annotations Γ b member) (closed : Closed b.numUniverses member.former.type)
    {shifted terminal : Expr} {params pd : List Expr} {w : Level}
    (np : params.length = b.numParams) (subst : LInst member.former.type (universes b.numUniverses b.large.toNat) shifted)
    (opening : Opens annotations Γ false 0 shifted params pd terminal) (endSort : Reduces Γ terminal (.sort w))
    (n : Names) {V : Type _} [ConLeche.SetTheory V] {env : ConLeche.Env} (m : EnvModel V env)
    (ag : CoreSoundness.Recursive.Agreements Γ.1 Γ.2 n env)
    (fresh : env.find? (n.constant member.former.index) = none)
    (ordinary : ConLeche.reservedBasisNames.contains (n.constant member.former.index) = false)
    (literal : ConLeche.litGuardNames.contains (n.constant member.former.index) = false)
    (op : n.constant member.former.index ∉ ConLeche.natOpNames)
    (divmod : n.constant member.former.index ∉ ConLeche.natDivModNames)
    (off : OffBase env m.M) (cover : LfpCover m []) :
    let cv := member.former.translate n (familyFormals b.numUniverses)
    let normalized := preparedFormer b n member.former.type params w
    let result := preparedLevel b n w
    ∃ domains, normalized.stripPis b.numParams = some (domains,.sort result) ∧
      (∀ φ, evalS m.M φ cv.type = evalS m.M φ normalized) ∧
      (ConLeche.formerDefHeaded cv = false → cv.type = normalized) ∧
      let p := singleBlock b member n normalized result
      let caps := ConLeche.blockCapsAt p 0 b.recursive
      let E := env.consC (.indInfo cv caps)
      ∃ m' : EnvModel V E, AgreeOn env m.M m'.M ∧ OffBase E m'.M ∧
        LfpCover m' [cv.name] ∧ m'.M cv.name = (BlockData.ofRun m.M p [[]]).formerLeaf 0 ∧
        E.find? cv.name = some (.indInfo cv caps) ∧ m'.lfpBlocks = m.lfpBlocks := by
  intro cv normalized result
  obtain ⟨domains,spine,read,raw⟩ := normalizeFormer np family.formed closed subst opening endSort n m ag
  refine ⟨domains,spine,read,raw,?_⟩
  apply VLean.Core.Families.installFormer family.formed closed (singleBlock b member n normalized result) [[]]
    (Nat.zero_lt_succ 0) n cv rfl (by change (familyFormals _).length = _; simp [familyFormals])
    rfl domains result _ (fun _ => rfl) m read (agreementsAtFormals (Γ := Γ) ag (familyFormals b.numUniverses)) fresh ordinary literal op divmod off cover
  change normalized.stripPis (b.numParams + member.numIndices) = _
  rw [family.indexFree,Nat.add_zero]
  exact spine

end VLean.Core.Families
