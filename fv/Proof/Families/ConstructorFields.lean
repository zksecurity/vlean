import Proof.Families.NormalizedFormer
import Proof.Families.SharedBinders
import Proof.Families.Syntax
import ConLeche.Model.Inductives.BlockOverride

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness ConLeche.Model ConLeche.Model.Rules ConLeche.Sem
open ConLeche.SetModel ConLeche.SetTheory ConLeche.SetTheory.Tower

theorem formedShift {Γ : Context} {b : Block} {t s : Expr}
    (closed : Closed b.numUniverses t) (h : ∃ u, HasSort Γ t u)
    (shift : LInst t (universes b.numUniverses b.large.toNat) s)
    (n : Names) {V : Type _} [ConLeche.SetTheory V] {env : ConLeche.Env} (m : EnvModel V env)
    (ag : CoreSoundness.Recursive.Agreements Γ.1 Γ.2 n env) (φ : ConLeche.Name → Nat) :
    FormedAt m.M φ (declarationNames n b.recFormals) emptyWorld ConLeche.σ₀ s := by
  let ns := declarationNames n b.recFormals
  have preserve {t' s' : Expr} {us : List Level} (i : LInst t' us s') :
      s'.fvb = t'.fvb ∧ s'.lbr = t'.lbr := by induction i <;> simp_all [Expr.lbr,Expr.fvb]
  have bounds := preserve shift
  have cs := bounds.1.trans closed.1
  obtain ⟨fr,noLeaves⟩ := closedFrame ns id 0 s cs (bounds.2.trans closed.2.1)
  obtain ⟨u,sort⟩ := h
  refine ⟨closedScope _ cs,fr,?_,?_⟩
  · intro l hl
    have none := noLeaves (.sort .zero) l hl
    simp [ConLeche.Expr.fvarLeaves] at none
  · change WellDenotedTy _ _ _ _ (term ns id s)
    rw [translatedShift b n id shift]
    exact sort.closedDenotation m (agreementsAtFormals (Γ := Γ) ag _) closed φ

-- Both derivations run in the same model: the former uses the old
-- agreements and its constructor uses the agreements at the former stage.
-- The resulting parameter fits and field bounds refer to the raw stored type.
theorem PlainConstructor.fieldTelescopeAt {Γ ΓF ΓR : Context} {roles : Roles}
    {annotations : Nat → Option Nat} {b : Block} {member : Member} {c : Constructor}
    {params pre pd : List Expr} {motive minor shifted z : Expr} {result : Level} {erased : Bool}
    (family : PlainMember roles annotations Γ b member)
    (fshift : LInst member.former.type (universes b.numUniverses b.large.toNat) shifted)
    (formerOpen : Opens annotations Γ false 0 shifted params pd z)
    (ctor : PlainConstructor annotations ΓF ΓR b member c params pre motive minor result erased)
    (formerClosed : Closed b.numUniverses member.former.type) (ctorClosed : Closed b.numUniverses c.type)
    (n : Names) {V : Type _} [ConLeche.SetTheory V] {env : ConLeche.Env} (m : EnvModel V env)
    (old : CoreSoundness.Recursive.Agreements Γ.1 Γ.2 n env)
    (staged : CoreSoundness.Recursive.Agreements ΓF.1 ΓF.2 n env) (φ : ConLeche.Name → Nat) :
    let ns := declarationNames n b.recFormals
    let T := (c.toConstant.translate n (familyFormals b.numUniverses)).type
    let pars := parameterTele m.M φ ns emptyWorld ConLeche.σ₀ params
    TeleEq (teleS m.M φ params.length T) pars ∧
    ∀ u, (∀ l, (Zero result ∨ Leq l result) → (erased = true → l.isZero = true) →
      (level ns l).eval φ ≤ u) → ∀ ps, FitsS pars ps →
      TeleIn u
        (evalTele m.M φ ConLeche.σ₀ c.numFields (pushList ps ConLeche.ρ₀) (piBody params.length T)) := by
  intro ns T pars
  obtain ⟨ct,fs,pds,ds,_,_,ls,shift,op,lpd,lf,_,_,ld,sorts,erasure,_⟩ := ctor.shape
  have formed := formedShift ctorClosed ctor.formed shift n m staged φ
  have before := formedShift formerClosed family.formed fshift n m old φ
  have locals := formerOpen.sharedLocals m (agreementsAtFormals (Γ := Γ) old _) before
  have g := agreementsAtFormals (Γ := ΓF) staged b.recFormals
  have eq := sharedTele op m g formed locals
  have tr : term ns emptyWorld.index ct = T := translatedShift b n _ shift
  rw [tr] at eq
  refine ⟨eq,fun u bound ps hp => ?_⟩
  have inputs : ∀ a ∈ ds, ∃ l, HasSort ΓF a l ∧ (level ns l).eval φ ≤ u := by
    intro a ha
    obtain ⟨i,hi⟩ := List.getElem?_of_mem ha
    have le : i < ls.length := ld ▸ (List.getElem?_eq_some_iff.mp hi).1
    obtain ⟨sort,cmp⟩ := sorts i _ _ hi (List.getElem?_eq_getElem le)
    refine ⟨ls[i],sort,bound _ cmp (fun yes => ?_)⟩
    rw [yes] at erasure
    exact List.all_eq_true.mp erasure.symm _ (List.getElem_mem ..)
  have size := op.fieldUniverse m g u formed (by simpa using locals) (by simpa [← lpd] using inputs)
  have st := op.rawSpine ns emptyWorld.index
  rw [tr,List.length_append,lf] at size st
  exact size.afterParams _ _ _ _ ps _ (Rules.stripPis_mono st (Nat.le_add_right ..)) (eq.fitsS_iff.mpr hp)

theorem PlainConstructor.fieldTelescope {Γ ΓF ΓR : Context} {roles : Roles}
    {annotations : Nat → Option Nat} {b : Block} {member : Member} {c : Constructor}
    {params pre pd : List Expr} {motive minor shifted z : Expr} {result : Level} {erased : Bool}
    (family : PlainMember roles annotations Γ b member)
    (fshift : LInst member.former.type (universes b.numUniverses b.large.toNat) shifted)
    (formerOpen : Opens annotations Γ false 0 shifted params pd z)
    (ctor : PlainConstructor annotations ΓF ΓR b member c params pre motive minor result erased)
    (formerClosed : Closed b.numUniverses member.former.type) (ctorClosed : Closed b.numUniverses c.type)
    (n : Names) {V : Type _} [ConLeche.SetTheory V] {env : ConLeche.Env} (m : EnvModel V env)
    (old : CoreSoundness.Recursive.Agreements Γ.1 Γ.2 n env)
    (staged : CoreSoundness.Recursive.Agreements ΓF.1 ΓF.2 n env) (φ : ConLeche.Name → Nat) :
    let ns := declarationNames n b.recFormals
    let T := (c.toConstant.translate n (familyFormals b.numUniverses)).type
    let pars := parameterTele m.M φ ns emptyWorld ConLeche.σ₀ params
    TeleEq (teleS m.M φ params.length T) pars ∧
    ∀ ps, FitsS pars ps → (∃ ψ, (level ns result).eval ψ ≠ 0) →
      TeleIn ((level ns result).eval φ)
        (evalTele m.M φ ConLeche.σ₀ c.numFields (pushList ps ConLeche.ρ₀) (piBody params.length T)) := by
  intro ns T pars
  obtain ⟨parsEq,fields⟩ := ctor.fieldTelescopeAt family fshift formerOpen formerClosed ctorClosed n m old staged φ
  refine ⟨parsEq,fun ps hp pos => fields _ (fun l cmp _ => ?_) ps hp⟩
  rcases cmp with hz | le
  · obtain ⟨ψ,hψ⟩ := pos
    have eq : (level ns result).eval ψ = 0 := zeroEval _ _ hz
    exact (hψ eq).elim
  · exact levelComparison ns φ l result le

-- The body used in the fixed point differs from the opened constructor
-- only in its terminal. Its field telescope can therefore be read at
-- arbitrary hole values, even before the fixed point is known to fit.
private theorem sameFieldDomains {V : Type _} [ConLeche.SetTheory V]
    {M : ConLeche.Name → List Nat → V} {φ : ConLeche.Name → Nat} {σ : Nat → V}
    {k : Nat} {C B z t : ConLeche.Expr} {ds : List ConLeche.Expr}
    (c : C.stripPis k = some (ds,z)) (b : B.stripPis k = some (ds,t)) (ρ : Nat → V) :
    evalTele M φ σ k ρ C = evalTele M φ σ k ρ B := by
  induction k generalizing C B ds ρ with
  | zero => rfl
  | succ k ih =>
    cases C <;> try contradiction
    cases B <;> try contradiction
    simp only [ConLeche.Expr.stripPis,Option.map_eq_some_iff] at c b
    obtain ⟨⟨xs,R⟩,hc,hc'⟩ := c
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hc'
    obtain ⟨⟨ys,T⟩,hb,hb'⟩ := b
    obtain ⟨same,rfl⟩ := Prod.mk.inj hb'
    obtain ⟨rfl,rfl⟩ := List.cons.inj same
    simp only [evalTele]
    congr 1
    funext y
    exact ih hc hb _

theorem constructorFieldValues {p : ConLeche.BlockShape} {c j : Nat}
    {B rawEnd crestEnd : ConLeche.Expr} {ds : List ConLeche.Expr}
    (opened : ConLeche.instPisWith (ConLeche.nestPhs p.nP) (blkCtor p c j).1.type = some B)
    (raw : B.stripPis (blkCtor p c j).2 = some (ds,rawEnd))
    (crest : (blkCrest p c j).stripPis (blkCtor p c j).2 = some (ds,crestEnd))
    (canonical : ConLeche.nestCanonCrest p.memberNames (p.lps.map .param) p.nP (blkCtor p c j).1.type = some (blkCrest p c j))
    (clear : (blkCrest p c j).nestOcc p.memberNames 0 0 = false)
    (full : ((blkCtor p c j).1.type.stripPis (p.nP + (blkCtor p c j).2)).isSome = true)
    {V : Type _} [ConLeche.SetTheory V] {env : ConLeche.Env} {M M' : ConLeche.Name → List Nat → V}
    (agree : AgreeOff env p.memberNames M M') (isorts : List (List ConLeche.Level))
    (φ : ConLeche.Name → Nat) (ps hs : List V) (len : ps.length = p.nP)
    (closed : (blkCtor p c j).1.type.hasFvar = false) (refs : (blkCtor p c j).1.type.constsResolve env = true) :
    (BlockData.ofRun M p isorts).fields φ c j ps hs =
      evalTele M' φ ConLeche.σ₀ (blkCtor p c j).2 (pushList ps ConLeche.ρ₀) (piBody p.nP (blkCtor p c j).1.type) := by
  have args : ∀ a ∈ ConLeche.nestPhs p.nP, a.looseBVarsBounded 0 = true := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    rfl
  have bodyClosed := ConLeche.Expr.not_hasFvar_of_fvarsBelow_zero (Rules.fvarsBelow_piBody p.nP
    (ConLeche.Expr.WScoped.of_not_hasFvar (d := 0) closed).fvarsBelow)
  change evalTele M φ (crestVal ps hs) _ _ _ = _
  rw [evalTele_congr_off agree _ _ (nestCanonCrest_constsResolve refs canonical) clear,
    sameFieldDomains crest raw,
    (evalTele_instPisWith (ConLeche.nestPhs p.nP) _ ConLeche.ρ₀ args (by simpa only [nestPhs_length] using full) opened).2.1,
    nestPhs_map_eval,range_map_crestVal len,nestPhs_length]
  exact evalTele_fvar_irrel _ _ _ _ bodyClosed

theorem ConstructorSyntax.fieldValues {p : ConLeche.BlockShape} {c j : Nat} (h : ConstructorSyntax p c j)
    {V : Type _} [ConLeche.SetTheory V] {env : ConLeche.Env} {M M' : ConLeche.Name → List Nat → V}
    (agree : AgreeOff env p.memberNames M M') (isorts : List (List ConLeche.Level))
    (φ : ConLeche.Name → Nat) (ps hs : List V) (len : ps.length = p.nP)
    (closed : (blkCtor p c j).1.type.hasFvar = false) (refs : (blkCtor p c j).1.type.constsResolve env = true) :
    (BlockData.ofRun M p isorts).fields φ c j ps hs =
      evalTele M' φ ConLeche.σ₀ (blkCtor p c j).2 (pushList ps ConLeche.ρ₀) (piBody p.nP (blkCtor p c j).1.type) := by
  obtain ⟨B,endTy,opened,raw⟩ := h.openedFields
  obtain ⟨ds,st⟩ := h.storedResult
  exact constructorFieldValues opened raw h.crest h.canonical h.clear (by rw [st]; rfl) agree isorts φ ps hs len closed refs

end VLean.Core.Families
