import Proof.Families.RecursiveFrame
import Proof.Families.RecursiveOpening
import Proof.Families.IndexedMotive
import Proof.Families.IndexedBranch

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.SetTheory.Tower

variable {V : Type _} [ConLeche.SetTheory V]

def RecursiveFrame.motive {roles ann Γ b m} (o : RecursiveFrame roles ann Γ b m) : Expr :=
  .fvar o.motiveDepth o.motiveType

def RecursiveFrame.majorType {roles ann Γ b m} (o : RecursiveFrame roles ann Γ b m) : Expr :=
  apps (.const m.former.index (universes b.numUniverses b.large.toNat)) (o.params ++ o.indices)

def RecursiveFrame.major {roles ann Γ b m} (o : RecursiveFrame roles ann Γ b m) : Expr := .fvar o.majorDepth o.majorType

def RecursiveFrame.prefixVars {roles ann Γ b m} (o : RecursiveFrame roles ann Γ b m) := o.params ++ o.motive :: o.minors

/-- A fitting recursor prefix types each of its own binders. -/
theorem RecursiveFrame.readPrefix {roles ann Γ b member} (o : RecursiveFrame roles ann Γ b member)
    (n : Names) {M : ConLeche.Name → List Nat → V} (φ : ConLeche.Name → Nat) (σ : Nat → V) (xs : List V)
    (placed : argumentValues σ o.prefixVars = xs)
    (closed : Closed (b.numUniverses+b.large.toNat) member.recursor.type)
    (fit : FitsS (teleS M φ o.prefixVars.length (member.recursor.translate n b.recFormals).type) xs) :
    ∀ x ∈ o.prefixVars, σ (localDepth x) ∈ˢ eval M φ σ ConLeche.ρ₀
      (term (declarationNames n b.recFormals) id (localDomain x)) := by
  let ns := declarationNames n b.recFormals
  let T := (member.recursor.translate n b.recFormals).type
  have orig := reopenBinders (fun _ _ _ _ _ => id) o.recursor.typeShape ns id
  change OpensAs (((o.prefixVars ++ o.indices) ++ [o.major]).map (term ns id)) T _ at orig
  simp only [List.append_assoc,List.map_append] at orig
  obtain ⟨_,opened⟩ := orig.first
  have ord : OrderedBinders o.prefixVars := (orderedOfLocals o.recursor.localOrder).left.left
  have noVar : T.hasFvar = false := by
    suffices ∀ t : Expr, t.fvb = 0 → (term ns id t).hasFvar = false from this _ closed.1
    intro t; induction t <;> simp_all [term,Expr.fvb,ConLeche.Expr.hasFvar]
  have vals : FitsS (evalTele M φ σ (o.prefixVars.map (term ns id)).length ConLeche.ρ₀ T)
      ((o.prefixVars.map (term ns id)).map (eval M φ σ ConLeche.ρ₀)) := by
    rw [argumentsEval ns σ _ _ ord,placed,List.length_map,evalTele_fvar_irrel σ ConLeche.σ₀ _ _ noVar]; exact fit
  intro x hx
  have hit := List.mem_map_of_mem (f := term ns id) hx
  rw [ord.locals _ hx] at hit
  exact opened.members σ ConLeche.ρ₀ vals _ _ hit

/-- At a fitting prefix and constructor spine, read the recursor prefix
and the actual readout's fields in a single valuation. -/
theorem RecursiveFrame.constructorArguments {roles ann Γ b member} (o : RecursiveFrame roles ann Γ b member)
    (family : RecursiveMember roles ann Γ b member)
    (openFormer : Opens ann Γ false 0 o.shifted (o.params ++ o.indices) (o.paramDomains ++ o.indexDomains) o.terminal)
    {ctor : Constructor} {minor : Expr} {recursive : Bool} {names : Names}
    (r : RecursiveConstructorReadout ann (withTypes Γ b roles b.formers) (withTypes Γ b roles b.entries)
      b member ctor o.params o.prefixVars o.motive minor o.blockLevel recursive names)
    (formed : ∃ u, HasSort (withTypes Γ b roles b.formers) ctor.type u)
    (fc : Closed b.numUniverses member.former.type) (cc : Closed b.numUniverses ctor.type)
    (rc : Closed (b.numUniverses+b.large.toNat) member.recursor.type)
    (n : Names) {E : ConLeche.Env} (m : EnvModel V E)
    (old : Agreements Γ.1 Γ.2 n E)
    (staged : let G := withTypes Γ b roles b.formers; Agreements G.1 G.2 n E)
    (φ : ConLeche.Name → Nat) (xs fs : List V)
    (prefixFit : FitsS (teleS m.M φ o.prefixVars.length (member.recursor.translate n b.recFormals).type) xs)
    (ctorFit : FitsS (teleS m.M φ (b.numParams+ctor.numFields)
      (ctor.toConstant.translate n (familyFormals b.numUniverses)).type) (xs.take b.numParams ++ fs)) :
    let ns := declarationNames n b.recFormals
    ∃ raw : Nat → V, argumentValues raw o.prefixVars = xs ∧ argumentValues raw r.fields = fs ∧
      xs.take b.numParams = argumentValues raw o.params ∧
      xs.getD b.numParams empty = raw o.motiveDepth ∧
      BinderMembers (M := m.M) (φ := φ) raw ConLeche.ρ₀ ((o.prefixVars ++ r.fields).map (term ns id)) := by
  intro ns
  let T := (ctor.toConstant.translate n (familyFormals b.numUniverses)).type
  let ΓF := withTypes Γ b roles b.formers
  have order : OrderedBinders o.prefixVars := (orderedOfLocals o.recursor.localOrder).left.left
  have plen := prefixFit.length_eq
  have takeLen : (xs.take b.numParams).length = b.numParams := by
    rw [List.length_take,plen,← o.former.paramCount]; simp [RecursiveFrame.prefixVars]
  have len := ctorFit.length_eq
  rw [List.length_append,takeLen] at len
  have flen : fs.length = r.fields.length := by rw [r.fieldCount]; exact Nat.add_left_cancel len
  obtain ⟨raw,both⟩ := placeArguments (order.join r.fieldOrder) (xs ++ fs) (by simp [plen,flen])
  have both : argumentValues raw o.prefixVars ++ argumentValues raw r.fields = xs ++ fs := by
    simpa only [argumentValues,List.map_append] using both
  have valP : argumentValues raw o.prefixVars = xs := by
    have eq := congrArg (List.take xs.length) both
    simpa only [List.take_left' (show (argumentValues raw o.prefixVars).length = xs.length by simp [argumentValues,plen]),
      List.take_left] using eq
  have valF : argumentValues raw r.fields = fs := by rw [valP] at both; exact List.append_cancel_left both
  have prefixList : xs = argumentValues raw o.params ++ raw o.motiveDepth :: argumentValues raw o.minors := by
    simpa [argumentValues,RecursiveFrame.prefixVars,RecursiveFrame.motive,localDepth] using valP.symm
  have psize : (argumentValues raw o.params).length = b.numParams := by simp [argumentValues,o.former.paramCount]
  have pv : xs.take b.numParams = argumentValues raw o.params := by rw [prefixList,List.take_left' psize]
  have motiveVal : xs.getD b.numParams empty = raw o.motiveDepth := by simp [prefixList,List.getD_eq_getElem?_getD,psize]
  have frm := formedShift cc formed r.shift n m staged φ
  have locs := (openFormer.sharedLocals m (agreementsAtFormals (Γ := Γ) old b.recFormals)
    (formedShift fc family.formed o.former.shift n m old φ)).take o.params.length
  rw [List.take_append_length] at locs
  have size := r.rawTelescope.rawMembers m (agreementsAtFormals (Γ := ΓF) staged b.recFormals)
    frm (by simpa only [List.take_append_length] using locs) raw (fun _ z => False.elim z)
  have args : argumentValues raw (o.params ++ r.fields) = xs.take b.numParams ++ fs := by
    simp only [argumentValues,List.map_append]
    change argumentValues raw o.params ++ argumentValues raw r.fields = _
    rw [pv,valF]
  have tv : term ns emptyWorld.index r.shifted = T := translatedShift b n _ r.shift
  have annotations := size (by
    change FitsS (evalTele _ _ _ _ _ (term ns emptyWorld.index r.shifted)) (argumentValues raw _)
    rw [tv,List.length_append,o.former.paramCount,r.fieldCount,args]; exact ctorFit)
  refine ⟨raw,valP,valF,pv,motiveVal,?_⟩
  intro k B mem
  obtain ⟨x,hx,var⟩ := List.mem_map.mp mem
  have typ := (List.mem_append.mp hx).elim (o.readPrefix n φ raw xs valP rc prefixFit x)
    (fun hx => annotations x (List.mem_append_right _ hx))
  rw [(order.join r.fieldOrder).locals _ hx] at var
  change ConLeche.Expr.fvar (localDepth x) _ = .fvar k B at var
  obtain ⟨rfl,rfl⟩ := ConLeche.Expr.fvar.inj var
  exact typ

end VLean.Core.Families
