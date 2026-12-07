import Proof.Families.IndexedPublicIdx
import Proof.Families.IndexedEndpoint
import Proof.Families.IndexedPublicReads
import Proof.Families.DropInductionHypotheses
import ConLeche.Verify.Inductives.ReplaceApps
import ConLeche.Verify.Inductives.NestScope
import ConLeche.Verify.Leaves
import ConLeche.Verify.InferLeaves

/-
The public result indices of a constructor, over an arbitrary ordered recursor prefix.

Setting: a constructor `c` of a family with `b.numParams` source parameters `params`, opened (raw,
at the `LInst`-shifted stored type) at `params ++ fields` with result indices `resultIndices`; the
stored translated constructor type is closed.  What is proved, with no reference to the family's
frame record:

* `SharedPublicIndices.raw_eq`: the opened indices, translated, are the stored indices `raw`
  substituted at the opened variables (one simultaneous `instantiateLift`);
* `SharedPublicIndices.closed_eq`: for an ordered prefix `Pre` whose first `b.numParams` entries are
  the parameters, a minor slot `q` with `b.numParams ≤ q < b.recPrefix`, and ordered fields after the
  prefix, closing the translated indices over the fields and the prefix up to `q`, then lifting
  past the later prefix binders, is the stored indices instantiated at `explicitParams`;
* `SharedPublicIndices.leaves`, `.bounded`, `.absent`: the translated indices are closed and their
  free variables are among the opened variables' own, so they avoid every later variable
  (`DropInductionHypotheses.dropHypotheses` then removes the induction-hypothesis slots).
-/
set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission

namespace SharedPublicIndices

/-- The opened variables are bvar-closed, and a closed stored type is bvar- and fvar-free. -/
theorem closedType {b : Block} {c : Constructor} (n : Names)
    (closed : Closed b.numUniverses c.type) :
    let T := (c.toConstant.translate n (familyFormals b.numUniverses)).type
    T.hasFvar = false ∧ T.looseBVarsBounded 0 = true := by
  intro T
  refine ⟨?_,?_⟩
  · have noVar (e : Expr) (h : e.fvb = 0) :
        (term (declarationNames n (familyFormals b.numUniverses)) id e).hasFvar = false := by
      induction e <;> simp_all [Expr.fvb,term,ConLeche.Expr.hasFvar]
    exact noVar _ closed.1
  · apply ConLeche.Expr.looseBVarsBounded_iff.mpr
    change (term _ _ _).bvarBound ≤ 0
    rw [boundedTerm,closed.2.1]
    exact Nat.le_refl _

/-- The opened translated constructor type: the stored type instantiated at the opened variables
reads off the translated result. -/
theorem opened {ann Γ} {b : Block} {m : Member} {c : Constructor} (n : Names)
    {params fields ds resultIndices : List Expr} {shifted : Expr}
    (shift : LInst c.type (universes b.numUniverses b.large.toNat) shifted)
    (telescope : Opens ann Γ true params.length shifted (params ++ fields) ds
      (apps (.const m.former.index (universes b.numUniverses b.large.toNat)) (params ++ resultIndices))) :
    ConLeche.instPisWith ((params ++ fields).map (term (declarationNames n b.recFormals) id))
        (c.toConstant.translate n (familyFormals b.numUniverses)).type =
      some (term (declarationNames n b.recFormals) id
        (apps (.const m.former.index (universes b.numUniverses b.large.toNat)) (params ++ resultIndices))) := by
  have normalized : term (declarationNames n b.recFormals) id shifted =
      (c.toConstant.translate n (familyFormals b.numUniverses)).type := translatedShift b n id shift
  have h := telescope.rawInstPis (declarationNames n b.recFormals)
  rwa [normalized] at h

theorem openedClosed {b : Block} {params fields : List Expr}
    (frame : OrderedBinders (params ++ fields)) (n : Names) :
    ∀ a ∈ (params ++ fields).map (term (declarationNames n b.recFormals) id),
      a.looseBVarsBounded 0 = true := by
  intro a ha
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
  rw [frame.locals x hx]; rfl

/-- **The opened indices are the stored indices at the opened variables**. -/
theorem raw_eq {ann Γ} {b : Block} {m : Member} {c : Constructor} (n : Names)
    {params fields ds resultIndices : List Expr} {shifted : Expr}
    (shift : LInst c.type (universes b.numUniverses b.large.toNat) shifted)
    (telescope : Opens ann Γ true params.length shifted (params ++ fields) ds
      (apps (.const m.former.index (universes b.numUniverses b.large.toNat)) (params ++ resultIndices)))
    (paramCount : params.length = b.numParams) (fieldCount : fields.length = c.numFields)
    (frame : OrderedBinders (params ++ fields))
    {bs raw : List ConLeche.Expr}
    (stored : (c.toConstant.translate n (familyFormals b.numUniverses)).type.stripPis
        (b.numParams + c.numFields) =
      some (bs,ConLeche.Expr.mkAppN (.const (n.constant m.former.index) ((familyFormals b.numUniverses).map .param))
        (ConLeche.structPsAt c.numFields b.numParams ++ raw))) :
    resultIndices.map (term (declarationNames n b.recFormals) id) =
      raw.map (fun a => a.instantiateLift
        ((params ++ fields).map (term (declarationNames n b.recFormals) id)).reverse 0) := by
  let ns := declarationNames n b.recFormals
  let xs := (params ++ fields).map (term ns id)
  have hlen : xs.length = b.numParams + c.numFields := by simp [xs,paramCount,fieldCount]
  have inst := opened (m := m) n shift telescope
  have read := instPisWith_eq_instantiateLift xs (openedClosed frame n) (hlen ▸ stored) inst
  have headB : ∃ nm us, (ConLeche.Expr.mkAppN (.const (n.constant m.former.index)
      ((familyFormals b.numUniverses).map .param))
      (ConLeche.structPsAt c.numFields b.numParams ++ raw)).getAppFn = .const nm us :=
    ⟨n.constant m.former.index,(familyFormals b.numUniverses).map .param,
      by simp [ConLeche.Expr.getAppFn_mkAppN,ConLeche.Expr.getAppFn]⟩
  have args := congrArg ConLeche.Expr.getAppArgs read
  rw [ConLeche.Model.getAppArgs_instantiateLift _ _ _ headB] at args
  have lhsArgs : (term ns id (apps (.const m.former.index (universes b.numUniverses b.large.toNat))
      (params ++ resultIndices))).getAppArgs = (params ++ resultIndices).map (term ns id) := by
    unfold apps
    rw [RecursorProof.translateApps,ConLeche.Expr.getAppArgs_mkAppN]
    rfl
  rw [lhsArgs] at args
  simp only [ConLeche.Expr.getAppArgs_mkAppN,ConLeche.Expr.getAppArgs,List.nil_append,
    List.map_append] at args
  have := congrArg (List.drop params.length) args
  rw [List.drop_left' (by simp),List.drop_left' (by simp [ConLeche.structPsAt,paramCount])] at this
  exact this

/-- **The translated indices only mention the opened variables** (hereditarily through their
annotations). -/
theorem leaves {ann Γ} {b : Block} {m : Member} {c : Constructor} (n : Names)
    {params fields ds resultIndices : List Expr} {shifted : Expr}
    (shift : LInst c.type (universes b.numUniverses b.large.toNat) shifted)
    (telescope : Opens ann Γ true params.length shifted (params ++ fields) ds
      (apps (.const m.former.index (universes b.numUniverses b.large.toNat)) (params ++ resultIndices)))
    (closed : Closed b.numUniverses c.type) :
    ∀ a ∈ resultIndices, ∀ l ∈ (term (declarationNames n b.recFormals) id a).fvarLeaves,
      ∃ x ∈ params ++ fields, l ∈ (term (declarationNames n b.recFormals) id x).fvarLeaves := by
  intro a ha l hl
  let ns := declarationNames n b.recFormals
  have inst := opened (m := m) n shift telescope
  have noLeaves : ∀ l, l ∉ (c.toConstant.translate n (familyFormals b.numUniverses)).type.fvarLeaves := by
    intro l hl
    rw [ConLeche.Expr.fvarLeaves_eq_nil_of_not_hasFvar (closedType (b := b) n closed).1] at hl
    cases hl
  have lhsArgs : (term ns id (apps (.const m.former.index (universes b.numUniverses b.large.toNat))
      (params ++ resultIndices))).getAppArgs = (params ++ resultIndices).map (term ns id) := by
    unfold apps
    rw [RecursorProof.translateApps,ConLeche.Expr.getAppArgs_mkAppN]
    rfl
  have inArgs : term ns id a ∈ (term ns id (apps (.const m.former.index
      (universes b.numUniverses b.large.toNat)) (params ++ resultIndices))).getAppArgs := by
    rw [lhsArgs]
    exact List.mem_map.mpr ⟨a,List.mem_append_right _ ha,rfl⟩
  have inResult := ConLeche.fvarLeaves_getAppArgs inArgs l hl
  rcases ConLeche.fvarLeaves_instPisWith inst l inResult with bad | ⟨y,hy,hly⟩
  · exact (noLeaves l bad).elim
  · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    exact ⟨x,hx,hly⟩

/-- **The translated indices are bvar-closed**. -/
theorem bounded {ann Γ} {b : Block} {m : Member} {c : Constructor} (n : Names)
    {params fields ds resultIndices : List Expr} {shifted : Expr}
    (shift : LInst c.type (universes b.numUniverses b.large.toNat) shifted)
    (telescope : Opens ann Γ true params.length shifted (params ++ fields) ds
      (apps (.const m.former.index (universes b.numUniverses b.large.toNat)) (params ++ resultIndices)))
    (frame : OrderedBinders (params ++ fields))
    (closed : Closed b.numUniverses c.type) :
    ∀ a ∈ resultIndices, (term (declarationNames n b.recFormals) id a).looseBVarsBounded 0 = true := by
  intro a ha
  let ns := declarationNames n b.recFormals
  have inst := opened (m := m) n shift telescope
  have res := ConLeche.looseBVarsBounded_instPisWith (openedClosed frame n)
    (closedType (b := b) n closed).2 inst
  have lhsArgs : (term ns id (apps (.const m.former.index (universes b.numUniverses b.large.toNat))
      (params ++ resultIndices))).getAppArgs = (params ++ resultIndices).map (term ns id) := by
    unfold apps
    rw [RecursorProof.translateApps,ConLeche.Expr.getAppArgs_mkAppN]
    rfl
  have shape : term ns id (apps (.const m.former.index (universes b.numUniverses b.large.toNat))
      (params ++ resultIndices)) = ConLeche.Expr.mkAppN
        (term ns id (.const m.former.index (universes b.numUniverses b.large.toNat)))
        ((params ++ resultIndices).map (term ns id)) := by
    unfold apps
    rw [RecursorProof.translateApps]
  rw [shape] at res
  exact (looseBVarsBounded_mkAppN_args res).2 _
    (List.mem_map.mpr ⟨a,List.mem_append_right _ ha,rfl⟩)

/-- **No later variable occurs in the translated indices**: if no variable of `hs` occurs in the
opened variables' own leaves, none occurs in any translated index. -/
theorem absent {ann Γ} {b : Block} {m : Member} {c : Constructor} (n : Names)
    {params fields ds resultIndices : List Expr} {shifted : Expr}
    (shift : LInst c.type (universes b.numUniverses b.large.toNat) shifted)
    (telescope : Opens ann Γ true params.length shifted (params ++ fields) ds
      (apps (.const m.former.index (universes b.numUniverses b.large.toNat)) (params ++ resultIndices)))
    (closed : Closed b.numUniverses c.type) (hs : List Nat)
    (avoid : ∀ x ∈ params ++ fields, ∀ l ∈ (term (declarationNames n b.recFormals) id x).fvarLeaves,
      l.1 ∉ hs) :
    ∀ a ∈ resultIndices, ∀ l ∈ (term (declarationNames n b.recFormals) id a).fvarLeaves, l.1 ∉ hs := by
  intro a ha l hl
  obtain ⟨x,hx,hlx⟩ := leaves (m := m) n shift telescope closed a ha l hl
  exact avoid x hx l hlx

/-- **The closed and lifted public indices** (no induction hypotheses): over an ordered prefix `Pre`
whose first `b.numParams` entries are the parameters, a minor slot `q`, and ordered fields after the
prefix, closing the translated result indices over the fields and then the prefix up to `q`, and
lifting past the later prefix binders, is the stored indices instantiated at the prefix's parameter
variables. -/
theorem closed_eq {ann Γ} {b : Block} {m : Member} {c : Constructor} (n : Names)
    {params fields ds resultIndices Pre : List Expr} {shifted : Expr} {q : Nat}
    (shift : LInst c.type (universes b.numUniverses b.large.toNat) shifted)
    (telescope : Opens ann Γ true params.length shifted (params ++ fields) ds
      (apps (.const m.former.index (universes b.numUniverses b.large.toNat)) (params ++ resultIndices)))
    (fieldCount : fields.length = c.numFields)
    (order : OrderedBinders (Pre ++ fields)) (preLength : Pre.length = b.recPrefix)
    (paramPrefix : params = Pre.take b.numParams)
    (qLower : b.numParams ≤ q) (qUpper : q < b.recPrefix)
    (closed : Closed b.numUniverses c.type)
    {bs raw : List ConLeche.Expr}
    (stored : (c.toConstant.translate n (familyFormals b.numUniverses)).type.stripPis
        (b.numParams + c.numFields) =
      some (bs,ConLeche.Expr.mkAppN (.const (n.constant m.former.index) ((familyFormals b.numUniverses).map .param))
        (ConLeche.structPsAt c.numFields b.numParams ++ raw))) :
    resultIndices.map (fun a =>
        (bindLocalsAt fields.length ((Pre.map localDepth).take q)
          (bindLocals (fields.map localDepth) (term (declarationNames n b.recFormals) id a))).liftLooseBVars
            (b.recPrefix - q) fields.length) =
      raw.map (fun a => a.instantiateLift (explicitParams b).reverse c.numFields) := by
  let ns := declarationNames n b.recFormals
  let T := (c.toConstant.translate n (familyFormals b.numUniverses)).type
  let xs := (params ++ fields).map (term ns id)
  have np : params.length = b.numParams := by
    rw [paramPrefix]; simp; omega
  have nf := fieldCount
  have hlen : xs.length = b.numParams + c.numFields := by simp [xs,np,nf]
  have inc := List.pairwise_append.mp (List.map_append ▸ order.increasing)
  have frame : OrderedBinders (params ++ fields) := by
    refine ⟨fun x hx => order.locals x ?_,?_⟩
    · rcases List.mem_append.mp hx with h | h
      · exact List.mem_append_left _ (List.mem_of_mem_take (paramPrefix ▸ h))
      · exact List.mem_append_right _ h
    · rw [paramPrefix,List.map_append,List.map_take]
      have := order.increasing
      rw [List.map_append] at this
      exact (this.sublist (List.Sublist.append (List.take_sublist _ _) (List.Sublist.refl _)))
  obtain ⟨fv,bv⟩ := (closedType (b := b) n closed)
  obtain ⟨scope,fvfree⟩ := stripPis_body_scope _ stored 0 (closedType (b := b) n closed).2
  have E1 := raw_eq (m := m) n shift telescope np nf frame stored
  have hQlen : ((Pre.map localDepth).take q).length = q := by
    simp [preLength]; omega
  have hfk : (fields.map localDepth).Nodup := inc.2.1.imp (fun h => Nat.ne_of_lt h)
  have hQ : ((Pre.map localDepth).take q).Nodup :=
    (inc.1.imp (fun h => Nat.ne_of_lt h)).sublist (List.take_sublist _ _)
  have termFvar : ∀ x ∈ Pre ++ fields,
      term ns id x = .fvar (localDepth x) (term ns id (localDomain x)) := fun x hx =>
    (congrArg (term ns id) (order.locals x hx)).trans rfl
  have hVf : ∀ k, k < c.numFields → ∃ dd a, (fields.map localDepth)[c.numFields-1-k]? = some dd ∧
      xs.reverse[k]? = some (.fvar dd a) := by
    intro k hk
    have hi : c.numFields - 1 - k < fields.length := by omega
    obtain ⟨x,hx⟩ : ∃ x, fields[c.numFields-1-k]? = some x := ⟨_,List.getElem?_eq_getElem hi⟩
    have hmem : x ∈ Pre ++ fields := List.mem_append_right _ (List.mem_of_getElem? hx)
    refine ⟨localDepth x,term ns id (localDomain x),by simp [List.getElem?_map,hx],?_⟩
    rw [List.getElem?_reverse (by omega),hlen,List.getElem?_map,
      List.getElem?_append_right (by omega),show b.numParams + c.numFields - 1 - k - params.length =
        c.numFields - 1 - k by omega,hx]
    simp [termFvar x hmem]
  have hVp : ∀ k, k < b.numParams → ∃ dd a,
      ((Pre.map localDepth).take q)[b.numParams-1-k]? = some dd ∧
      xs.reverse[c.numFields+k]? = some (.fvar dd a) ∧ dd ∉ fields.map localDepth := by
    intro k hk
    have hi : b.numParams - 1 - k < params.length := by omega
    obtain ⟨x,hx⟩ : ∃ x, params[b.numParams-1-k]? = some x := ⟨_,List.getElem?_eq_getElem hi⟩
    have hxP : x ∈ Pre := by
      have := List.mem_of_getElem? hx
      rw [paramPrefix] at this
      exact List.mem_of_mem_take this
    have hmem : x ∈ Pre ++ fields := List.mem_append_left _ hxP
    refine ⟨localDepth x,term ns id (localDomain x),?_,?_,?_⟩
    · rw [List.getElem?_take_of_lt (by omega),List.getElem?_map]
      have hx' : Pre[b.numParams-1-k]? = some x := by
        rw [paramPrefix] at hx
        rwa [List.getElem?_take_of_lt (by omega)] at hx
      rw [hx']
      rfl
    · rw [List.getElem?_reverse (by omega),hlen,List.getElem?_map,
        List.getElem?_append_left (by omega),show b.numParams + c.numFields - 1 - (c.numFields + k) =
          b.numParams - 1 - k by omega,hx]
      simp [termFvar x hmem]
    · intro hin
      obtain ⟨y,hy,eq⟩ := List.mem_map.mp hin
      have := inc.2.2 (localDepth x) (List.mem_map_of_mem hxP) _ (List.mem_map_of_mem hy)
      omega
  have hEv : ∀ k, k < b.numParams → (explicitParams b).reverse[k]? = some (.bvar
      (((Pre.map localDepth).take q).length + (b.recPrefix - q) - 1 - (b.numParams - 1 - k))) := by
    intro k hk
    rw [List.getElem?_reverse (by simp [explicitParams]; omega)]
    simp only [explicitParams,List.length_map,List.length_range,List.getElem?_map,
      List.getElem?_range (show b.numParams - 1 - k < b.numParams by omega),hQlen]
    simp only [Option.map_some]
    congr 2
    omega
  have key := closeSubst_eq c.numFields b.numParams (b.recPrefix - q)
    (fields.map localDepth) ((Pre.map localDepth).take q) xs.reverse
    (explicitParams b).reverse hfk (by simp [nf]) hQ hVf hVp (by simp [hlen]) hEv
  rw [nf]
  have h := congrArg (List.map (fun x => (bindLocalsAt c.numFields
    ((Pre.map localDepth).take q) (bindLocals (fields.map localDepth) x)).liftLooseBVars
      (b.recPrefix - q) c.numFields)) E1
  rw [List.map_map,List.map_map] at h
  refine h.trans (List.map_congr_left fun r hr => ?_)
  have hb : r.looseBVarsBounded (b.numParams + c.numFields + 0) = true := by
    simpa using (looseBVarsBounded_mkAppN_args scope).2 r (List.mem_append_right _ hr)
  have hf : r.hasFvar = false := (hasFvar_mkAppN_args (fvfree fv)).2 r (List.mem_append_right _ hr)
  have := key r 0 hb hf
  simp only [Nat.add_zero,bindLocalsAt_zero] at this ⊢
  exact this

end SharedPublicIndices

end VLean.Core.Families
