/-
The statement's and the proofs' readings of the nonrecursive indexed family's recursor rules, as syntax.

For the stored record `indexedRecursorInfo` (rules `blockRule`) of an admitted `IndexedMember`
(`IndexedFrame`), con-leche's `iotaPartsOf` (the rule read off the recursor's own type) and
`iotaPartsAt` (read through the stored constructor) both exist.  What is proved:

* the frame (`IndexedFrame.iotaFrame_eq`): the rule prefix is the first `recPrefix` closed
  binder domains of the stored type, the motive level exists (`motiveLevel_some`);
* the minors (`IndexedFrame.minorDomain`, `minorsOf_eq`): `minorsOf` returns exactly the positions
  `numParams + 1 + j`, in constructor order, each a `∀` over the constructor's fields ending at
  the motive's bound variable;
* the statement's parts (`IndexedFrame.iotaPartsOf_eq`) as `explicitParts`: the fields' domains are
  the minor's annotations closed over the earlier fields and the prefix, lifted past the later
  prefix binders; the indices likewise; the levels and parameters are the family's;
* the proofs' parts (`iotaPartsAt_eq`): the constructor's own field domains and result arguments
  instantiated at the prefix's parameter variables (`explicitParams`);
* `publicRead_exists`: both exist for every rule, with equal levels and parameters.

* `IndexedFrame.idx_eq`, `publicRead`: the indices.  The opened constructor type is the stored type
instantiated at the parameter and field variables (`Opens.rawInstPis`), read as one substitution
(`instPisWith_eq_instantiateLift`); closing the substituted stored indices over the fields and the
prefix and lifting past the later prefix binders is their substitution at the prefix's parameter
variables (`closeSubst_eq`), so the proofs' `raw` are the statement's `resultIndices` closed.

The fields' domains are not claimed equal: the statement's are the minor's annotations, the proofs'
are the constructor's, which may differ by consumed annotations.
-/
import Proof.Families.IndexedMotiveLevel
import Proof.Families.IndexedInstallRecursor
import Proof.Families.PrefixClosing
import Proof.Families.IndexedPublicIdx

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem

theorem stripPis_split : ∀ (a : Nat) {b : Nat} {e : ConLeche.Expr} {ds : List ConLeche.Expr}
    {body : ConLeche.Expr}, e.stripPis (a+b) = some (ds,body) →
    ∃ r, e.stripPis a = some (ds.take a,r) ∧ r.stripPis b = some (ds.drop a,body)
  | 0, b, e, ds, body, h => ⟨e,rfl,by simpa using h⟩
  | a+1, b, e, ds, body, h => by
    rw [show a+1+b = (a+b)+1 by omega] at h
    cases e <;> try contradiction
    case forallE A B =>
      obtain ⟨⟨ys,z⟩,ht,eq⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      obtain ⟨r,h1,h2⟩ := stripPis_split a ht
      exact ⟨r,by simp [ConLeche.Expr.stripPis,h1],h2⟩

/-- The recursor's binders: the prefix (parameters, motive, minors), the indices and the major. -/
def IndexedFrame.locals {roles ann Γ b m} (o : IndexedFrame roles ann Γ b m) : List Expr :=
  o.prefixVars ++ o.indices ++ [o.major]

/-- The recursor's result in its own binders: the motive at the indices and the major. -/
def IndexedFrame.resultBody {b : Block} (m : Member) : ConLeche.Expr :=
  .app ((ConLeche.Expr.bvar (b.recPrefix + m.numIndices - b.numParams)).mkAppN
    (ConLeche.structPsAt 1 m.numIndices)) (.bvar 0)

theorem IndexedFrame.locals_length {roles ann Γ b m} (o : IndexedFrame roles ann Γ b m)
    (single : b.members = [m]) : o.locals.length = b.recPrefix + m.numIndices + 1 := by
  simp [locals,o.prefixLength single,o.former.indexCount]; omega

theorem IndexedFrame.locals_ordered {roles ann Γ b m} (o : IndexedFrame roles ann Γ b m) :
    OrderedBinders o.locals := orderedOfLocals o.recursor.localOrder

/-- **The stored recursor type, stripped of all its binders**: each domain is its local's
annotation, closed over the earlier locals, and the result is the motive applied to the indices and
the major. -/
theorem IndexedFrame.typeStrip {roles ann Γ b m} (o : IndexedFrame roles ann Γ b m)
    (single : b.members = [m]) (n : Names) :
    (m.recursor.translate n b.recFormals).type.stripPis (b.recPrefix + m.numIndices + 1) =
      some (closeDoms (declarationNames n b.recFormals) o.locals, IndexedFrame.resultBody (b := b) m) := by
  obtain ⟨ds,raw⟩ := o.resultType single n
  have cl := closePiEq (fun _ _ _ _ _ => id) o.recursor.typeShape (declarationNames n b.recFormals) id
    Function.injective_id
  have strip := closePiAt_strip (declarationNames n b.recFormals) o.locals o.locals_ordered.locals
    (term (declarationNames n b.recFormals) id (.app (apps o.motive o.indices) o.major))
  rw [← o.locals_length single] at raw ⊢
  have e : (m.recursor.translate n b.recFormals).type = closePiAt (declarationNames n b.recFormals) id o.locals
      (term (declarationNames n b.recFormals) id (.app (apps o.motive o.indices) o.major)) := cl
  rw [e,strip] at raw ⊢
  have := (Prod.mk.inj (Option.some.inj raw)).2
  rw [this]; rfl

/-- **The recursor's frame exists** (`iotaFrame`): the rule prefix is the first `recPrefix` closed
domains, the index and major domains the rest, and the body is the motive at the indices and the major. -/
theorem IndexedFrame.iotaFrame_eq {roles ann Γ b m} (o : IndexedFrame roles ann Γ b m)
    (single : b.members = [m]) (n : Names) :
    ∃ u, ConLeche.iotaFrame (m.recursor.translate n b.recFormals) (b.recPrefix + m.numIndices) b.recPrefix =
      some ((closeDoms (declarationNames n b.recFormals) o.locals).take b.recPrefix,
        (closeDoms (declarationNames n b.recFormals) o.locals).drop b.recPrefix,
        IndexedFrame.resultBody (b := b) m,u) := by
  have strip := o.typeStrip single n
  rw [show b.recPrefix + m.numIndices + 1 = b.recPrefix + (m.numIndices+1) by omega] at strip
  obtain ⟨r,h1,h2⟩ := stripPis_split _ strip
  obtain ⟨u,hu⟩ := o.motiveLevel_some single n (b.recFormals.map .param) (by simp)
    (by rw [ConLeche.Expr.instantiateLevelParams_self]; exact h1) h2
  refine ⟨u,?_⟩
  simp only [ConLeche.iotaFrame,Nat.add_sub_cancel_left,h1,h2,hu,bind,Option.bind,pure]

theorem getAppFn_term_apps (ns : Names) (f : Expr) (xs : List Expr) :
    (term ns id (apps f xs)).getAppFn = (term ns id f).getAppFn := by
  unfold apps
  rw [RecursorProof.translateApps,ConLeche.Expr.getAppFn_mkAppN]

theorem IndexedFrame.locals_motive {roles ann Γ b m} (o : IndexedFrame roles ann Γ b m) :
    o.locals[b.numParams]? = some o.motive := by
  have pre : b.numParams < o.prefixVars.length := by simp [IndexedFrame.prefixVars,o.former.paramCount]
  rw [IndexedFrame.locals,List.getElem?_append_left (by simp; omega),List.getElem?_append_left pre,
    ← o.former.paramCount]
  simp [IndexedFrame.prefixVars]

theorem IndexedFrame.locals_minor {roles ann Γ b m} (o : IndexedFrame roles ann Γ b m) {j : Nat} {minor : Expr}
    (hit : o.minors[j]? = some minor) : o.locals[b.numParams + 1 + j]? = some minor := by
  have bound := (List.getElem?_eq_some_iff.mp hit).1
  have pre : b.numParams + 1 + j < o.prefixVars.length := by simp [IndexedFrame.prefixVars,o.former.paramCount]; omega
  rw [IndexedFrame.locals,List.getElem?_append_left (by simp; omega),List.getElem?_append_left pre,
    ← o.former.paramCount]
  simp [IndexedFrame.prefixVars,List.getElem?_append_right,Nat.add_assoc]
  rw [show 1 + j = j + 1 by omega]; exact hit

/-- **A minor's closed domain, syntactically**: the domain of the minor `j` among the recursor's
closed domains is its type closed over the fields, then over the earlier prefix; it is a `∀` over
exactly the fields, ending in the motive's bound variable. -/
theorem IndexedFrame.minorDomain {roles ann Γ b m} (o : IndexedFrame roles ann Γ b m) (n : Names)
    {j : Nat} {minor : Expr} (hit : o.minors[j]? = some minor)
    {fields resultIndices : List Expr} {ctorApp : Expr} {depth : Nat} {ty rhs : Expr}
    (mn : IndexedMinor fields o.prefixVars resultIndices o.motive minor ctorApp depth ty rhs)
    (order : LocalsAfter fields (arrayFvb o.prefixVars)) :
    let ns := declarationNames n b.recFormals
    let D := bindLocals ((o.locals.map localDepth).take (b.numParams + 1 + j))
      (closePiAt ns id fields (term ns id (.app (apps o.motive resultIndices) ctorApp)))
    (closeDoms ns o.locals)[b.numParams + 1 + j]? = some D ∧
    D.piTele.1 = fields.length ∧
    D.piTele.2.getAppFn = .bvar (fields.length + (b.numParams + 1 + j) - 1 - b.numParams) := by
  intro ns D
  have ord := o.locals_ordered
  have ordF := orderedOfLocals order
  have hlocal := o.locals_minor hit
  have hty : term ns id ty = closePiAt ns id fields (term ns id (.app (apps o.motive resultIndices) ctorApp)) :=
    closePiEq (fun _ _ _ _ _ => id) mn.typeShape ns id Function.injective_id
  have lt : b.numParams < b.numParams + 1 + j := by omega
  refine ⟨?_,?_⟩
  · unfold closeDoms
    rw [List.getElem?_mapIdx,hlocal]
    simp only [Option.map_some,mn.localExpr,localDomain,hty]
    rfl
  have distinct := ord.increasing.imp (fun lt => Nat.ne_of_lt lt)
  have atM : (o.locals.map localDepth)[b.numParams]? = some o.motiveDepth := by
    simp [List.getElem?_map,o.locals_motive,IndexedFrame.motive,localDepth]
  have motiveFree : o.motiveDepth ∉ fields.map localDepth := by
    intro h
    obtain ⟨x,hx,eq⟩ := List.mem_map.mp h
    have ge := localsAfterDepth order hx
    have mem : o.motive ∈ o.prefixVars := by simp [IndexedFrame.prefixVars]
    have bound := memberFvbBound mem
    simp [IndexedFrame.motive,Expr.fvb] at bound
    omega
  let concl := term ns id (.app (apps o.motive resultIndices) ctorApp)
  have conclTele : concl.piTele = (0,concl) := rfl
  have inner : (closePiAt ns id fields concl).piTele =
      (fields.length, bindLocalsAt 0 (fields.map localDepth) concl) := by
    rw [piTele_closePiAt ns fields ordF.locals,conclTele]
    simp
  have outer : D.piTele = (fields.length, bindLocalsAt fields.length ((o.locals.map localDepth).take (b.numParams + 1 + j))
      (bindLocalsAt 0 (fields.map localDepth) concl)) := by
    change (bindLocals _ _).piTele = _
    rw [← bindLocalsAt_zero,piTele_bindLocalsAt,inner]
    simp
  rw [outer]
  refine ⟨rfl,?_⟩
  dsimp only
  have head : concl.getAppFn = .fvar o.motiveDepth (term ns id o.motiveType) := by
    change (term ns id (apps o.motive resultIndices)).getAppFn = _
    rw [getAppFn_term_apps]
    rfl
  rw [getAppFn_bindLocalsAt,getAppFn_bindLocalsAt,head,
    bindLocalsAt_fvar_free _ _ _ _ motiveFree,
    bindLocalsAt_fvar_at _ (distinct.sublist (List.take_sublist _ _)) (i := b.numParams)]
  · congr 1
    have hq := (List.getElem?_eq_some_iff.mp hlocal).1
    simp only [List.length_take,List.length_map]
    rw [Nat.min_eq_left (Nat.le_of_lt hq)]
  · rw [List.getElem?_take_of_lt lt]; exact atM

theorem IndexedFrame.minorDomain_ctor {roles ann Γ b m} (o : IndexedFrame roles ann Γ b m) (n : Names)
    (j : Fin m.ctors.length) :
    ∃ D, (closeDoms (declarationNames n b.recFormals) o.locals)[b.numParams + 1 + j]? = some D ∧
      D.piTele.1 = m.ctors[j].numFields ∧
      D.piTele.2.getAppFn = .bvar (m.ctors[j].numFields + (b.numParams + 1 + j) - 1 - b.numParams) := by
  obtain ⟨minor,flag,hit,_,cert⟩ := o.constructors j
  obtain ⟨shifted,fields,pds,domains,resolved,depth,ty,sorts,opening,_,mn,_⟩ := cert.shape
  obtain ⟨h1,h2,h3⟩ := o.minorDomain n hit mn opening.fieldOrder
  rw [opening.fieldCount] at h2 h3
  exact ⟨_,h1,h2,h3⟩

/-- **The minors of the recursor's motive, in order**: the prefix binders that conclude with the
motive after all their `∀`s are exactly the ones after the motive, `numParams + 1 + j`. -/
theorem IndexedFrame.minorsOf_eq {roles ann Γ b m} (o : IndexedFrame roles ann Γ b m)
    (single : b.members = [m]) (n : Names) :
    ConLeche.minorsOf ((closeDoms (declarationNames n b.recFormals) o.locals).take b.recPrefix) b.numParams =
      (List.range m.ctors.length).map (fun j => b.numParams + 1 + j) := by
  let ns := declarationNames n b.recFormals
  let pre := (closeDoms ns o.locals).take b.recPrefix
  have sizeL : (closeDoms ns o.locals).length = b.recPrefix + m.numIndices + 1 := by
    simp [closeDoms,o.locals_length single]
  have hP : b.recPrefix = b.numParams + 1 + m.ctors.length := by
    simp [Block.recPrefix,Block.constructors,single,List.zipIdx]
  have hL : pre.length = b.numParams + 1 + m.ctors.length := by
    have : pre.length = b.recPrefix := by simp [pre,sizeL]; omega
    rw [this,hP]
  unfold ConLeche.minorsOf
  rw [hL,List.range_add,List.filter_append]
  conv => rhs; rw [← List.nil_append (List.map _ _)]
  congr 1
  · apply List.filter_eq_nil_iff.mpr
    intro q hq
    have := List.mem_range.mp hq
    split <;> simp
    omega
  · rw [List.filter_map]
    congr 1
    apply List.filter_eq_self.mpr
    intro j hj
    have hj := List.mem_range.mp hj
    obtain ⟨D,hD,h1,h2⟩ := o.minorDomain_ctor n ⟨j,hj⟩
    have hpre : (List.take b.recPrefix (closeDoms (declarationNames n b.recFormals) o.locals)).getD (b.numParams + 1 + j) default = D := by
      have : (List.take b.recPrefix (closeDoms (declarationNames n b.recFormals) o.locals))[b.numParams + 1 + j]? = some D := by
        rw [List.getElem?_take_of_lt (by omega)]; exact hD
      rw [List.getD_eq_getElem?_getD,this]; rfl
    simp only [Function.comp]
    rw [hpre,h2]
    simp [h1]
    omega

/-- The recursor's major binder's domain: the former at the parameters and the index variables. -/
def IndexedFrame.majorDom (b : Block) (m : Member) (n : Names) : ConLeche.Expr :=
  ConLeche.Expr.mkAppN (.const (n.constant m.former.index) ((familyFormals b.numUniverses).map .param))
    (((List.range b.numParams).map (fun j => .bvar (b.recPrefix + m.numIndices - 1 - j))) ++
      ConLeche.structPsAt 0 m.numIndices)

theorem IndexedFrame.majorAt {roles ann Γ b m} (o : IndexedFrame roles ann Γ b m)
    (single : b.members = [m]) (n : Names) :
    (closeDoms (declarationNames n b.recFormals) o.locals)[b.recPrefix + m.numIndices]? =
      some (IndexedFrame.majorDom b m n) := by
  obtain ⟨ds,tail,h⟩ := o.majorDomain single n
  have step : (ConLeche.Expr.forallE (IndexedFrame.majorDom b m n) tail).stripPis 1 =
      some ([IndexedFrame.majorDom b m n],tail) := rfl
  have both := ConLeche.stripPis_append _ h step
  have full := o.typeStrip single n
  rw [both] at full
  have eq := (Prod.mk.inj (Option.some.inj full)).1
  have len := ConLeche.Expr.stripPis_length _ h
  rw [← eq,List.getElem?_append_right (by omega),len]
  simp

/-- The parts of a rule that the recursor's type determines, read as syntax: the fields' closed
annotations (closed over the earlier fields, then over the prefix `Q` up to the minor, then lifted
past the later prefix binders), the result indices likewise, the family's levels and the prefix's
parameter variables. -/
def explicitParts (ns : Names) (b : Block) (Q : List Nat) (q : Nat)
    (fields resultIndices : List Expr) : ConLeche.IotaParts :=
  ⟨(closeDoms ns fields).mapIdx (fun k a => (bindLocalsAt k Q a).liftLooseBVars (b.recPrefix - q) k),
    resultIndices.map (fun a => (bindLocalsAt fields.length Q
      (bindLocals (fields.map localDepth) (term ns id a))).liftLooseBVars (b.recPrefix - q) fields.length),
    (familyFormals b.numUniverses).map .param,
    (List.range b.numParams).map (fun i => .bvar (b.recPrefix - 1 - i))⟩

theorem getAppArgs_term_apps (ns : Names) (f : Expr) (xs : List Expr) (a : Expr)
    (h : (term ns id f).getAppArgs = []) :
    (term ns id (.app (apps f xs) a)).getAppArgs = xs.map (term ns id) ++ [term ns id a] := by
  change (ConLeche.Expr.app (term ns id (apps f xs)) (term ns id a)).getAppArgs = _
  unfold apps
  rw [RecursorProof.translateApps]
  simp [ConLeche.Expr.getAppArgs,ConLeche.Expr.getAppArgs_mkAppN,h]

/-- **The statement's reading of rule `j` exists and is explicit** (`iotaPartsOf`): given the data
of the `j`-th minor — its field locals, its type `ty` closed over them from the motive applied to
the result indices and the constructor application — the parts are `explicitParts`. -/
theorem IndexedFrame.iotaPartsOf_eq {roles ann Γ b m} (o : IndexedFrame roles ann Γ b m)
    (single : b.members = [m]) (n : Names) {j : Nat} {c : Constructor} (hc : m.ctors[j]? = some c)
    {minor : Expr} (hit : o.minors[j]? = some minor)
    {fields resultIndices : List Expr} {ctorApp : Expr} {depth : Nat} {ty rhs : Expr}
    (mn : IndexedMinor fields o.prefixVars resultIndices o.motive minor ctorApp depth ty rhs)
    (order : LocalsAfter fields (arrayFvb o.prefixVars))
    (fieldCount : fields.length = c.numFields) (indexCount : resultIndices.length = m.numIndices) :
    ConLeche.iotaPartsOf (m.recursor.translate n b.recFormals) (b.recPrefix + m.numIndices) b.recPrefix j
        (blockRule b n c) =
      some (explicitParts (declarationNames n b.recFormals) b
        ((o.locals.map localDepth).take (b.numParams + 1 + j)) (b.numParams + 1 + j) fields resultIndices) := by
  have jlt : j < m.ctors.length := (List.getElem?_eq_some_iff.mp hc).1
  obtain ⟨u,hfr⟩ := o.iotaFrame_eq single n
  obtain ⟨hD,h2,h3⟩ := o.minorDomain n hit mn order
  have sizeL : (closeDoms (declarationNames n b.recFormals) o.locals).length = b.recPrefix + m.numIndices + 1 := by
    simp [closeDoms,o.locals_length single]
  have hP : b.recPrefix = b.numParams + 1 + m.ctors.length := by
    simp [Block.recPrefix,Block.constructors,single,List.zipIdx]
  have hhead : (IndexedFrame.resultBody (b := b) m).getAppFn = .bvar (b.recPrefix + m.numIndices - b.numParams) := by
    simp [IndexedFrame.resultBody,ConLeche.Expr.getAppFn,ConLeche.Expr.getAppFn_mkAppN]
  have hminor : (ConLeche.minorsOf ((closeDoms (declarationNames n b.recFormals) o.locals).take b.recPrefix) b.numParams)[j]? =
      some (b.numParams + 1 + j) := by
    rw [o.minorsOf_eq single n]; simp [jlt]
  have hmot : b.recPrefix + m.numIndices - (b.recPrefix + m.numIndices - b.numParams) = b.numParams := by omega
  have preD : ((closeDoms (declarationNames n b.recFormals) o.locals).take b.recPrefix).getD (b.numParams + 1 + j) default =
      bindLocals ((o.locals.map localDepth).take (b.numParams + 1 + j))
        (closePiAt (declarationNames n b.recFormals) id fields (term (declarationNames n b.recFormals) id (.app (apps o.motive resultIndices) ctorApp))) := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_take_of_lt (by omega),hD]; rfl
  unfold ConLeche.iotaPartsOf
  simp only [hfr,hhead,hmot,hminor,preD,Nat.add_sub_cancel_left,bind,Option.bind,pure]
  have ordF := orderedOfLocals order
  have stripE := closePiAt_strip (declarationNames n b.recFormals) fields ordF.locals
    (term (declarationNames n b.recFormals) id (.app (apps o.motive resultIndices) ctorApp))
  have hstrip := stripPis_bindLocalsAt stripE 0 ((o.locals.map localDepth).take (b.numParams + 1 + j))
  rw [bindLocalsAt_zero] at hstrip
  have hnf : (blockRule b n c).nfields = fields.length := fieldCount.symm
  have hdom : ((closeDoms (declarationNames n b.recFormals) o.locals).drop b.recPrefix).getD m.numIndices default =
      IndexedFrame.majorDom b m n := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_drop,o.majorAt single n]; rfl
  rw [hnf,hstrip,hdom]
  have hfn : (IndexedFrame.majorDom b m n).getAppFn =
      .const (n.constant m.former.index) ((familyFormals b.numUniverses).map .param) := by
    simp [IndexedFrame.majorDom,ConLeche.Expr.getAppFn_mkAppN,ConLeche.Expr.getAppFn]
  have hargs : (IndexedFrame.majorDom b m n).getAppArgs =
      ((List.range b.numParams).map (fun j => .bvar (b.recPrefix + m.numIndices - 1 - j))) ++
        ConLeche.structPsAt 0 m.numIndices := by
    simp [IndexedFrame.majorDom,ConLeche.Expr.getAppArgs_mkAppN,ConLeche.Expr.getAppArgs]
  simp only [hfn,hargs]
  let Q := (o.locals.map localDepth).take (b.numParams + 1 + j)
  let fk := fields.map localDepth
  let concl : ConLeche.Expr := term (declarationNames n b.recFormals) id ((apps o.motive resultIndices).app ctorApp)
  have hconcl : concl = .app (term (declarationNames n b.recFormals) id (apps o.motive resultIndices))
      (term (declarationNames n b.recFormals) id ctorApp) := rfl
  have hX : bindLocalsAt (0 + fields.length) Q (bindLocals fk concl) =
      .app (bindLocalsAt (0 + fields.length) Q (bindLocals fk
        (term (declarationNames n b.recFormals) id (apps o.motive resultIndices))))
        (bindLocalsAt (0 + fields.length) Q (bindLocals fk (term (declarationNames n b.recFormals) id ctorApp))) := by
    rw [hconcl]
    simp only [← bindLocalsAt_zero,bindLocalsAt_app]
  have hpi : (bindLocalsAt (0 + fields.length) Q (bindLocals fk concl)).piTele =
      (0,bindLocalsAt (0 + fields.length) Q (bindLocals fk concl)) := by
    rw [hX]; rfl
  have hxargs : (bindLocalsAt (0 + fields.length) Q (bindLocals fk concl)).getAppArgs =
      (resultIndices.map (fun a => bindLocalsAt (0 + fields.length) Q (bindLocals fk
        (term (declarationNames n b.recFormals) id a)))) ++
      [bindLocalsAt (0 + fields.length) Q (bindLocals fk (term (declarationNames n b.recFormals) id ctorApp))] := by
    rw [← bindLocalsAt_zero,getAppArgs_bindLocalsAt,getAppArgs_bindLocalsAt,
      show concl = term (declarationNames n b.recFormals) id ((apps o.motive resultIndices).app ctorApp) from rfl,
      getAppArgs_term_apps _ _ _ _ rfl]
    simp [bindLocalsAt_zero]
  rw [hpi,hxargs]
  simp only [explicitParts,ConLeche.Expr.dropVars,Nat.zero_add]
  congr 1
  rw [ConLeche.IotaParts.mk.injEq]
  refine ⟨?_,?_,rfl,?_⟩
  · rw [List.mapIdx_mapIdx]; rfl
  · rw [List.take_left' (by simp [indexCount]),List.map_map]; rfl
  · have hlen : (List.map (fun j => ConLeche.Expr.bvar (b.recPrefix + m.numIndices - 1 - j))
        (List.range b.numParams) ++ ConLeche.structPsAt 0 m.numIndices).length - m.numIndices =
        (List.map (fun j => ConLeche.Expr.bvar (b.recPrefix + m.numIndices - 1 - j)) (List.range b.numParams)).length := by
      simp [ConLeche.structPsAt]
    rw [hlen,List.take_left' rfl,List.map_map]
    apply List.map_congr_left
    intro i hi
    have := List.mem_range.mp hi
    simp only [Function.comp]
    rw [dropVars_bvar _ _ (by omega)]
    congr 1; omega

/-- The parameter variables of the rule prefix: the first `numParams` binders of the recursor. -/
def explicitParams (b : Block) : List ConLeche.Expr :=
  (List.range b.numParams).map (fun i => .bvar (b.recPrefix - 1 - i))

/-- **The proofs' reading of a rule exists and is explicit** (`iotaPartsAt`, through the stored
constructor): from the constructor's stored type peeled past the parameters and the fields, the
fields' domains are the constructor's own, instantiated at the prefix's parameter variables, and the
indices are its result arguments, instantiated likewise. -/
theorem iotaPartsAt_eq {b : Block} {m : Member} (n : Names) (c : Constructor)
    (hp : b.numParams ≤ b.recPrefix) {bs raw : List ConLeche.Expr}
    (stored : (c.toConstant.translate n (familyFormals b.numUniverses)).type.stripPis (b.numParams + c.numFields) =
      some (bs,ConLeche.Expr.mkAppN (.const (n.constant m.former.index) ((familyFormals b.numUniverses).map .param))
        (ConLeche.structPsAt c.numFields b.numParams ++ raw)))
    (rawCount : raw.length = m.numIndices) :
    ConLeche.iotaPartsAt (c.toConstant.translate n (familyFormals b.numUniverses)) b.numParams
        (b.recPrefix + m.numIndices) b.recPrefix (blockRule b n c) =
      some ⟨(bs.drop b.numParams).mapIdx (fun i a => a.instantiateLift (explicitParams b).reverse i),
        raw.map (fun a => a.instantiateLift (explicitParams b).reverse c.numFields),
        (familyFormals b.numUniverses).map .param,explicitParams b⟩ := by
  obtain ⟨r,h1,h2⟩ := stripPis_split _ stored
  obtain ⟨hfold,hflen⟩ := ConLeche.Model.stripPis_eq_foldr _ h2
  obtain ⟨ds',hl,he,hi⟩ := ConLeche.Model.instantiateLift_foldr (explicitParams b).reverse (bs.drop b.numParams)
    (ConLeche.Expr.mkAppN (.const (n.constant m.former.index) ((familyFormals b.numUniverses).map .param))
      (ConLeche.structPsAt c.numFields b.numParams ++ raw)) 0
  have hnf : (blockRule b n c).nfields = c.numFields := rfl
  have hps : (blockRule b n c).iotaParams b.recPrefix b.numParams = explicitParams b := by
    simp [ConLeche.RecRule.iotaParams,blockRule,explicitParams,Nat.min_eq_left hp]
  have hlv : (blockRule b n c).ctorLevels (familyFormals b.numUniverses) =
      (familyFormals b.numUniverses).map .param := rfl
  unfold ConLeche.iotaPartsAt
  have h1' : (term (declarationNames n (familyFormals b.numUniverses)) id c.type).stripPis b.numParams =
      some (bs.take b.numParams,r) := h1
  simp only [Constant.translate,hps,hlv,ConLeche.Expr.instantiateLevelParams_self,h1',hnf,bind,Option.bind,pure]
  rw [hfold,he]
  have hlenF : ds'.length = c.numFields := hl.trans (by simpa using hflen)
  have hs := ConLeche.Model.stripPis_foldr ds' ((ConLeche.Expr.mkAppN
    (.const (n.constant m.former.index) ((familyFormals b.numUniverses).map .param))
      (ConLeche.structPsAt c.numFields b.numParams ++ raw)).instantiateLift (explicitParams b).reverse
        (0 + (bs.drop b.numParams).length))
  rw [hlenF] at hs
  simp only [hs]
  have hargs := ConLeche.Model.getAppArgs_instantiateLift (explicitParams b).reverse (0 + (bs.drop b.numParams).length)
    (ConLeche.Expr.mkAppN (.const (n.constant m.former.index) ((familyFormals b.numUniverses).map .param))
      (ConLeche.structPsAt c.numFields b.numParams ++ raw))
    ⟨n.constant m.former.index,(familyFormals b.numUniverses).map .param,by
      simp [ConLeche.Expr.getAppFn_mkAppN,ConLeche.Expr.getAppFn]⟩
  have hdrop : (List.drop b.numParams (ConLeche.Expr.mkAppN
      (.const (n.constant m.former.index) ((familyFormals b.numUniverses).map .param))
        (ConLeche.structPsAt c.numFields b.numParams ++ raw)).getAppArgs) = raw := by
    simp [ConLeche.Expr.getAppArgs_mkAppN,ConLeche.Expr.getAppArgs,ConLeche.structPsAt]
  rw [Nat.zero_add,hflen] at hargs ⊢
  have hga : (ConLeche.Expr.mkAppN (.const (n.constant m.former.index) ((familyFormals b.numUniverses).map .param))
      (ConLeche.structPsAt c.numFields b.numParams ++ raw)).getAppArgs =
      ConLeche.structPsAt c.numFields b.numParams ++ raw := by
    simp [ConLeche.Expr.getAppArgs_mkAppN,ConLeche.Expr.getAppArgs]
  have hidx : List.drop b.numParams (((ConLeche.Expr.mkAppN
      (.const (n.constant m.former.index) ((familyFormals b.numUniverses).map .param))
        (ConLeche.structPsAt c.numFields b.numParams ++ raw)).instantiateLift (explicitParams b).reverse
          c.numFields).getAppArgs) = raw.map (fun a => a.instantiateLift (explicitParams b).reverse c.numFields) := by
    rw [hargs,hga,List.map_append,List.drop_left' (by simp [ConLeche.structPsAt])]
  rw [hidx]
  have hg : ((explicitParams b).length = b.numParams ∧ b.recPrefix ≤ b.recPrefix + m.numIndices ∧
      (raw.map (fun a => a.instantiateLift (explicitParams b).reverse c.numFields)).length =
        b.recPrefix + m.numIndices - b.recPrefix) := by
    refine ⟨by simp [explicitParams],by omega,by simp [rawCount]⟩
  have hmap : ds' = (List.drop b.numParams bs).mapIdx
      (fun i a => a.instantiateLift (explicitParams b).reverse i) := by
    apply List.ext_getElem (by simp [hl])
    intro i h1 h2
    rw [hi i (by simpa using h2) h1]
    simp
  rw [hmap]
  simp [guard,hg]

theorem IndexedFrame.numParams_le {roles ann Γ b m} (o : IndexedFrame roles ann Γ b m)
    (single : b.members = [m]) : b.numParams < b.recPrefix := by
  have := o.prefixLength single
  simp [IndexedFrame.prefixVars,o.former.paramCount] at this
  omega

/-- The record the install stores: its rule `i` is the explicit rule of the `i`-th constructor. -/
theorem indexedRecursorInfo_rule (b : Block) (m : Member) (n : Names) {i : Nat} {c : Constructor}
    (hc : m.ctors[i]? = some c) :
    ∃ (isK : Bool) (rules : List ConLeche.RecRule),
      indexedRecursorInfo b m n = .recInfo (m.recursor.translate n b.recFormals)
        (b.recPrefix + m.numIndices) b.recPrefix isK rules ∧ rules[i]? = some (blockRule b n c) :=
  ⟨m.isK,m.ctors.map (blockRule b n),rfl,by simp [List.getElem?_map,hc]⟩

/-- **The indices agree** (`publicRead`'s former open obligation): the constructor's stored result
arguments `raw`, instantiated at the prefix's parameter variables, are the minor's result indices
closed over the constructor's fields and the prefix.  The opened constructor's telescope instantiates
the stored type at the parameter and field variables (`Opens.rawInstPis`); reading its result
arguments off the stored body (`instPisWith_eq_instantiateLift`) gives `resultIndices = raw` at those
variables, and the leaf identity (`closeSubst_eq`) turns closing them into substituting the
parameter variables. -/
theorem IndexedFrame.idx_eq {roles ann Γ b m} (o : IndexedFrame roles ann Γ b m)
    (single : b.members = [m]) (n : Names) {j : Nat} {c : Constructor} (hc : m.ctors[j]? = some c)
    {fields pds domains resultIndices : List Expr} {shifted : Expr}
    (opening : IndexedConstructorOpening ann (withTypes Γ b roles b.formers) b m c o.params fields
      o.prefixVars pds domains resultIndices shifted)
    (closed : Closed b.numUniverses c.type)
    {bs raw : List ConLeche.Expr}
    (stored : (c.toConstant.translate n (familyFormals b.numUniverses)).type.stripPis (b.numParams + c.numFields) =
      some (bs,ConLeche.Expr.mkAppN (.const (n.constant m.former.index) ((familyFormals b.numUniverses).map .param))
        (ConLeche.structPsAt c.numFields b.numParams ++ raw))) :
    resultIndices.map (fun a => (bindLocalsAt fields.length ((o.locals.map localDepth).take (b.numParams + 1 + j))
        (bindLocals (fields.map localDepth) (term (declarationNames n b.recFormals) id a))).liftLooseBVars
          (b.recPrefix - (b.numParams + 1 + j)) fields.length) =
      raw.map (fun a => a.instantiateLift (explicitParams b).reverse c.numFields) := by
  let ns := declarationNames n b.recFormals
  let T := (c.toConstant.translate n (familyFormals b.numUniverses)).type
  let xs := (o.params ++ fields).map (term ns id)
  have jlt : j < m.ctors.length := (List.getElem?_eq_some_iff.mp hc).1
  have np : o.params.length = b.numParams := o.former.paramCount
  have nf : fields.length = c.numFields := opening.fieldCount
  have hlen : xs.length = b.numParams + c.numFields := by simp [xs,np,nf]
  -- the ordering of the opened variables
  have ordF := orderedOfLocals opening.fieldOrder
  have ordP : OrderedBinders o.prefixVars := o.locals_ordered.left.left
  have ord : OrderedBinders (o.prefixVars ++ fields) := ordP.join opening.fieldOrder
  have inc := List.pairwise_append.mp (List.map_append ▸ ord.increasing)
  -- the translated type is closed
  have fv : T.hasFvar = false := by
    have noVar (e : Expr) (h : e.fvb = 0) :
        (term (declarationNames n (familyFormals b.numUniverses)) id e).hasFvar = false := by
      induction e <;> simp_all [Expr.fvb,term,ConLeche.Expr.hasFvar]
    exact noVar _ closed.1
  have bv : T.looseBVarsBounded 0 = true := by
    apply ConLeche.Expr.looseBVarsBounded_iff.mpr
    change (term _ _ _).bvarBound ≤ 0
    rw [boundedTerm,closed.2.1]
    exact Nat.le_refl _
  obtain ⟨scope,fvfree⟩ := stripPis_body_scope _ stored 0 bv
  have rawScope := (looseBVarsBounded_mkAppN_args scope).2
  have rawFree := (hasFvar_mkAppN_args (fvfree fv)).2
  -- the opened constructor type
  have normalized : term ns id shifted = T := translatedShift b n id opening.shift
  have inst : ConLeche.instPisWith xs T = some (term ns id
      (apps (.const m.former.index (universes b.numUniverses b.large.toNat)) (o.params ++ resultIndices))) := by
    have h := opening.telescope.rawInstPis ns
    rwa [normalized] at h
  have xsClosed : ∀ a ∈ xs, a.looseBVarsBounded 0 = true := by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    have : x ∈ o.prefixVars ++ fields := by
      rcases List.mem_append.mp hx with h | h
      · exact List.mem_append_left _ (List.mem_append_left _ h)
      · exact List.mem_append_right _ h
    rw [ord.locals x this]; rfl
  have read := instPisWith_eq_instantiateLift xs xsClosed (hlen ▸ stored) inst
  have headB : ∃ nm us, (ConLeche.Expr.mkAppN (.const (n.constant m.former.index)
      ((familyFormals b.numUniverses).map .param))
      (ConLeche.structPsAt c.numFields b.numParams ++ raw)).getAppFn = .const nm us :=
    ⟨n.constant m.former.index,(familyFormals b.numUniverses).map .param,
      by simp [ConLeche.Expr.getAppFn_mkAppN,ConLeche.Expr.getAppFn]⟩
  have args := congrArg ConLeche.Expr.getAppArgs read
  rw [ConLeche.Model.getAppArgs_instantiateLift _ _ _ headB] at args
  have lhsArgs : (term ns id (apps (.const m.former.index (universes b.numUniverses b.large.toNat))
      (o.params ++ resultIndices))).getAppArgs = (o.params ++ resultIndices).map (term ns id) := by
    unfold apps
    rw [RecursorProof.translateApps,ConLeche.Expr.getAppArgs_mkAppN]
    rfl
  rw [lhsArgs] at args
  simp only [ConLeche.Expr.getAppArgs_mkAppN,ConLeche.Expr.getAppArgs,List.nil_append,
    List.map_append] at args
  have E1 : resultIndices.map (term ns id) = raw.map (fun a => a.instantiateLift xs.reverse 0) := by
    have := congrArg (List.drop o.params.length) args
    rw [List.drop_left' (by simp),List.drop_left' (by simp [ConLeche.structPsAt,np])] at this
    exact this
  have hP : b.recPrefix = b.numParams + 1 + m.ctors.length := by
    simp [Block.recPrefix,Block.constructors,single,List.zipIdx]
  have hQlen : ((o.locals.map localDepth).take (b.numParams + 1 + j)).length = b.numParams + 1 + j := by
    simp [o.locals_length single]; omega
  have hfk : (fields.map localDepth).Nodup := inc.2.1.imp (fun h => Nat.ne_of_lt h)
  have hQ : ((o.locals.map localDepth).take (b.numParams + 1 + j)).Nodup :=
    (o.locals_ordered.increasing.imp (fun h => Nat.ne_of_lt h)).sublist (List.take_sublist _ _)
  have termFvar : ∀ x ∈ o.prefixVars ++ fields,
      term ns id x = .fvar (localDepth x) (term ns id (localDomain x)) := fun x hx =>
    (congrArg (term ns id) (ord.locals x hx)).trans rfl
  have hVf : ∀ k, k < c.numFields → ∃ dd a, (fields.map localDepth)[c.numFields-1-k]? = some dd ∧
      xs.reverse[k]? = some (.fvar dd a) := by
    intro k hk
    have hi : c.numFields - 1 - k < fields.length := by omega
    obtain ⟨x,hx⟩ : ∃ x, fields[c.numFields-1-k]? = some x := ⟨_,List.getElem?_eq_getElem hi⟩
    have hmem : x ∈ o.prefixVars ++ fields := List.mem_append_right _ (List.mem_of_getElem? hx)
    refine ⟨localDepth x,term ns id (localDomain x),by simp [List.getElem?_map,hx],?_⟩
    rw [List.getElem?_reverse (by omega),hlen,List.getElem?_map,
      List.getElem?_append_right (by omega),show b.numParams + c.numFields - 1 - k - o.params.length =
        c.numFields - 1 - k by omega,hx]
    simp [termFvar x hmem]
  have hVp : ∀ k, k < b.numParams → ∃ dd a,
      ((o.locals.map localDepth).take (b.numParams + 1 + j))[b.numParams-1-k]? = some dd ∧
      xs.reverse[c.numFields+k]? = some (.fvar dd a) ∧ dd ∉ fields.map localDepth := by
    intro k hk
    have hi : b.numParams - 1 - k < o.params.length := by omega
    obtain ⟨x,hx⟩ : ∃ x, o.params[b.numParams-1-k]? = some x := ⟨_,List.getElem?_eq_getElem hi⟩
    have hxP : x ∈ o.prefixVars := List.mem_append_left _ (List.mem_of_getElem? hx)
    have hmem : x ∈ o.prefixVars ++ fields := List.mem_append_left _ hxP
    refine ⟨localDepth x,term ns id (localDomain x),?_,?_,?_⟩
    · rw [List.getElem?_take_of_lt (by omega),List.getElem?_map,IndexedFrame.locals,
        List.getElem?_append_left (by simp [IndexedFrame.prefixVars]; omega)]
      rw [List.getElem?_append_left (by simp [IndexedFrame.prefixVars]; omega)]
      simp only [IndexedFrame.prefixVars]
      rw [List.getElem?_append_left hi,hx]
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
      (((o.locals.map localDepth).take (b.numParams + 1 + j)).length +
        (b.recPrefix - (b.numParams + 1 + j)) - 1 - (b.numParams - 1 - k))) := by
    intro k hk
    rw [List.getElem?_reverse (by simp [explicitParams]; omega)]
    simp only [explicitParams,List.length_map,List.length_range,List.getElem?_map,
      List.getElem?_range (show b.numParams - 1 - k < b.numParams by omega),hQlen]
    simp only [Option.map_some]
    congr 2
    omega
  have key := closeSubst_eq c.numFields b.numParams (b.recPrefix - (b.numParams + 1 + j))
    (fields.map localDepth) ((o.locals.map localDepth).take (b.numParams + 1 + j)) xs.reverse
    (explicitParams b).reverse hfk (by simp [nf]) hQ hVf hVp (by simp [hlen]) hEv
  rw [nf]
  have h := congrArg (List.map (fun x => (bindLocalsAt c.numFields
    ((o.locals.map localDepth).take (b.numParams + 1 + j)) (bindLocals (fields.map localDepth) x)).liftLooseBVars
      (b.recPrefix - (b.numParams + 1 + j)) c.numFields)) E1
  rw [List.map_map,List.map_map] at h
  refine h.trans (List.map_congr_left fun r hr => ?_)
  have hb : r.looseBVarsBounded (b.numParams + c.numFields + 0) = true := by
    simpa using (looseBVarsBounded_mkAppN_args scope).2 r (List.mem_append_right _ hr)
  have hf : r.hasFvar = false := (hasFvar_mkAppN_args (fvfree fv)).2 r (List.mem_append_right _ hr)
  have := key r 0 hb hf
  simpa [bindLocalsAt_zero] using this

/-- **The two readings of a rule, from the syntax** (frame, minors and parts): the statement's
reading `iotaPartsOf` of the recursor's type and the proofs' reading `iotaPartsAt` through the stored
constructor both exist and agree on levels, parameters and indices; the fields' domains are the two
explicit families below (they may differ semantically: the statement's are the minor's annotations,
the proofs' are the constructor's, with annotations only convertible). -/
theorem IndexedFrame.publicRead {roles ann Γ b m} (o : IndexedFrame roles ann Γ b m)
    (single : b.members = [m]) (n : Names) {j : Nat} {c : Constructor} (hc : m.ctors[j]? = some c)
    {minor : Expr} (hit : o.minors[j]? = some minor)
    {fields pds domains resultIndices : List Expr} {shifted ctorApp : Expr} {depth : Nat} {ty rhs : Expr}
    (opening : IndexedConstructorOpening ann (withTypes Γ b roles b.formers) b m c o.params fields
      o.prefixVars pds domains resultIndices shifted)
    (mn : IndexedMinor fields o.prefixVars resultIndices o.motive minor ctorApp depth ty rhs)
    (closed : Closed b.numUniverses c.type)
    {bs raw : List ConLeche.Expr}
    (stored : (c.toConstant.translate n (familyFormals b.numUniverses)).type.stripPis (b.numParams + c.numFields) =
      some (bs,ConLeche.Expr.mkAppN (.const (n.constant m.former.index) ((familyFormals b.numUniverses).map .param))
        (ConLeche.structPsAt c.numFields b.numParams ++ raw)))
    (rawCount : raw.length = m.numIndices) :
    ∃ p' p : ConLeche.IotaParts,
      ConLeche.iotaPartsOf (m.recursor.translate n b.recFormals) (b.recPrefix + m.numIndices) b.recPrefix j
          (blockRule b n c) = some p' ∧
      ConLeche.iotaPartsAt (c.toConstant.translate n (familyFormals b.numUniverses)) b.numParams
          (b.recPrefix + m.numIndices) b.recPrefix (blockRule b n c) = some p ∧
      p'.idx = p.idx ∧ p'.us = p.us ∧ p'.params = p.params ∧
      p'.fieldDoms = (closeDoms (declarationNames n b.recFormals) fields).mapIdx (fun k a =>
        (bindLocalsAt k ((o.locals.map localDepth).take (b.numParams + 1 + j)) a).liftLooseBVars
          (b.recPrefix - (b.numParams + 1 + j)) k) ∧
      p.fieldDoms = (bs.drop b.numParams).mapIdx (fun i a => a.instantiateLift (explicitParams b).reverse i) := by
  have e1 := o.iotaPartsOf_eq single n hc hit mn opening.fieldOrder opening.fieldCount opening.indexCount
  have e2 := iotaPartsAt_eq (m := m) n c (Nat.le_of_lt (o.numParams_le single)) stored rawCount
  exact ⟨_,_,e1,e2,o.idx_eq single n hc opening closed stored,rfl,rfl,rfl,rfl⟩

/-- **Existence of both readings for every rule, with equal levels and parameters**, from the
admission certificate alone (no index claim). -/
theorem IndexedFrame.publicRead_exists {roles ann Γ b m} (o : IndexedFrame roles ann Γ b m)
    (single : b.members = [m]) (n : Names) (inj : Function.Injective n.constant)
    (closed : ∀ c ∈ m.ctors, Closed b.numUniverses c.type) (j : Fin m.ctors.length) :
    ∃ p' p : ConLeche.IotaParts,
      ConLeche.iotaPartsOf (m.recursor.translate n b.recFormals) (b.recPrefix + m.numIndices) b.recPrefix j
          (blockRule b n m.ctors[j]) = some p' ∧
      ConLeche.iotaPartsAt (m.ctors[j].toConstant.translate n (familyFormals b.numUniverses)) b.numParams
          (b.recPrefix + m.numIndices) b.recPrefix (blockRule b n m.ctors[j]) = some p ∧
      p'.us = p.us ∧ p'.params = p.params := by
  obtain ⟨minor,flag,hit,_,cert⟩ := o.constructors j
  obtain ⟨io⟩ : Nonempty (IndexedOpening b m m.ctors[j] _ o.params _ n) :=
    cert.opening o.locals_ordered.left.left n inj (closed _ (List.getElem_mem j.isLt))
  obtain ⟨shifted,fields,pds,domains,resolved,depth,ty,sorts,opening,_,mn,_⟩ := cert.shape
  have e1 := o.iotaPartsOf_eq single n (List.getElem?_eq_getElem j.isLt) hit mn opening.fieldOrder
    opening.fieldCount opening.indexCount
  have stored := io.stored
  rw [o.former.paramCount] at stored
  have e2 := iotaPartsAt_eq (m := m) n m.ctors[j] (Nat.le_of_lt (o.numParams_le single)) stored
    (by rw [io.storedIndexCount])
  exact ⟨_,_,e1,e2,rfl,rfl⟩

end VLean.Core.Families
