import Proof.Families.SharedPublicRecursorFrame
import Proof.Families.SharedPublicMinors
import Proof.Families.DropInductionHypotheses
import Proof.Families.IndexedPublicReads

/-
The statement's reading `iotaPartsOf` of a rule, for a recursor that shares its prefix, as syntax.

`IndexedFrame.iotaPartsOf_eq` reads the minor of a nonrecursive family, a `∀` over its fields.  Here
the minor is the recursive one: a `∀` over its fields and then its induction hypotheses, read at the
exact prefix slot `q` the statement's `minorsOf` returns, for the motive at slot `p` of any
`SharedRecursorFrame` (indexed, recursive or mutual).

* `sharedParts`: the explicit parts.  The fields' domains are the first `fields.length` closed
  domains of the minor, closed over the earlier fields and the prefix and lifted past the later
  prefix binders; the indices are the result indices closed over the fields and the prefix, lifted
  likewise; the levels and parameters are the family's.
* `SharedRecursorFrame.iotaPartsOf_eq`: `iotaPartsOf` is `some sharedParts`, given the minor's closed
  domain at slot `q` (as `RecursiveMinor.closedDomain` produces it) and, for the result indices, that
  they are scoped by no loose bound variable and mention no induction hypothesis (the facts
  `dropHypotheses` needs, which the caller discharges).
* `SharedRecursorFrame.iotaPartsOf_recursiveMinor`: the same for a `RecursiveMinor` at slot `q`
  (its `closedDomain` supplies the closed domain), for a recursive family or any prefix-sharing one.
* `MutualFamily.iotaPartsOf_eq`: constructor `j` of mutual member `i`, at the slot `minorsOf_eq`
  returns.
* `strip_split_closePiAt`, `closePiAt_append`, `piTele_stripped_minor`: the syntax bookkeeping
  (stripping the fields off a closing over fields and hypotheses, the telescope that remains).
-/

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem

/-! ### The explicit parts -/

/-- The parts of a rule that the recursor's type determines, read as syntax, for a prefix of `rP`
binders and the minor at slot `q` whose preceding locals have depths `Q`. -/
def sharedParts (ns : Names) (b : Block) (rP q : Nat) (Q : List Nat)
    (fields resultIndices : List Expr) : ConLeche.IotaParts :=
  ⟨(closeDoms ns fields).mapIdx (fun k a => (bindLocalsAt k Q a).liftLooseBVars (rP - q) k),
    resultIndices.map (fun a => (bindLocalsAt fields.length Q
      (bindLocals (fields.map localDepth) (term ns id a))).liftLooseBVars (rP - q) fields.length),
    (familyFormals b.numUniverses).map .param,
    (List.range b.numParams).map (fun i => .bvar (rP - 1 - i))⟩

theorem explicitParts_eq_sharedParts (ns : Names) (b : Block) (Q : List Nat) (q : Nat)
    (fields resultIndices : List Expr) :
    explicitParts ns b Q q fields resultIndices = sharedParts ns b b.recPrefix q Q fields resultIndices := rfl

/-! ### Syntax bookkeeping -/

theorem closePiAt_append (ns : Names) (xs ys : List Expr) (body : ConLeche.Expr) :
    closePiAt ns id (xs ++ ys) body = closePiAt ns id xs (closePiAt ns id ys body) := by
  unfold closePiAt
  rw [List.foldr_append]

/-- Stripping the fields off a closing over the fields and then the hypotheses, behind the prefix
`Q`: the first domains are the fields' closed domains, and what remains is the closing over the
hypotheses, bound behind the fields and the prefix. -/
theorem strip_split_closePiAt (ns : Names) {fields hyps : List Expr}
    (ordF : OrderedBinders fields) (Q : List Nat) (concl : ConLeche.Expr) :
    (bindLocals Q (closePiAt ns id (fields ++ hyps) concl)).stripPis fields.length =
      some ((closeDoms ns fields).mapIdx (fun i a => bindLocalsAt i Q a),
        bindLocalsAt fields.length Q (bindLocals (fields.map localDepth) (closePiAt ns id hyps concl))) := by
  rw [closePiAt_append, ← bindLocalsAt_zero]
  have strip := closePiAt_strip ns fields ordF.locals (closePiAt ns id hyps concl)
  have := stripPis_bindLocalsAt strip 0 Q
  simpa only [Nat.zero_add] using this

/-- The telescope that remains once the fields are stripped: it has exactly the hypotheses'
binders, and ends in the conclusion closed over the fields and hypotheses (behind the prefix). -/
theorem piTele_stripped_minor (ns : Names) {fields hyps : List Expr}
    (ordH : OrderedBinders hyps) (Q : List Nat) (concl : ConLeche.Expr)
    (flat : concl.piTele = (0, concl)) :
    (bindLocalsAt fields.length Q (bindLocals (fields.map localDepth) (closePiAt ns id hyps concl))).piTele =
      (hyps.length, bindLocalsAt (fields.length + hyps.length) Q
        (bindLocals (fields.map localDepth ++ hyps.map localDepth) concl)) := by
  have inner : (closePiAt ns id hyps concl).piTele = (hyps.length, bindLocals (hyps.map localDepth) concl) := by
    rw [piTele_closePiAt ns hyps ordH.locals, flat]
    simp [bindLocalsAt_zero]
  rw [← bindLocalsAt_zero, piTele_bindLocalsAt, piTele_bindLocalsAt, inner]
  simp only [Nat.zero_add]
  refine Prod.ext rfl ?_
  dsimp only
  rw [← bindLocalsAt_zero (List.map localDepth fields ++ List.map localDepth hyps),
    ← bindLocalsAt_zero (List.map localDepth hyps), bindLocalsAt_append, Nat.zero_add, List.length_map]

theorem getAppArgs_term_motiveApp (ns : Names) (motive : Expr) (xs : List Expr) (a : Expr)
    (h : (term ns id motive).getAppArgs = []) :
    (term ns id (.app (apps motive xs) a)).getAppArgs = xs.map (term ns id) ++ [term ns id a] :=
  getAppArgs_term_apps ns motive xs a h

/-! ### The statement's reading of a rule -/

section Parts
variable {ΓR : Context} {b : Block} {m : Member} {pre indices : List Expr}
  {motiveDepth majorDepth : Nat} {motiveType majorType : Expr} {rP nIdx p : Nat}

/-- **The statement's reading of a rule of a recursor with a shared prefix** (`iotaPartsOf`): the
minor at prefix slot `q` — a `∀` over `fields ++ hyps` concluding in the motive at the result indices
and the constructor application, closed over the earlier prefix — gives the explicit parts.  The
result indices are scoped by no loose bound variable and mention no induction hypothesis, so
dropping the hypotheses' slots leaves them closed over the fields and the prefix. -/
theorem SharedRecursorFrame.iotaPartsOf_eq
    (F : SharedRecursorFrame ΓR b m pre indices motiveDepth majorDepth motiveType majorType rP nIdx p)
    (n : Names) {j q : Nat} (rl : ConLeche.RecRule)
    {fields hyps resultIndices : List Expr} {ctorApp : Expr}
    (hq : (ConLeche.minorsOf ((closeDoms (declarationNames n b.recFormals)
      (sharedLocals pre indices majorDepth majorType)).take rP) p)[j]? = some q)
    (hD : (closeDoms (declarationNames n b.recFormals) (sharedLocals pre indices majorDepth majorType))[q]? =
      some (bindLocals ((sharedLocals pre indices majorDepth majorType).map localDepth |>.take q)
        (closePiAt (declarationNames n b.recFormals) id (fields ++ hyps)
          (term (declarationNames n b.recFormals) id
            (.app (apps (.fvar motiveDepth motiveType) resultIndices) ctorApp)))))
    (ordF : OrderedBinders fields) (ordH : OrderedBinders hyps)
    (fieldCount : rl.nfields = fields.length) (indexCount : resultIndices.length = nIdx)
    (closedIdx : ∀ a ∈ resultIndices, (term (declarationNames n b.recFormals) id a).looseBVarsBounded 0 = true)
    (noHyps : ∀ a ∈ resultIndices, ∀ l ∈ (term (declarationNames n b.recFormals) id a).fvarLeaves,
      l.1 ∉ hyps.map localDepth) :
    ConLeche.iotaPartsOf (m.recursor.translate n b.recFormals) (rP + nIdx) rP j rl =
      some (sharedParts (declarationNames n b.recFormals) b rP q
        ((sharedLocals pre indices majorDepth majorType).map localDepth |>.take q) fields resultIndices) := by
  obtain ⟨u,hfr⟩ := F.iotaFrame_eq n
  have hdom := F.majorAt n
  have len : (closeDoms (declarationNames n b.recFormals) (sharedLocals pre indices majorDepth majorType)).length =
      rP + nIdx + 1 := by simp [closeDoms, F.locals_length]
  have slotLt := F.slot_lt
  generalize declarationNames n b.recFormals = ns at hq hD hfr hdom len closedIdx noHyps ⊢
  generalize sharedLocals pre indices majorDepth majorType = xs at hq hD hfr hdom len ⊢
  generalize hQ : List.take q (List.map localDepth xs) = Q at hD ⊢
  generalize hc : term ns id ((apps (.fvar motiveDepth motiveType) resultIndices).app ctorApp) = concl at hD
  have qlt : q < rP := by
    have : q ∈ ConLeche.minorsOf ((closeDoms ns xs).take rP) p := List.mem_of_getElem? hq
    have h := (mem_minorsOf.mp this).1
    simp only [List.length_take, len] at h
    omega
  have hmot : rP + nIdx - (rP + nIdx - p) = p := by omega
  have preD : ((closeDoms ns xs).take rP).getD q default =
      bindLocals Q (closePiAt ns id (fields ++ hyps) concl) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt qlt, hD]; rfl
  unfold ConLeche.iotaPartsOf
  simp only [hfr, sharedResultBody_getAppFn, hmot, hq, preD, Nat.add_sub_cancel_left, bind, Option.bind, pure]
  have strip := strip_split_closePiAt ns (hyps := hyps) ordF Q concl
  have hdom' : ((closeDoms ns xs).drop rP).getD nIdx default = sharedMajorDom b m n rP nIdx := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_drop, hdom]; rfl
  rw [fieldCount, strip, hdom']
  simp only [sharedMajorDom_getAppFn, sharedMajorDom_getAppArgs]
  have flat : concl.piTele = (0, concl) := by
    rw [← hc]
    change (ConLeche.Expr.app _ _).piTele = _
    rfl
  have tele := piTele_stripped_minor ns (fields := fields) ordH Q concl flat
  rw [tele]
  have args : (bindLocalsAt (fields.length + hyps.length) Q
      (bindLocals (fields.map localDepth ++ hyps.map localDepth) concl)).getAppArgs =
      resultIndices.map (fun a => bindLocalsAt (fields.length + hyps.length) Q
        (bindLocals (fields.map localDepth ++ hyps.map localDepth) (term ns id a))) ++
      [bindLocalsAt (fields.length + hyps.length) Q
        (bindLocals (fields.map localDepth ++ hyps.map localDepth) (term ns id ctorApp))] := by
    rw [← hc, ← bindLocalsAt_zero, getAppArgs_bindLocalsAt, getAppArgs_bindLocalsAt,
      getAppArgs_term_apps ns (.fvar motiveDepth motiveType) resultIndices ctorApp rfl]
    simp [bindLocalsAt_zero]
  rw [args, List.take_left' (by simp [indexCount])]
  simp only [Option.some.injEq, ConLeche.IotaParts.mk.injEq, sharedParts]
  refine ⟨?_, ?_, trivial, ?_⟩
  · rw [List.mapIdx_mapIdx]; rfl
  · rw [List.map_map]
    apply List.map_congr_left
    intro a ha
    have := dropHypotheses (fields.map localDepth) (hyps.map localDepth) Q (term ns id a)
      (closedIdx a ha) (noHyps a ha)
    simp only [List.length_map] at this
    simp only [Function.comp, this]
  · have hlen : (List.map (fun j => ConLeche.Expr.bvar (rP + nIdx - 1 - j)) (List.range b.numParams) ++
        ConLeche.structPsAt 0 nIdx).length - nIdx =
        (List.map (fun j => ConLeche.Expr.bvar (rP + nIdx - 1 - j)) (List.range b.numParams)).length := by
      simp [ConLeche.structPsAt]
    rw [hlen, List.take_left' rfl, List.map_map]
    apply List.map_congr_left
    intro i hi
    have := List.mem_range.mp hi
    have hb : b.numParams ≤ rP := F.paramsLe
    simp only [Function.comp]
    rw [dropVars_bvar _ _ (by omega)]
    congr 1; omega

/-- **A recursive minor's rule** (`iotaPartsOf`): a `RecursiveMinor` at prefix slot `q` of the
frame's locals, after the motive at slot `p`, with the rule `j` of `minorsOf` at `q`.  The
`closedDomain` of the minor gives the closed domain the core statement reads. -/
theorem SharedRecursorFrame.iotaPartsOf_recursiveMinor
    (F : SharedRecursorFrame ΓR b m pre indices motiveDepth majorDepth motiveType majorType rP nIdx p)
    (n : Names) {j q : Nat} (rl : ConLeche.RecRule)
    {fields prefixVars resultIndices hyps calls : List Expr} {minor ctorApp : Expr} {depth : Nat} {ty rhs : Expr}
    (mn : RecursiveMinor fields prefixVars resultIndices hyps calls (.fvar motiveDepth motiveType) minor ctorApp
      depth ty rhs)
    (fieldOrder : LocalsAfter fields (arrayFvb prefixVars))
    (motiveIn : Expr.fvar motiveDepth motiveType ∈ prefixVars)
    (atQ : (sharedLocals pre indices majorDepth majorType)[q]? = some minor) (pq : p < q)
    (hq : (ConLeche.minorsOf ((closeDoms (declarationNames n b.recFormals)
      (sharedLocals pre indices majorDepth majorType)).take rP) p)[j]? = some q)
    (fieldCount : rl.nfields = fields.length) (indexCount : resultIndices.length = nIdx)
    (closedIdx : ∀ a ∈ resultIndices, (term (declarationNames n b.recFormals) id a).looseBVarsBounded 0 = true)
    (noHyps : ∀ a ∈ resultIndices, ∀ l ∈ (term (declarationNames n b.recFormals) id a).fvarLeaves,
      l.1 ∉ hyps.map localDepth) :
    ConLeche.iotaPartsOf (m.recursor.translate n b.recFormals) (rP + nIdx) rP j rl =
      some (sharedParts (declarationNames n b.recFormals) b rP q
        ((sharedLocals pre indices majorDepth majorType).map localDepth |>.take q) fields resultIndices) := by
  obtain ⟨hD, _, _⟩ := mn.closedDomain (declarationNames n b.recFormals) fieldOrder rfl motiveIn
    F.locals_ordered F.locals_motive atQ pq
  exact F.iotaPartsOf_eq n rl hq hD (orderedOfLocals fieldOrder) (orderedOfLocals mn.orderedHyps)
    fieldCount indexCount closedIdx noHyps

end Parts

/-! ### Mutual members -/

/-- The recursor's binders of mutual member `i`. -/
def MutualFamily.locals {roles ann Γ b L} (family : MutualFamily roles ann Γ b L)
    (i : Fin b.members.length) : List Expr :=
  sharedLocals L.prefixVars (family.memberLayout i).indices (family.memberLayout i).majorDepth
    (apps (recursiveFamily b b.members[i]) (L.params ++ (family.memberLayout i).indices))

/-- **Constructor `j` of mutual member `i`** (`iotaPartsOf`): the minor sits at slot
`numParams + members.length + (minors of the earlier members) + j` of the common prefix (the
position `minorsOf` returns), and the parts are the explicit ones over its fields and hypotheses. -/
theorem MutualFamily.iotaPartsOf_eq {roles ann Γ b L} (family : MutualFamily roles ann Γ b L)
    (n : Names) (i : Fin b.members.length) (j : Fin b.members[i].ctors.length) (rl : ConLeche.RecRule)
    (fieldCount : rl.nfields = b.members[i].ctors[j].numFields)
    (closedIdx : ∀ a ∈ (family.constructorLayout i j).resultIndices,
      (term (declarationNames n b.recFormals) id a).looseBVarsBounded 0 = true)
    (noHyps : ∀ a ∈ (family.constructorLayout i j).resultIndices,
      ∀ l ∈ (term (declarationNames n b.recFormals) id a).fvarLeaves,
        l.1 ∉ (family.constructorLayout i j).hyps.map localDepth) :
    ConLeche.iotaPartsOf (b.members[i].recursor.translate n b.recFormals)
        (b.recPrefix + b.members[i].numIndices) b.recPrefix j rl =
      some (sharedParts (declarationNames n b.recFormals) b b.recPrefix
        (b.numParams + b.members.length + ((b.members.take i).map (fun m => m.ctors.length)).sum + j)
        ((family.locals i).map localDepth |>.take
          (b.numParams + b.members.length + ((b.members.take i).map (fun m => m.ctors.length)).sum + j))
        (family.constructorLayout i j).fields (family.constructorLayout i j).resultIndices) := by
  have F := family.sharedFrame i
  have cert := family.constructorAt i j
  have ordQ := F.locals_ordered
  have pre : L.prefixVars <+: family.locals i :=
    (List.prefix_append _ _).trans (List.prefix_append _ _)
  have minors := family.minorsOf_eq (declarationNames n b.recFormals) ordQ pre i
  have hq : (ConLeche.minorsOf ((closeDoms (declarationNames n b.recFormals) (family.locals i)).take b.recPrefix)
      (b.numParams + i.val))[j.val]? = some (b.numParams + b.members.length +
        ((b.members.take i).map (fun m => m.ctors.length)).sum + j) := by
    unfold MutualFamily.locals
    rw [minors]; simp
  have atMinor := getElem?_of_prefix pre (family.minorAt i j)
  have atMotive := getElem?_of_prefix pre (family.prefixMotiveAt i)
  have lt : b.numParams + i.val < b.numParams + b.members.length +
      ((b.members.take i).map (fun m => m.ctors.length)).sum + j := by
    have := i.isLt
    omega
  have count : (family.constructorLayout i j).fields.length = b.members[i].ctors[j].numFields :=
    cert.opening.fieldCount
  exact F.iotaPartsOf_recursiveMinor n rl cert.minor cert.opening.fieldOrder
    (List.mem_of_getElem? (family.prefixMotiveAt i)) atMinor lt hq (by rw [fieldCount, count])
    cert.opening.indexCount closedIdx noHyps

end VLean.Core.Families
