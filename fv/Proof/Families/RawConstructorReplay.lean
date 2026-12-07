/- The syntactic parts of a constructor row suffice to reconstruct the
minor's type and the recursor equation. A reference does not need the typed
constructor or equation witnesses that the actual admission must supply. -/
import Proof.Families.RawOpeningReference
import Proof.Families.DeterministicFrame

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission

structure IndexedConstructorSyntax (ann : Nat → Option Nat) (b : Block) (m : Member)
    (c : Constructor) (params prefixVars : List Expr) (motive minor : Expr) where
  shifted : Expr
  fields : List Expr
  paramDomains : List Expr
  domains : List Expr
  indices : List Expr
  minorDepth : Nat
  minorType : Expr
  shift : LInst c.type (universes b.numUniverses b.large.toNat) shifted
  opening : RawOpening ann params.length shifted (params ++ fields) (paramDomains ++ domains)
    (apps (.const m.former.index (universes b.numUniverses b.large.toNat)) (params ++ indices))
  fieldCount : fields.length = c.numFields
  indexCount : indices.length = m.numIndices
  fieldOrder : LocalsAfter fields (arrayFvb prefixVars)
  kind : IndexedMinor fields prefixVars indices motive minor
    (apps (.const c.index (universes b.numUniverses b.large.toNat)) (params ++ fields))
    minorDepth minorType c.rhs

theorem IndexedConstructor.syntax {ann ΓF ΓR b m c params pre motive minor res erased}
    (h : IndexedConstructor ann ΓF ΓR b m c params pre motive minor res erased) :
    Nonempty (IndexedConstructorSyntax ann b m c params pre motive minor) := by
  obtain ⟨shifted,fields,paramDomains,domains,indices,depth,type,_,raw,_,kind,_⟩ := h.shape
  exact ⟨⟨shifted,fields,paramDomains,domains,indices,depth,type,raw.shift,
    raw.telescope.rawOpening,raw.fieldCount,raw.indexCount,raw.fieldOrder,kind⟩⟩

/-- The order on fields extends the order on the whole prefix, allowing one
renaming for the parameters, motive, current minor and fields. -/
theorem IndexedConstructorSyntax.positioned {ann b m c params pre motive minor}
    (s : IndexedConstructorSyntax ann b m c params pre motive minor) (n : Names)
    (order : OrderedBinders pre) :
    ∃ r : Nat → Nat, Function.Injective r ∧
      (pre ++ s.fields).map (r ∘ localDepth) = List.range (pre.length + c.numFields) := by
  obtain ⟨r,inj,positions⟩ := OrderedBinders.positions n (order.join s.fieldOrder)
  exact ⟨r,inj,by simpa only [List.length_append,s.fieldCount] using positions⟩

/-- First align constructor fields against the raw opening of a reference.
This uses the original exported type, not a purported normal form. -/
theorem IndexedConstructorSyntax.alignFields {ann b m c params pre motive minor}
    (s : IndexedConstructorSyntax ann b m c params pre motive minor) {ann' : Nat → Option Nat}
    (n n' : Names) (r r' : Nat → Nat)
    (wrappers : ∀ i j, (declarationNames n b.recFormals).constant i = n'.constant j → ann i = ann' j)
    {ps fs ds : List Expr} {shifted terminal : Expr}
    (ref : RawOpening ann' params.length shifted (ps ++ fs) ds terminal)
    (source : term (declarationNames n (familyFormals b.numUniverses)) id c.type = term n' r' shifted)
    (positions : (params ++ s.fields).map (r ∘ localDepth) = (ps ++ fs).map (r' ∘ localDepth))
    (psLength : ps.length = params.length)
    (parameters : params.map (term (declarationNames n b.recFormals) r) = ps.map (term n' r')) :
    s.fields.map (term (declarationNames n b.recFormals) r) = fs.map (term n' r') := by
  have shared : ((params ++ s.fields).take params.length).map (term (declarationNames n b.recFormals) r)
      = ((ps ++ fs).take params.length).map (term n' r') := by
    calc
      _ = params.map (term (declarationNames n b.recFormals) r) := by rw [List.take_append_length]
      _ = ps.map (term n' r') := parameters
      _ = _ := by rw [← psLength,List.take_append_length]
  have aligned := RawOpening.translateUnique wrappers s.opening ref
    ((translatedShift b n r s.shift).trans source) positions shared
  rw [List.map_append,List.map_append,parameters] at aligned
  exact List.append_cancel_left aligned.1

/-- A constructor's dependent minor type is fixed by the translated
parameters, fields and indices. Reference code can directly close the
named expression and need not construct a second `ClosePi` derivation. -/
theorem IndexedConstructorSyntax.minorType_eq {ann b m c params pre motive minor}
    (s : IndexedConstructorSyntax ann b m c params pre motive minor) (n : Names)
    (r : Nat → Nat) (inj : Function.Injective r) :
    let ns := declarationNames n b.recFormals
    term ns r s.minorType =
      closePiAt ns r s.fields
        (.app (ConLeche.Expr.mkAppN (term ns r motive) (s.indices.map (term ns r)))
          (ConLeche.Expr.mkAppN (.const (n.constant c.index)
            ((familyFormals b.numUniverses).map .param)) ((params ++ s.fields).map (term ns r)))) := by
  intro ns
  rw [closePiEq (fun _ _ _ _ _ => id) s.kind.typeShape ns r inj]
  simp only [term,apps,RecursorProof.translateApps]
  rw [show (universes b.numUniverses b.large.toNat).map (level ns) = _ from selectedFormals b n]
  rfl

/-- A raw opening whose field domains mention no member of the block
cannot mark any recursive field, even by the erased case. The test only
uses the field domains, not their inhabitance or their inferred types. -/
theorem RecursiveFields.flagOff {ann ΓF b m params minDepth motive recApplied}
    {fields domains hyps calls walked recursiveFields : List Expr} {flag : Bool}
    (fold : RecursiveFields ann ΓF b m params minDepth motive recApplied
      fields domains hyps calls walked recursiveFields flag)
    (n : Names) (inj : Function.Injective n.constant) (r : Nat → Nat)
    (absent : ∀ a ∈ domains,
      (term n r a).nestOcc [n.constant m.former.index] 0 0 = false) : flag = false := by
  induction fold with
  | nil => rfl
  | plain _ _ _ _ _ _ _ _ _ _ _ ih =>
    exact ih (fun a h => absent a (List.mem_append_left _ h))
  | erased _ _ _ _ _ _ _ _ _ domain _ _ _ _ view _ _ =>
    have yes := occurrenceAtRoot n inj r view.occurs
    have no := absent domain (List.mem_append_right _ (.head _))
    change (term n r domain).nestOcc [n.constant m.former.index] 0 0 = true at yes
    rw [yes] at no
    contradiction
  | recursive _ _ _ _ _ _ _ _ _ _ domain _ _ _ _ _ _ _ view _ _ _ _ _ =>
    have yes := occurrenceAtRoot n inj r view.occurs
    have no := absent domain (List.mem_append_right _ (.head _))
    change (term n r domain).nestOcc [n.constant m.former.index] 0 0 = true at yes
    rw [yes] at no
    contradiction

end VLean.Core.Families
