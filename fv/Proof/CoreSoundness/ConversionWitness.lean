import Proof.CoreSoundness.RecursiveSound
import Proof.CoreSoundness.RecursiveEmbedding
import Proof.CoreSoundness.StructureModel

set_option autoImplicit false
namespace VLean.Core.Recursive
open VLean.CoreSoundness
open VLean.Core
open VLean.Core.Recursive (Fact BaseRow Derivation)
variable {s : Environment} {ds : ProjectionRows.Declarations}

theorem derive {f : Fact} (h : CoreRow s ds (CoreTree s ds) f) : CoreTree s ds f :=
  Derivation.step _ h (fun _ h => h)

theorem baseStep {f : Fact} (h : BaseRow s basePremises (CoreTree s ds) f) : CoreTree s ds f :=
  derive (.base h)

theorem compareReduction {a b : Expr} (step : CoreTree s ds (.red a b)) (shape : Shape s b)
    (cl : closedPair a b) : CoreTree s ds (.defeq a b true) :=
  baseStep (.defeq_red a b b true true false step (fun h => nomatch h) (fun _ => rfl)
    (fun _ => shape) ⟨cl.1,cl.2,.inr rfl⟩)

theorem checkConversion {a b : Expr} (k : Nat) (conv : CoreTree s ds (.defeq a b true))
    (cl : closedPair a b) :
    CoreTree s ds (.check (.app (.fvar (k+1) (.pi b (.sort .zero))) (.fvar k a)) (.sort .zero)) := by
  apply baseStep
  apply BaseRow.check_app _ _ (.pi b (.sort .zero)) b (.sort .zero) a _
  · exact baseStep (.check_fvar _ _ ⟨rfl,by simp [Expr.lbr,cl.2]⟩)
  · exact .inl rfl
  · exact baseStep (.check_fvar _ _ ⟨rfl,cl.1⟩)
  · exact fun _ => conv
  · exact .inst_skip _ _ _ rfl (by decide)
  · exact ⟨rfl,rfl⟩

theorem compareArguments {a b t : Expr} (k : Nat) (conv : CoreTree s ds (.defeq a b true))
    (cl : closedPair a b) :
    CoreTree s ds (.defeq (.app (.fvar k t) a) (.app (.fvar k t) b) true) := by
  have shape (x : Expr) : Shape s (.app (.fvar k t) x) :=
    .shape_other _ _ [x] (.spine_app _ _ _ [] (.spine_head _ (fun _ _ h => nomatch h))) trivial
  exact baseStep (.defeq_app _ _ _ _ true true (fun ne => (ne rfl).elim) (fun _ => conv)
    (shape a) (shape b) ⟨by simp [Expr.lbr,cl.1],by simp [Expr.lbr,cl.2],.inr rfl⟩)

theorem structureLast {a b : Expr} {i : Bool} {kind : StructureRows.EqualityKind}
    (h : StructureEquality s ds kind a b i) : StructureComparisonRow s ds (CoreTree s ds) kind a b i := by
  let bs : ∀ {f}, BaseRow s basePremises (CoreTree s ds) f → CoreTree s ds f := @baseStep s ds
  have cmp {x y : Expr} {j : Bool} := @embedDefEq s (CoreTree s ds) @bs x y j
  have fs {k : Nat} {t : Expr} {exact : Bool} {fields : List Expr}
      (h : StructureRows.EtaFields (VLean.CoreSoundness.DefEq s) k t exact fields) :
      StructureRows.EtaFields (Core.Recursive.DefEq (CoreTree s ds)) k t exact fields := by
    induction h with
    | eta_fields_nil => exact .eta_fields_nil
    | eta_fields_snoc p v _ same field prev => exact .eta_fields_snoc p v prev same (fun ne => cmp (field ne))
  have refl (xs : List Expr) : ParameterPairs (fun x y => ∃ j, CoreTree s ds (.defeq x y j)) xs xs := by
    induction xs with
    | nil => exact .nil
    | cons x xs ih => exact .cons (fun h => (h rfl).elim) ih
  cases h with
  | defeq_struct _ _ ta tb fam c k us ps fields strict _ hd ctor ia ib ty fe na nb step sp ar out =>
    exact .defeq_struct a b ta tb c k us ps fields strict i hd ctor
      (embedInfer @bs ia) (embedInfer @bs ib) (fun ne => cmp (ty ne)) (fs fe) (embedNormal @bs na)
      (embedNormal @bs nb) ⟨fam,us,ps,step.imp_right (embedRed @bs),sp,ar,.inl rfl,refl ps⟩ out
  | defeq_unit _ _ ty fam ot c k q us ps strict _ lh rh ar sp ord ia step ind cd ib types na nb typed out =>
    exact .defeq_unit a b ty fam ot c k q us ps strict i lh rh ar sp ord (embedInfer @bs ia)
      (step.imp_right (embedRed @bs)) ind cd (embedInfer @bs ib) (fun ne => cmp (types ne))
      (embedNormal @bs na) (embedNormal @bs nb) (fun a b => embedCheck @bs (typed a b)) out

theorem structureStep {a b : Expr} {i : Bool} {kind : StructureRows.EqualityKind}
    (h : StructureEquality s ds kind a b i) : CoreTree s ds (.defeq a b i) :=
  derive (.structureEq (structureLast h))

end VLean.Core.Recursive
