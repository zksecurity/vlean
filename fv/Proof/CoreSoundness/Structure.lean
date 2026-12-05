import Spec.Rules.StructureRows
import Proof.CoreSoundness.Derivations
import ConLeche.Model.Rules.CertsSound
set_option autoImplicit false
namespace VLean.CoreSoundness.StructureProof
open VLean.Core ConLeche.Model ConLeche.Model.Rules

private theorem nextProjection (c : ConLeche.Name) (a : ConLeche.Expr) (n : Nat) :
    ConLeche.etaProjs c a (n + 1) = ConLeche.etaProjs c a n ++ [.proj c n a] := by
  simp [ConLeche.etaProjs, List.range_succ]

theorem exactFields (n : Names) (r : Nat → Nat) {eq : Expr → Expr → Bool → Prop} {c : Nat}
    {a : Expr} {fields : List Expr} (h : StructureRows.EtaFields eq c a true fields) :
    fields.map (term n r) = ConLeche.etaProjs (n.constant c) (term n r a) fields.length := by
  induction h with
  | eta_fields_nil => rfl
  | eta_fields_snoc p v _ same _ ih =>
    rw [← same rfl]
    simp [ih, nextProjection, term]

private inductive Compared (P : ConLeche.Expr → ConLeche.Expr → Prop) :
    List ConLeche.Expr → List ConLeche.Expr → Prop where
  | nil : Compared P [] []
  | cons {x y xs ys} : P x y → Compared P xs ys → Compared P (x :: xs) (y :: ys)

private theorem Compared.snoc {P : ConLeche.Expr → ConLeche.Expr → Prop} {xs ys x y}
    (prev : Compared P xs ys) (last : P x y) : Compared P (xs ++ [x]) (ys ++ [y]) := by
  induction prev with
  | nil => exact .cons last .nil
  | cons h _ ih => exact .cons h ih

private theorem Compared.values {V : Type _} [ConLeche.SetTheory V] {M : ConLeche.Name → List Nat → V}
    {φ : ConLeche.Name → Nat} {d : Nat} {xs ys} (h : Compared (DefEqSem M φ d) xs ys) :
    DefEqListSem M φ d xs ys := by
  induction h with
  | nil => exact DefEqList.nil_sound
  | cons eq _ ih => exact DefEqList.cons_sound eq ih

theorem fieldValuesWith {V : Type _} [ConLeche.SetTheory V] {eq : Expr → Expr → Bool → Prop} {n : Names} {env : ConLeche.Env}
    (m : EnvModel V env) (φ : ConLeche.Name → Nat) (related : ∀ {a b mode}, eq a b mode → Related m n φ a b) (r : Reindexing)
    {c : Nat} {a : Expr} {b : Bool} {fs : List Expr} (h : StructureRows.EtaFields eq c a b fs)
    (sa : Scoped r.available a) (sf : ∀ f ∈ fs, Scoped r.available f) :
    DefEqListSem m.M φ r.depth (fs.map (term n r.index))
      (ConLeche.etaProjs (n.constant c) (term n r.index a) fs.length) := by
  apply Compared.values
  induction h with
  | eta_fields_nil => exact .nil
  | eta_fields_snoc p v _ _ field ih =>
    let w : World := ⟨r.available,r.index,r.depth,r.below,r.ordered⟩
    have old := ih (fun x mem => sf x (List.mem_append_left _ mem))
    have last := (opt (φ := φ) (fun ne => related (field ne))) w sa (sf v (by simp))
    simpa [w, term, nextProjection] using old.snoc (DefEq.symm_sound last)

theorem fieldValues {V : Type _} [ConLeche.SetTheory V] {s : Environment} {n : Names} {env : ConLeche.Env}
    (m : EnvModel V env) (φ : ConLeche.Name → Nat) (ag : EnvironmentAgreement s n env) (r : Reindexing)
    {c : Nat} {a : Expr} {b : Bool} {fs : List Expr} (h : StructureRows.EtaFields (DefEq s) c a b fs)
    (sa : Scoped r.available a) (sf : ∀ f ∈ fs, Scoped r.available f) :
    DefEqListSem m.M φ r.depth (fs.map (term n r.index))
      (ConLeche.etaProjs (n.constant c) (term n r.index a) fs.length) :=
  fieldValuesWith m φ (fun h => eqSem m ag h) r h sa sf

theorem majorConstructor (n : Names) (r : Nat → Nat) {ds : ProjectionRows.Declarations}
    {eq : Expr → Expr → Bool → Prop} {infer red : Expr → Expr → Prop} {a b : Expr}
    {arity : Nat → List Level → Prop} (h : StructureRows.EtaMajorWith arity ds eq infer red a b) :
    ∃ (c k : Nat) (us : List Level) (params : List Expr) (nf : Nat), ds.ctorOf k c 0 ∧
      ds.indData c params.length 0 1 0 ∧ (∃ q, ds.ctorData k params.length nf q) ∧
      term n r b = ConLeche.Expr.mkAppN (.const (n.constant k) (us.map (level n)))
        (params.map (term n r) ++ ConLeche.etaProjs (n.constant c) (term n r a) nf) := by
  cases h with
  | eta_major _ _ c k us params fields ctor _ _ _ projections _ =>
    obtain ⟨sp,ord,ind,arity⟩ := ctor
    obtain ⟨head,args⟩ := spineAgreement n r _ _ _ sp
    refine ⟨c,k,us,params,fields.length,ord,ind,arity,?_⟩
    simpa [head,args,exactFields n r projections,term] using (ConLeche.Expr.mkAppN_getApp (term n r b)).symm

end VLean.CoreSoundness.StructureProof
