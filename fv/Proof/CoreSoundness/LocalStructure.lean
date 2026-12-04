import Proof.CoreSoundness.LocalProjection

set_option autoImplicit false
namespace VLean.CoreSoundness.Locality
open VLean.Core VLean.Core.StructureRows
open VLean.Core.Recursive (Fact)
variable {s : Environment} {ds : RecursorRows.Declarations} {K A : Nat → Prop} {P : Fact → Prop}

theorem pairs {xs ys : List Expr}
    (h : Recursive.ParameterPairs (fun x y => ∃ m, P (.defeq x y m)) xs ys)
    (kx : All K xs) (ky : All K ys) :
    Recursive.ParameterPairs (fun x y => ∃ m, Filter K P (.defeq x y m)) xs ys := by
  induction h with
  | nil => exact .nil
  | cons hd _ ih =>
    refine .cons (fun diff => ?_) (ih (fun _ hx => kx _ (.tail _ hx)) (fun _ hy => ky _ (.tail _ hy)))
    obtain ⟨m,step⟩ := hd diff
    exact ⟨m,step,kx _ (.head _),ky _ (.head _)⟩

theorem etaFields {c : Nat} {a : Expr} {b : Bool} {fs : List Expr}
    (h : EtaFields (Core.Recursive.DefEq P) c a b fs) (ka : Kept K a) (kf : All K fs) :
    EtaFields (Core.Recursive.DefEq (Filter K P)) c a b fs := by
  induction h with
  | eta_fields_nil => exact .eta_fields_nil
  | eta_fields_snoc p v _ same eq ih =>
    exact .eta_fields_snoc p v (ih (fun _ hx => kf _ (List.mem_append_left _ hx))) same
      (fun ne => ⟨eq ne,ka,kf _ (by simp)⟩)

theorem exactFields {c : Nat} {a : Expr} {fs : List Expr}
    (h : EtaFields (Core.Recursive.DefEq P) c a true fs) (ka : Kept K a) : All K fs := by
  induction h with
  | eta_fields_nil => simp [All]
  | eta_fields_snoc p v _ same _ ih =>
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact ih _ hx
    · obtain rfl := List.mem_singleton.mp hx
      rw [← same rfl]
      exact ka

theorem keepConstructor (cl : Closed s ds K) (sub : ∀ i, K i → A i)
    {b : Expr} {ind k : Nat} {us : List Level} {ps fs : List Expr}
    (h : Constructor ds.toDeclarations b ind k us ps fs) (kk : K k) :
    Constructor (tables ds A).toDeclarations b ind k us ps fs := by
  obtain ⟨sp,ord,data,q,count⟩ := h
  have ki := (cl.family _ _ _ ord).mp kk
  exact ⟨sp,⟨sub _ kk,sub _ ki,ord⟩,⟨sub _ ki,data⟩,q,sub _ kk,count⟩

theorem etaMajor (checked : Bool) (cl : Closed s ds K) (sub : ∀ i, K i → A i)
    (prod : Produces K P) {a b : Expr} (ka : Kept K a)
    (row : EtaMajorWith (if checked then Recursive.etaArity ds.toDeclarations else fun _ _ => True) ds.toDeclarations
      (Core.Recursive.DefEq P) (Core.Recursive.Infer P) (Core.Recursive.Red P) a b) :
    Kept K b ∧ EtaMajorWith (if checked then Recursive.etaArity (tables ds A).toDeclarations else fun _ _ => True)
      (tables ds A).toDeclarations (Core.Recursive.DefEq (Filter K P)) (Core.Recursive.Infer (Filter K P))
      (Core.Recursive.Red (Filter K P)) a b := by
  cases row with
  | eta_major ty family ind k us ps fs ctor head type step projs data arity =>
    have kt := inferOut prod type ka
    have kf := optionalOut prod step kt
    obtain ⟨ki,kps⟩ := spineKept head kf
    have kk := (cl.family _ _ _ ctor.2.1).mpr ki
    have fields := exactFields projs ka
    have construct := keepConstructor cl sub ctor kk
    have kb : Kept K b := by
      have foldSp {e h : Expr} {args : List Expr} (sp : Spine e h args) : args.foldl Expr.app h = e := by
        induction sp with
        | spine_head => rfl
        | spine_app _ _ _ _ _ ih => simp [List.foldl_append,ih]
      rw [← foldSp ctor.1,foldKept]
      exact ⟨kk,fun a ha => (List.mem_append.mp ha).elim (kps _) (fields _)⟩
    obtain ⟨sf⟩ := data
    exact ⟨kb,.eta_major _ _ _ _ _ _ _ _ _ construct head ⟨type,ka⟩ (opt step kt)
      (etaFields projs ka fields) (.eta_data _ (sortFlag prod sf kf)) arity⟩

theorem structureEq (checked : Bool) (cl : Closed s ds K) (sub : ∀ i, K i → A i)
    (prod : Produces K P) {kind : EqualityKind} {a b : Expr} {mode : Bool} (ka : Kept K a) (kb : Kept K b)
    (row : EqualityWith (corePolicy checked s ds.toDeclarations P).structureHead (corePolicy checked s ds.toDeclarations P).unit
      s ds.toDeclarations (Core.Recursive.DefEq P) (Core.Recursive.Infer P) (Core.Recursive.Red P) (Core.Recursive.Normal P)
      kind a b mode) :
    EqualityWith (corePolicy checked (source s A) (tables ds A).toDeclarations (Filter K P)).structureHead
      (corePolicy checked (source s A) (tables ds A).toDeclarations (Filter K P)).unit (source s A) (tables ds A).toDeclarations
      (Core.Recursive.DefEq (Filter K P)) (Core.Recursive.Infer (Filter K P)) (Core.Recursive.Red (Filter K P))
      (Core.Recursive.Normal (Filter K P)) kind a b mode := by
  cases row with
  | defeq_struct a b ta tb ind k us ps fs strict mode head ctor lt rt eq fields ln rn cond output =>
    obtain ⟨kk,args⟩ := spineKept ctor.1 kb
    have kp : All K ps := fun a ha => args _ (List.mem_append_left _ ha)
    have kfs : All K fs := fun a ha => args _ (List.mem_append_right _ ha)
    have kt := inferOut prod lt ka
    refine .defeq_struct _ _ _ _ _ _ _ _ _ _ _ head (keepConstructor cl sub ctor kk) ⟨lt,ka⟩ ⟨rt,kb⟩
      (fun diff => ⟨eq diff,kt,inferOut prod rt kb⟩) (etaFields fields ka kfs) ⟨ln,ka⟩ ⟨rn,kb⟩ ?_ output
    cases checked
    · trivial
    · obtain ⟨f,vs,ps',step,sp,arity,levels,values⟩ := cond
      exact ⟨f,vs,ps',opt step kt,sp,arity,levels,pairs values kp (spineKept sp (optionalOut prod step kt)).2⟩
  | defeq_unit a b ty family other ind k q us ps strict mode lh rh ar hd ord it step decl data ir eq ln rn cond output =>
    have kt := inferOut prod it ka
    have kf := optionalOut prod step kt
    have ki := (spineKept hd kf).1
    have kk := (cl.family _ _ _ ord).mpr ki
    refine .defeq_unit _ _ _ _ _ _ _ _ _ _ _ _ lh rh ar hd ⟨sub _ kk,sub _ ki,ord⟩ ⟨it,ka⟩
      (opt step kt) ⟨sub _ ki,decl⟩ ⟨sub _ kk,data⟩ ⟨ir,kb⟩ (fun d => ⟨eq d,kf,inferOut prod ir kb⟩)
      ⟨ln,ka⟩ ⟨rn,kb⟩ ?_ output
    cases checked
    · trivial
    · exact fun hl hp => ⟨cond hl hp,kb⟩

end VLean.CoreSoundness.Locality
