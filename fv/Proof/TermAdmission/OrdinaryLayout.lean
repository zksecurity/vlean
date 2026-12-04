import Spec.TermAdmission.Semantics
import Proof.TermAdmission.PointModel

set_option autoImplicit false
namespace VLean.TermAdmission.Ordinary
open Core Core.Admission CoreSoundness
open ConLeche.Model

def OnlyPoints (history : List Declaration) : Prop :=
  ∀ d ∈ history, ∃ p, d = .point p ∧ p.name ∉ Reserved.protectedNames

def names : Names := ⟨.num .anonymous, .num .anonymous⟩
def formals (p : Point) : List ConLeche.Name := (List.range p.universes).map names.levelParam

theorem formalLength (p : Point) : (formals p).length = p.universes := by simp [formals]
theorem formalDistinct (p : Point) : (formals p).Nodup := by
  apply List.Pairwise.map _ _ List.nodup_range
  intro x y ne h; exact ne (ConLeche.Name.num.inj h).2

def template (p : Point) := term (declarationNames names (formals p)) id
def cv (p : Point) : ConLeche.ConstantVal := ⟨names.constant p.index,formals p,template p p.type⟩
def info (p : Point) := pointInfo p.value (cv p) (template p (p.value.body?.getD (.sort .zero)))

theorem infoVal (p : Point) : (info p).toConstantVal = cv p := by
  cases h : p.value <;> simp [info,pointInfo,h,ConLeche.ConstantInfo.toConstantVal]

theorem infoName (p : Point) : (info p).name = names.constant p.index :=
  congrArg ConLeche.ConstantVal.name (infoVal p)

structure Layout (Γ : Families.Context) (xs : List Declaration) : Prop where
  types : ∀ i u t q, Γ.1.constType i u t q ↔
    ∃ p, Declaration.point p ∈ xs ∧ p.index = i ∧ p.universes = u ∧ p.type = t
  values : ∀ i v q, Γ.1.constValue i v q → ∃ p, Declaration.point p ∈ xs ∧ p.index = i ∧ p.value = .definition v
  op : ∀ i, Γ.1.natOpClass i = 0
  nat : ∀ i, Γ.1.natAddress i = false
  natCtor : ∀ i, Γ.1.natCtorAddress i = none
  boolCtor : ∀ i, Γ.1.boolCtorAddress i = none
  string : ∀ i, Γ.1.stringAddress i = none
  quot : ∀ i, Γ.1.quotAddress i = none
  recData : ∀ i p n q, ¬Γ.1.recData i p n q
  link : ∀ k c j, ¬Γ.2.ctorOf k c j
  ind : ∀ i p n f r, ¬Γ.2.indData i p n f r
  item : ∀ r j n k rhs, ¬Γ.2.recItem r j n k rhs

theorem emptyLayout : Layout empty [] := by
  constructor
  · intro i u t q; simp [empty]
  · intros; contradiction
  all_goals intros <;> first | rfl | exact fun h => h

theorem layoutStep {Γ : Families.Context} {xs : List Declaration} (prev : Layout Γ xs) (p : Point)
    (ord : p.name ∉ Reserved.protectedNames) : Layout (publishPoint Γ p) (.point p :: xs) := by
  have ops : p.name ∉ (List.range 14).map (fun i => primitiveName (i+1)) :=
    fun h => ord (List.mem_append_left _ h)
  have ofList : p.name ≠ ConLeche.stringOfListName := fun h => ord (h ▸ (by decide))
  have ofNat : p.name ≠ ConLeche.charOfNatName := fun h => ord (h ▸ (by decide))
  refine ⟨?_,?_,?_,prev.nat,prev.natCtor,prev.boolCtor,?_,?_,prev.recData,prev.link,prev.ind,prev.item⟩
  · intro i u t q
    change (Γ.1.constType i u t q ∨ _) ↔ _
    rw [prev.types]
    constructor
    · rintro (⟨d,mem,props⟩ | ⟨rfl,rfl,rfl⟩)
      · exact ⟨d,.tail _ mem,props⟩
      · exact ⟨p,.head _,rfl,rfl,rfl⟩
    · rintro ⟨d,mem,props⟩
      rcases List.mem_cons.mp mem with eq | mem
      · obtain rfl := Declaration.point.inj eq
        exact .inr ⟨props.1.symm,props.2.1.symm,props.2.2.symm⟩
      · exact .inl ⟨d,mem,props⟩
  · rintro i v q (old | ⟨rfl,h⟩)
    · obtain ⟨d,mem,props⟩ := prev.values _ _ _ old
      exact ⟨d,.tail _ mem,props⟩
    · refine ⟨p,.head _,rfl,?_⟩
      cases h' : p.value <;> simp_all [PointValue.published?]
  · intro i
    change (if i = p.index then (((List.range 14).map (fun i => primitiveName (i+1))).idxOf? p.name |>.map (·+1)).getD 0 else Γ.1.natOpClass i) = 0
    simp [List.idxOf?_eq_none_iff.mpr ops,prev.op]
  · intro i; simp [publishPoint,publish,ofList,ofNat,prev.string]
  · intro i; simp [publishPoint,publish,prev.quot]

theorem agreements {Γ : Families.Context} {xs : List Declaration} (layout : Layout Γ xs)
    {E : ConLeche.Env} (stored : ∀ p, Declaration.point p ∈ xs → E.find? (names.constant p.index) = some (info p))
    (lv : Nat → ConLeche.Name) : Recursive.Agreements Γ.1 Γ.2 ⟨names.constant,lv⟩ E := by
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_⟩,⟨?_⟩,?_,⟨?_⟩,⟨?_,?_,?_,?_⟩,⟨?_⟩,?_,
    CoreSoundness.noLift layout.quot,CoreSoundness.noInd layout.quot⟩
  · intro c q t k cls gt; rw [layout.op] at cls; omega
  · intro c q t v sel; rw [layout.boolCtor] at sel; contradiction
  · intro c q t v sel; rw [layout.natCtor] at sel; contradiction
  · intro c q t sel; rw [layout.string] at sel; contradiction
  · rintro c u q tag ⟨sel,_⟩; rw [layout.string] at sel; contradiction
  · intro c q t sel; rw [layout.nat] at sel; contradiction
  · intro c u q t ht
    obtain ⟨p,mem,rfl,rfl,rfl⟩ := (layout.types _ _ _ _).mp ht
    refine ⟨_,stored p mem,?_,?_,?_⟩ <;> rw [infoVal]
    · exact formalLength p
    · exact formalDistinct p
    · rfl
  · intro c u q t v ht hv _
    obtain ⟨p,mem,rfl,isDef⟩ := layout.values _ _ _ hv
    refine ⟨cv p,.abbrev,?_⟩
    have h := stored p mem
    unfold info at h
    rw [isDef] at h
    exact h
  · intro c k np nf q rf data; exact (layout.ind _ _ _ _ _ data).elim
  · intro c k np nf q rf link; exact (layout.link _ _ _ link).elim
  · intro c np data; exact (layout.ind _ _ _ _ _ data).elim
  · intro r p i q role data; exact (layout.recData _ _ _ _ data).elim
  · intro k c j p f q role link; exact (layout.link _ _ _ link).elim
  · intro k c j link; exact (layout.link _ _ _ link).elim
  · intro r j f k rhs cv mi rp ik rs item; exact (layout.item _ _ _ _ _ item).elim
  · intro r k j nf rhs c ord np fields q p i rank cv ik rules cc count rl data
    exact (layout.recData _ _ _ _ data).elim
  · intro r p i q np data; exact (layout.recData _ _ _ _ data).elim

end VLean.TermAdmission.Ordinary
