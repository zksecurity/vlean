import Spec.Rules.Families.Indexed
import Proof.Families.IndexedFormer
import Proof.Families.IndexUniverses
import Proof.Families.StageReplays

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory.Tower

structure IndexedFrame (roles : Roles) (ann : Nat → Option Nat) (Γ : Context) (b : Block) (m : Member) where
  params : List Expr
  indices : List Expr
  paramDomains : List Expr
  indexDomains : List Expr
  minors : List Expr
  motiveDepth : Nat
  majorDepth : Nat
  motiveType : Expr
  shifted : Expr
  terminal : Expr
  result : Level
  blockLevel : Level
  erasure : List Bool
  former : IndexedFormerOpening ann (withTypes Γ b roles b.formers) b m params indices paramDomains indexDomains
    shifted terminal result blockLevel
  eliminates : IndexedElimination b m blockLevel erasure
  minorCount : minors.length = m.ctors.length
  recursor : let ΓR := withTypes Γ b roles b.entries
    let M := apps (.const m.former.index (universes b.numUniverses b.large.toNat)) (params ++ indices)
    let mot := Expr.fvar motiveDepth motiveType
    IndexedRecursorShape ΓR b m (params ++ mot :: minors) indices mot (.fvar majorDepth M) M motiveType
  constructors : ∀ j : Fin m.ctors.length, ∃ minor flag,
    minors[j.val]? = some minor ∧ erasure[j.val]? = some flag ∧
    let ΓF := withTypes Γ b roles b.formers
    let ΓR := withTypes Γ b roles b.entries
    let mot := Expr.fvar motiveDepth motiveType
    IndexedConstructor ann ΓF ΓR b m m.ctors[j] params (params ++ mot :: minors) mot minor blockLevel flag

theorem IndexedMember.frame {roles ann Γ b m} (h : IndexedMember roles ann Γ b m) :
    Nonempty (IndexedFrame roles ann Γ b m) := by
  obtain ⟨result,l,ps,is,pds,ids,minors,d,e,t,r,mt,erasure,former,elim,nm,ne,ctors,rec⟩ := h.shape
  refine ⟨⟨ps,is,pds,ids,minors,d,e,mt,t,r,result,l,erasure,former,elim,nm,rec,?_⟩⟩
  intro j
  have ml : j.val < minors.length := by rw [nm]; exact j.isLt
  have el : j.val < erasure.length := by rw [ne]; exact j.isLt
  exact ⟨minors[j.val],erasure[j.val],List.getElem?_eq_getElem ml,List.getElem?_eq_getElem el,
    ctors j m.ctors[j] _ _ (List.getElem?_eq_getElem j.isLt) (List.getElem?_eq_getElem ml) (List.getElem?_eq_getElem el)⟩

def IndexedFrame.shape {roles ann Γ b m} (o : IndexedFrame roles ann Γ b m) (n : Names) : ConLeche.BlockShape :=
  singleBlock b m n (preparedFormer b n m.former.type (o.params ++ o.indices) o.result) (preparedLevel b n o.result)

theorem IndexedFrame.ctorAt {roles ann Γ b m} (o : IndexedFrame roles ann Γ b m) (n : Names)
    (j : Fin m.ctors.length) :
    blkCtor (o.shape n) 0 j = (m.ctors[j].toConstant.translate n (familyFormals b.numUniverses),m.ctors[j].numFields) := by
  simp [IndexedFrame.shape,singleBlock,blkCtor,blkMem,List.getD_eq_getElem?_getD,List.getElem?_map,
    List.getElem?_eq_getElem j.isLt]

theorem IndexedFrame.replay {roles ann Γ b m} (o : IndexedFrame roles ann Γ b m) (family : IndexedMember roles ann Γ b m)
    (fixed : withColumns Γ b roles = Γ) (closed : Closed b.numUniverses m.former.type)
    {V : Type _} [ConLeche.SetTheory V] {n E} (model : EnvModel V E)
    (ag : CoreSoundness.Agreements Γ.1 Γ.2 n E) (owners : OwnersTyped Γ)
    (scope : Locality.Closed Γ.1 Γ.2 (fun i => (E.find? (n.constant i)).isSome = true))
    (fresh : ∀ e ∈ b.entries, E.find? (n.constant e.constant.index) = none)
    (ordinary : ∀ e ∈ b.entries, roles b e.position = none) :
    Opens ann Γ false 0 o.shifted (o.params ++ o.indices) (o.paramDomains ++ o.indexDomains) o.terminal ∧
    Reduces Γ o.terminal (.sort o.result) ∧
    ∃ grade : Level, ∀ a ∈ o.indexDomains, ∃ l, HasSort Γ a l ∧
      ∀ n φ, (level n l).eval φ ≤ (level n grade).eval φ := by
  obtain ⟨opening,sort,typing⟩ := replayFormerOpening fixed closed family.formed model ag owners scope fresh ordinary
    o.former.shift o.former.telescope o.former.resultSort
  refine ⟨opening,sort,combineDomainBounds ?_⟩
  intro a mem
  obtain ⟨u,h⟩ := o.former.indexDomainSorts a mem
  exact ⟨u,typing a (List.mem_append_right _ mem) u h⟩

theorem IndexedFrame.bound {roles ann Γ b m} (o : IndexedFrame roles ann Γ b m)
    (family : IndexedMember roles ann Γ b m) (closed : Closed b.numUniverses m.former.type)
    (opening : Opens ann Γ false 0 o.shifted (o.params ++ o.indices) (o.paramDomains ++ o.indexDomains) o.terminal)
    (ending : Reduces Γ o.terminal (.sort o.result))
    {grade : Level} (bounds : ∀ a ∈ o.indexDomains, ∃ l, HasSort Γ a l ∧
      ∀ n φ, (level n l).eval φ ≤ (level n grade).eval φ)
    (n : Names) {V : Type _} [ConLeche.SetTheory V] {E : ConLeche.Env} (model : EnvModel V E)
    (ag : CoreSoundness.Agreements Γ.1 Γ.2 n E) :
    let d := BlockData.ofRun model.M (o.shape n) [[preparedLevel b n grade]]
    ∀ φ ps, FitsS (d.params φ) ps → ∀ c, c < d.k → TeleIn (d.u c φ) (d.ids c φ ps) := by
  have arity : (o.params ++ o.indices).length = b.numParams + m.numIndices := by
    rw [List.length_append,o.former.paramCount,o.former.indexCount]
  apply indexedDatumBounds arity family.formed closed o.former.shift opening ending _ n model ag
  rwa [← o.former.paramCount,← o.former.paramDomainCount,List.drop_append_length]

end VLean.Core.Families
