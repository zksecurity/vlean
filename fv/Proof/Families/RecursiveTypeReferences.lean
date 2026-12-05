import Proof.Families.RecursiveShape
import Proof.Families.RecursiveCallReadout
import Proof.Families.GeneratedScope
import Proof.Families.StageReplays

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model

private theorem appsArgsKept {K : Nat → Prop} :
    ∀ (as : List Expr) (f : Expr), Locality.Kept K (apps f as) → Locality.Kept K f ∧ ∀ a ∈ as, Locality.Kept K a := by
  intro as
  induction as with
  | nil => exact fun _ h => ⟨h,by simp⟩
  | cons a as ih =>
    intro f keep
    obtain ⟨⟨hf,ha⟩,rest⟩ := ih (.app f a) keep
    exact ⟨hf,fun y mem => (List.mem_cons.mp mem).elim (fun eq => eq ▸ ha) (rest y)⟩

private theorem reducesKept {Γ : Context} {K : Nat → Prop} (cl : Locality.Closed Γ.1 Γ.2 K) {a b : Expr}
    (red : Reduces Γ a b) (keep : Locality.Kept K a) : Locality.Kept K b := by
  rcases red with rfl | red
  · exact keep
  · exact (Locality.replayFull true cl (A := K) (fun _ => id) red keep).1

/-- Every generated recursive hypothesis reads only kept constants, given
kept fields, motive and the walked field domain. The recursor head of the
paired call is never inspected. -/
theorem RecursiveCallInfo.hypothesisKept {ann Γ b member params depth motive recApplied K}
    (info : RecursiveCallInfo ann Γ b member params depth motive recApplied)
    (cl : Locality.Closed Γ.1 Γ.2 K) (domain : Locality.Kept K info.domain)
    (field : Locality.Kept K info.field) (mot : Locality.Kept K motive) :
    Locality.Kept K info.hypothesis := by
  obtain ⟨args,_,cursor⟩ := info.view.opens.references cl domain (by simp)
  have terminal := reducesKept cl info.view.reduces cursor
  rw [info.target] at terminal
  have indices := fun a (ha : a ∈ info.indices) =>
    (appsArgsKept _ _ terminal).2 a (List.mem_append_right _ ha)
  change Locality.Kept K info.hypothesisType
  exact closePiKept info.hypothesisShape ⟨appsKept mot indices,appsKept field args⟩ args

theorem RecursiveFrame.typeReferences {roles ann Γ b m K} (o : RecursiveFrame roles ann Γ b m)
    (former : Locality.Kept K m.former.type) (hasFormer : K m.former.index)
    (hasCtor : ∀ c ∈ m.ctors, Locality.Kept K c.type ∧ K c.index)
    (_ : Locality.Closed Γ.1 Γ.2 K)
    (stageF : let G := withTypes Γ b roles b.formers; Locality.Closed G.1 G.2 K) :
    Locality.Kept K m.recursor.type := by
  have binds := (o.former.telescope.references stageF (Locality.plainKept o.former.shift former) (by simp)).1
  have params x (hx : x ∈ o.params) := binds x (List.mem_append_left _ hx)
  have indices x (hx : x ∈ o.indices) := binds x (List.mem_append_right _ hx)
  have major : Locality.Kept K o.majorType := appsKept hasFormer binds
  have mot : Locality.Kept K o.motive := by
    change Locality.Kept K o.motiveType
    have body : Locality.Kept K (.pi o.majorType (.sort (if b.large then .param 0 else .zero))) := ⟨major,trivial⟩
    exact closePiKept o.recursor.motiveShape body indices
  have minors (x) (hx : x ∈ o.minors) : Locality.Kept K x := by
    obtain ⟨j,hj⟩ := List.getElem?_of_mem hx
    have bound : j < m.ctors.length := by rw [← o.minorCount]; exact (List.getElem?_eq_some_iff.mp hj).1
    let k : Fin m.ctors.length := ⟨j,bound⟩
    obtain ⟨minor,flag,hit,_,recursive,_,cert⟩ := o.constructors k
    obtain rfl : x = minor := Option.some.inj (hj.symm.trans hit)
    let c := m.ctors[k]
    have prev := hasCtor c (List.getElem_mem k.isLt)
    obtain ⟨shifted,fields,pds,domains,resolved,hyps,calls,walked,recFields,depth,ty,sorts,
      opening,_,fold,_,mn,_⟩ := cert.shape
    obtain ⟨vars,doms,target⟩ := opening.telescope.references stageF (Locality.plainKept opening.shift prev.1)
      (by simpa only [List.take_append_length] using params)
    have reaches : ∀ a ∈ resolved, Locality.Kept K a := fun a ha =>
      (appsArgsKept _ _ target).2 a (List.mem_append_right _ ha)
    obtain ⟨infos,hypsEq,_,_,aligned⟩ := fold.callReadout
    have hypKept : ∀ h ∈ hyps, Locality.Kept K h := by
      rw [← hypsEq]
      intro h mem
      obtain ⟨info,inInfos,rfl⟩ := List.mem_map.mp mem
      obtain ⟨fieldAt,domainAt,_⟩ := aligned info inInfos
      exact info.hypothesisKept stageF
        (doms _ (List.mem_append_right _ (List.mem_of_getElem? domainAt)))
        (vars _ (List.mem_append_right _ (List.mem_of_getElem? fieldAt))) mot
    rw [mn.localExpr]
    change Locality.Kept K ty
    refine closePiKept mn.typeShape ⟨appsKept mot reaches,appsKept prev.2 vars⟩ ?_
    intro a ha
    rcases List.mem_append.mp ha with f | h
    · exact vars _ (List.mem_append_right _ f)
    · exact hypKept _ h
  apply closePiKept o.recursor.typeShape ⟨appsKept mot indices,major⟩
  intro x mem
  rcases List.mem_append.mp mem with prefixOrIndices | last
  · rcases List.mem_append.mp prefixOrIndices with prefixOnly | indexOnly
    · rcases List.mem_append.mp prefixOnly with param | rest
      · exact params x param
      · rcases List.mem_cons.mp rest with eq | minor
        · exact eq ▸ mot
        · exact minors x minor
    · exact indices x indexOnly
  · obtain rfl := List.mem_singleton.mp last; exact major

theorem RecursiveFrame.replayType {roles ann Γ b m} (o : RecursiveFrame roles ann Γ b m)
    (one : b.members = [m]) (fixed : withColumns Γ b roles = Γ)
    {V : Type _} [ConLeche.SetTheory V] {n E F} (model : EnvModel V F)
    (ag : CoreSoundness.Agreements Γ.1 Γ.2 n E) (owners : OwnersTyped Γ)
    (scope : Locality.Closed Γ.1 Γ.2 (fun i => (E.find? (n.constant i)).isSome = true))
    (preserve : ∀ k ci, E.find? k = some ci → F.find? k = some ci)
    (ordinary : ∀ e ∈ b.entries, roles b e.position = none)
    (recVacant : F.find? (n.constant m.recursor.index) = none)
    (ctors : let G := withTypes Γ b roles (b.formers ++ b.constructors); CoreSoundness.Agreements G.1 G.2 n F) :
    let G := withTypes Γ b roles (b.formers ++ b.constructors)
    ∃ u, Core.Check G.1 G.2 m.recursor.type (.sort u) :=
  replayRecursorTyping one fixed model ag owners scope preserve ordinary recVacant ctors
    o.typeReferences o.recursor.formed

end VLean.Core.Families
