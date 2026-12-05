import Proof.Families.MutualOpening
import Proof.Families.RecursiveCrest

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem

private theorem mutualTargetDomsReplace {f : ConLeche.Name → List ConLeche.Level → Option ConLeche.Expr}
    {p : Nat} {xs ds : List ConLeche.Expr} {e : ConLeche.Expr}
    (images : ∀ c us h, f c us = some h → h.looseBVarsBounded 0 = true)
    (later : ∀ x ∈ xs, ∃ d ty, p ≤ d ∧ x = .fvar d ty)
    (raw : ConLeche.targetPiDomsWith xs e = some ds) :
    ConLeche.targetPiDomsWith xs (e.replaceApps f 0 p) = some (ds.map (·.replaceApps f 0 p)) := by
  induction xs generalizing ds e with
  | nil =>
    change some [] = some ds at raw
    obtain rfl := Option.some.inj raw
    rfl
  | cons x xs ih =>
    cases e <;> try contradiction
    case forallE a body =>
      obtain ⟨d,ty,lt,rfl⟩ := later x List.mem_cons_self
      obtain ⟨ds',op,rfl⟩ := Option.map_eq_some_iff.mp raw
      simp only [ConLeche.Expr.replaceApps,ConLeche.targetPiDomsWith,List.map_cons]
      rw [← ConLeche.Expr.replaceApps_instantiate1_fvar images (by omega),ih
        (fun x mem => later x (List.mem_cons_of_mem _ mem)) op]
      rfl

private theorem mutualClearDomainsBeforeOpen {names : List ConLeche.Name}
    {xs ds raw : List ConLeche.Expr} {e tail : ConLeche.Expr}
    (locals : ∀ x ∈ xs, ∃ d a, x = .fvar d a)
    (openDoms : ConLeche.targetPiDomsWith xs e = some ds)
    (strip : e.stripPis xs.length = some (raw,tail))
    (clear : ∀ A ∈ ds, A.nestOcc names 0 0 = false) :
    ∀ A ∈ raw, A.nestOcc names 0 0 = false := by
  induction xs generalizing e ds raw tail with
  | nil =>
    obtain ⟨rfl,_⟩ := Prod.mk.inj (Option.some.inj strip)
    simp
  | cons x xs ih =>
    obtain ⟨d,T,rfl⟩ := locals x List.mem_cons_self
    cases e <;> try contradiction
    case forallE a body =>
      obtain ⟨ds',op,rfl⟩ := Option.map_eq_some_iff.mp openDoms
      obtain ⟨⟨raw',last⟩,rawStrip,next⟩ := Option.map_eq_some_iff.mp strip
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj next
      obtain ⟨after,openedStrip,atBinder⟩ :=
        ConLeche.stripPis_instantiate1_full (v := .fvar d T) xs.length 0 rawStrip
      have found := ih (fun x mem => locals x (List.mem_cons_of_mem _ mem)) op openedStrip
        (fun x mem => clear _ (List.mem_cons_of_mem _ mem))
      intro A mem
      rcases List.mem_cons.mp mem with rfl | inRaw
      · exact clear _ List.mem_cons_self
      · obtain ⟨j,hj⟩ := List.getElem?_of_mem inRaw
        have hmem := List.mem_of_getElem? (atBinder j A hj)
        have no := found _ hmem
        cases yes : A.nestOcc names 0 0 with
        | false => rfl
        | true =>
          rw [nestOcc_instantiate1_mono (v := .fvar d T) A (0+j) yes] at no
          contradiction

/-- With distinct former indices, member `i` is the first match for its own
former name, so its canonical hole sits at offset `i`. -/
theorem formerPosition {b : Block} {i : Nat} {member : Member} {n : Names}
    (memberAt : b.members[i]? = some member) (inj : Function.Injective n.constant)
    (distinct : (b.members.map (·.former.index)).Nodup) :
    (blockFormerNames b n).findIdx? (· == n.constant member.former.index) = some i := by
  have nd : (blockFormerNames b n).Nodup := by
    have := List.Pairwise.map (S := (· ≠ ·)) n.constant (fun _ _ ne eq => ne (inj eq)) distinct
    rw [List.map_map] at this
    exact this
  have lt : i < b.members.length := (List.getElem?_eq_some_iff.mp memberAt).1
  have len : (blockFormerNames b n).length = b.members.length := by simp [blockFormerNames]
  have at_i : (blockFormerNames b n)[i]'(len ▸ lt) = n.constant member.former.index := by
    have e := (List.getElem?_eq_some_iff.mp memberAt).2
    simp [blockFormerNames,e]
  rw [List.findIdx?_eq_some_iff_getElem]
  refine ⟨len ▸ lt,by simp [at_i],fun j hj => ?_⟩
  intro same
  have eq : (blockFormerNames b n)[j] = (blockFormerNames b n)[i]'(len ▸ lt) := by
    rw [at_i]; exact beq_iff_eq.mp same
  exact Nat.ne_of_lt hj ((List.Nodup.getElem_inj nd).mp eq)

theorem MutualOpening.canonical {b : Block} {L : MutualLayout} {i : Nat} {member : Member} {c : Constructor}
    {cl : MutualConstructorLayout} {G : Context} {n : Names} (o : MutualOpening b L i member c cl G n)
    (inj : Function.Injective n.constant) (distinct : (b.members.map (·.former.index)).Nodup)
    (np : L.params.length = b.numParams) :
    let T := (c.toConstant.translate n (familyFormals b.numUniverses)).type
    let lps := (familyFormals b.numUniverses).map ConLeche.Level.param
    let names := blockFormerNames b n
    ∃ crest ds,
      ConLeche.nestCanonCrest names lps b.numParams T = some crest ∧
      crest.stripPis c.numFields =
        some (ds,ConLeche.Expr.mkAppN (.fvar (b.numParams+i) (.sort .zero)) o.resultIndices) ∧
      crest.nestOcc names 0 0 = false := by
  intro T lps names
  let params := L.params
  let k := params.length
  let ns := declarationNames n b.recFormals
  let tr := fun e => (term ns o.depths e).eraseFVarTys
  let f := ConLeche.nestCanonSub names lps k
  let out := o.openedType.replaceApps f 0 k
  have stored : ConLeche.nestCanonCrest names lps k T = some out := by
    unfold ConLeche.nestCanonCrest
    rw [o.opens]
    rfl
  have hole : f (n.constant member.former.index) lps = some (.fvar (k+i) (.sort .zero)) := by
    change ConLeche.nestCanonSub names lps k (n.constant member.former.index) lps = _
    have pos := formerPosition o.memberAt inj distinct
    simp only [ConLeche.nestCanonSub,beq_self_eq_true,ite_true]
    change (List.findIdx? (· == n.constant member.former.index) (blockFormerNames b n)).map _ = _
    rw [pos]
    rfl
  have hits : (ConLeche.Expr.mkAppN (.const (n.constant member.former.index) lps) (ConLeche.nestPhs k)).phApp? 0 k =
      some (n.constant member.former.index,lps) := by
    apply phApp?_mkAppN_params k _ (nestPhs_length _)
    intro i x hx
    have hi := (List.getElem?_eq_some_iff.mp hx).1
    rw [nestPhs_length] at hi
    exact ⟨_,by simpa using Option.some.inj (hx.symm.trans (nestPhs_getElem? hi))⟩
  have unchanged : o.resultIndices.map (·.replaceApps f 0 k) = o.resultIndices := by
    apply List.map_eq_iff.mpr
    intro i
    cases hi : o.resultIndices[i]? with
    | none => rfl
    | some a =>
      simp only [Option.map_some,Option.some.injEq]
      exact (plainDomainUnchanged lps k a (o.clearIndices _ (List.mem_of_getElem? hi))).symm
  have st := replaceRawFields (f := f) (p := k) o.head
  change out.stripPis c.numFields =
    some (o.openedFields.map (·.replaceApps f 0 k),
      (ConLeche.Expr.mkAppN (.const (n.constant member.former.index) lps)
        (ConLeche.nestPhs k ++ o.resultIndices)).replaceApps f 0 k) at st
  rw [ConLeche.Expr.replaceApps_mkAppN_hit hole hits,unchanged] at st
  obtain ⟨xs,read⟩ := o.frame
  change (∀ i x, (params ++ cl.fields)[i]? = some x → tr x = .fvar i (.sort .zero)) at xs
  change ConLeche.targetPiDomsWith (cl.fields.map tr) o.openedType = some (cl.domains.map tr) at read
  have pars : params.map tr = ConLeche.nestPhs k := by
    apply List.ext_getElem
    · simp [k,ConLeche.nestPhs]
    · intro i hi _
      have bound : i < params.length := by simpa using hi
      simp only [List.getElem_map,ConLeche.nestPhs,List.getElem_range]
      exact xs i _ (by rw [List.getElem?_append_left bound,List.getElem?_eq_getElem bound])
  have later : ∀ x ∈ cl.fields.map tr, ∃ d ty, k ≤ d ∧ x = .fvar d ty := by
    intro x h
    obtain ⟨y,mem,rfl⟩ := List.mem_map.mp h
    obtain ⟨i,get⟩ := List.getElem?_of_mem mem
    exact ⟨_,_,Nat.le_add_right _ _,xs (params.length+i) y (by
      rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]; exact get)⟩
  have reading := mutualTargetDomsReplace (f := f) (p := k) (fun c us e h => by
    obtain ⟨_,_,_,_,rfl⟩ := ConLeche.nestCanonSub_some h
    rfl) later read
  have cleared : ∀ A ∈ (cl.domains.map tr).map (·.replaceApps f 0 k),
      A.nestOcc names 0 0 = false := by
    intro A mem
    obtain ⟨a,ma,rfl⟩ := List.mem_map.mp mem
    obtain ⟨x,mx,rfl⟩ := List.mem_map.mp ma
    have good := Uniform.crestClear (o.uniform x mx) ns o.depths inj pars
    dsimp only at good
    rw [selectedFormals b n,memberNames_blockHeads] at good
    exact good
  have fieldsClear := mutualClearDomainsBeforeOpen (fun x h => by
    obtain ⟨d,ty,_,eq⟩ := later x h
    exact ⟨d,ty,eq⟩) reading (by rw [List.length_map,o.fieldCount]; exact st) cleared
  have count : k = b.numParams := np
  refine ⟨out,o.openedFields.map (·.replaceApps f 0 k),?_,?_,clearPis st fieldsClear (clearSpine _ _ (by simp [ConLeche.Expr.nestOcc]) o.clearIndices)⟩
  · rw [← count]; exact stored
  · rw [← count]; exact st

end VLean.Core.Families
