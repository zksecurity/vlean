import Proof.EndToEnd.Selection.Batch
import Proof.EndToEnd.Selection.Ordinary
import Proof.EndToEnd.Selection.Quotient

/-! A local package request can name a block already admitted in another
batch. Locate its original admission, carry the support of the requested
terms to it and replay the block only when its slots are still fresh. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Selection
open Swirl Core Core.Families Core.Admission TermAdmission
open Core.Families.Nested (PublicBlock)
open K.History K.AxiomSets
open K.History.Reuse (Placed Presents)
open FamilySoundness.NestedPublicContextFold

variable {key : OracleCircuit} {params : Array F} {log : J0.Log} {ids : Assignment}
  {ds start kept : List Declaration} {Γ Δ : Context} {b src : Batch key params log}
  {p q : PublicBlock} {d : Declaration} {bound : List J0.Digest}

/-- The remaining replay obligation for a nested declaration at its original
admission. The source batch may have different local slot numbers. -/
def NestedReplay (key : OracleCircuit) (params : Array F) (log : J0.Log) (ids : Assignment)
    (bound : List J0.Digest) : Prop :=
  ∀ {ds Γ kept Δ p} {src : Batch key params log},
    Admitted ids log ds Γ → Selection ds kept Δ → Declaration.nested p ∈ ds →
    Introduced src ids ds kept (.nested p) → AtOrigin src ids bound Δ p →
    (∀ c ∈ p.constants, Fresh Δ c.index) → BlockTerms (HasType Δ) p →
    ∃ Θ, Selection ds (.nested p :: kept) Θ

theorem rules_of_presents (env : SelectionSetup key params log ids) (full : Admitted ids log ds Γ)
    (here : Presents q d) (mem : d ∈ ds) :
    ∃ t : Batch key params log, NestedRules t ids q := by
  have contributed := full.rules env.rules.retain d mem
  cases here with
  | nested => exact contributed
  | ordinary empty =>
    obtain ⟨B,aux⟩ := q
    change aux = [] at empty
    subst aux
    obtain ⟨t,rules⟩ := contributed
    exact ⟨t,rules.nested⟩

theorem replay_package (env : SelectionSetup key params log ids)
    (full : Admitted ids log ds Γ) (selected : Selection ds kept Δ)
    (logged : SetupLogged params log) (nest : NestedReplay key params log ids bound)
    (here : Presents q d) (mem : d ∈ ds)
    (from_ : Introduced src ids ds kept d) (past : AtOrigin src ids bound Δ q)
    (fresh : ∀ c ∈ q.constants, Fresh Δ c.index)
    (terms : BlockTerms (HasType Δ) q) :
    ∃ Θ, Selection ds (d :: kept) Θ := by
  cases here with
  | nested => exact nest full selected mem from_ past fresh terms
  | ordinary empty =>
    obtain ⟨B,aux⟩ := q
    change aux = [] at empty
    subst aux
    exact ⟨_, replay_ordinary env full selected logged mem from_ past
      (fun e he => fresh _ (List.mem_append_left _ (List.mem_map_of_mem he))) terms⟩

theorem family_rows (env : SelectionSetup key params log ids) (checks : SupportChecks key)
    (logged : SetupLogged params log) (signed : Union.EmptySigned params)
    (nest : NestedReplay key params log ids bound) : Rows b ids bound := by
  intro ds Γ start Θ full imports inputs before packages pending starting sources n _
    kept Δ inc selected past id k u ty v hv ax last tail route a r out eq sent source air under
  rcases List.mem_cons.mp air with quotient | family
  · exact quotient_step_of_history env full imports before packages inc selected past eq sent
      source quotient under
  have pkg := env.rules.packages
  have small := selected.projection.admitted full env.rules.retain selected.admitted
  obtain ⟨p,⟨c,hc,index⟩,declared⟩ := b.block_of_source ids env.layout env.setup pkg sent source family
  obtain ⟨left,rules⟩ := declared_rows env declared
  obtain ⟨_,stored⟩ := left.slots.stored hc
  have tag := (stored.count env.layout env.setup pkg.reuse).tag env.setup.good
  rw [index] at tag
  have rankBound := (K.Slot.owner_of_request b.evaluated env.layout.judgments.declarations.owner sent).rankBound
  obtain ⟨_,pub⟩ := b.slot_published env.layout env.setup pkg.nested.arities full imports
    before packages sent (.inr rankBound)
  obtain ⟨q,d,t,here,mem,right,x,hx,xslot⟩ :=
    (full.placements env.rules.retain).at_index (full.groupedAt env.setup.good tag ⟨_,_,_,pub⟩)
  obtain ⟨_,decl,_⟩ := right.slots.declares here (List.mem_singleton_self _) hx
  rw [← xslot]
  rcases right.fresh_or_covered env.layout env.setup pkg.reuse small
      (small.placements env.rules.retain) here with covered | fresh
  · exact ⟨kept,Δ,List.suffix_refl _,selected,_,_,0,(admits_inv selected.admitted).1 _ (covered decl).fact⟩
  have prior : Available b ids bound Δ last.val := eq.symm ▸ past
  have paid : Within b ids bound c.index := by
    obtain ⟨_, replay⟩ := env.setup.replay
    rw [index,show (b.localReader ids).slot id = ids.slot (route.entry params r).address from
      congrArg ids.slot (source.address b.evaluated replay)]
    exact Source.within_of_active b ids env.setup checks.sources source.member source.active
      (Source.local_air source.listed) under
  have terms := declared_terms env checks logged signed declared prior ⟨c,hc,paid⟩
  obtain ⟨_,rules'⟩ := rules_of_presents env full here mem
  have supported := terms.transfer env left rules right rules' ⟨c,hc,x,hx,index.trans xslot.symm⟩
  obtain ⟨src,origin,prev⟩ := sources.extend starting selected.admitted inc d mem
  have ready : AtOrigin src ids bound Δ q := by
    intro rank declared'
    rcases prev with rfl | earlier
    · rw [declared'.rank_unique env.layout env.setup pkg sent ⟨x,hx,xslot⟩]
      exact prior
    exact fun _ _ within => earlier.all env.layout within
  obtain ⟨Ω,added⟩ := replay_package env full selected logged nest here mem origin ready fresh supported
  obtain ⟨_,published,_⟩ := right.slots.declares here (show d ∈ d :: kept from List.mem_cons_self) hx
  exact ⟨d :: kept,Ω,List.suffix_cons _ _,added,_,_,0,(admits_inv added.admitted).1 _ published.fact⟩

end VLean.EndToEnd.Selection

#print axioms VLean.EndToEnd.Selection.family_rows
