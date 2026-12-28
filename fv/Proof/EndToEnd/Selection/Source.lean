import Proof.EndToEnd.Selection.Rank

/-! Classify the demand at a slot's final rank. The bound is the one
opened by the consumer. Imports take their declarations from earlier
scheduled batches, while local rows use their own committed sets. -/
set_option autoImplicit false
namespace VLean.EndToEnd.Selection
open Swirl Core.Admission TermAdmission
open Core.Families (Context)
open K.History K.AxiomSets
open K.ExportCore (Route ActiveRow)

structure Checks (key : OracleCircuit) : Prop where
  sets : K.AxiomSets.Checks key
  sources : Source.checkInventory key = true
  scope : Prior.checkImportScope key = true

variable {key : OracleCircuit} {params : Array F} {log : J0.Log} {ids : Assignment}
  {ds start kept more : List Declaration} {Δ Θ : Context} {b : Batch key params log}
  {n : Nat} {bound : List J0.Digest}

/-- An expression fact does not declare a slot. Its information digest
cannot open as the type of a declaration. -/
def Selected (ids : Assignment) (log : J0.Log) (bound : List J0.Digest)
    (Δ : Context) (e : K.Entry) : Prop :=
  Source.Under log bound e.axiomSet → ∀ {u t}, K.Slot.TypeOpening log e.info u t →
    HasType Δ (ids.slot e.address)

theorem Selected.extend {e : K.Entry} (h : Selected ids log bound Δ e) (small : Admits kept Δ)
    (larger : Admits more Θ) (inc : List.IsSuffix kept more) : Selected ids log bound Θ e :=
  fun under _ _ opened => typed_extend small larger inc (h under opened)

theorem within_at (env : SelectionSetup key params log ids) {id k u ty v hv ax last : F}
    {tail : List F}
    (record : ((7, id :: k :: u :: ty :: v :: hv :: ax :: last :: tail), (1 : F)) ∈ b.events)
    (within : Within b ids bound ((b.localReader ids).slot id)) :
    Union.OpensBelow b.events log ax bound := by
  obtain ⟨j,_,_,⟨_,_,_,_,_,_,sent⟩,eq,below⟩ := within
  have checks := env.rules.packages
  have injective := b.local_injective ids env.layout env.setup checks.nested.identity
    (b.familyIds env.layout env.setup checks.nested.identity.names checks.interfaces)
  cases injective eq
  obtain ⟨_, balance, ext⟩ := b.evaluated.balance
  have same := K.Stores.lookup_agree b.evaluated.decoded b.evaluated.stores
    b.evaluated.evaluation balance ext (by decide) record sent
  simp only [List.cons.injEq] at same
  rwa [same.2.2.2.2.2.1]

def LocalStep (b : Batch key params log) (ids : Assignment) (bound : List J0.Digest)
    (ds start : List Declaration) (n : Nat) (accept : Nat → Prop) : Prop :=
  ∀ {kept Δ}, List.IsSuffix start kept → Selection ds kept Δ → Available b ids bound Δ n →
    ∀ {id k u ty v hv ax last : F} {tail : List F} {route : Route} {a : Air} {r : Frame}
      {out : List Event}, last.val = n →
      ((7, id :: k :: u :: ty :: v :: hv :: ax :: last :: tail), (1 : F)) ∈ b.events →
      K.Slot.SourceRow key params b.events 26 id [last] route a r out →
      accept route.air → Source.Under log bound (route.entry params r).axiomSet →
      ∃ more Θ, List.IsSuffix kept more ∧ Selection ds more Θ ∧ HasType Θ ((b.localReader ids).slot id)

theorem step_of_rows (env : SelectionSetup key params log ids) (checks : Checks key)
    (first : Selection ds start Θ) (imports : K.ImportsBacked log (Selected ids log bound Θ) b.events)
    (points : LocalStep b ids bound ds start n (· ∈ [201,202,203,204]))
    (packages : LocalStep b ids bound ds start n (· ∈ [211,212,213,214,242])) :
    Step b ids bound ds start n := by
  rintro kept Δ inc selected past id ⟨within,k,u,ty,v,hv,ax,last,tail,eq,sent⟩
  have inv := env.layout.judgments.declarations
  have owner := K.Slot.owner_of_request b.evaluated inv.owner sent
  obtain ⟨_,replay⟩ := env.setup.replay
  obtain ⟨route, a, r, out, addr, _, origin⟩ := owner.source b.evaluated inv.sources
    replay b.logged env.setup.good imports
  have below := within_at env sent within
  have under {bus rest} (source : K.Slot.SourceRow key params b.events bus id rest route a r out) :
      Source.Under log bound (route.entry params r).axiomSet := by
    obtain ⟨_,_,read⟩ := Source.reads_of_source b.evaluated checks.sources source sent
    exact (Source.below_iff b.evaluated checks.sets read).mp below
  rcases origin with ⟨_,src,valid⟩ | ⟨_,src⟩
  · have opened := src.import_opening b.evaluated env.layout.importKinds
      env.rules.packages.nested.arities inv.interfaces inv.quotients replay b.logged
      (K.Slot.RecChain.recChain b.evaluated inv.chains b.logged) sent
    refine ⟨_,_,List.suffix_refl _,selected,?_⟩
    change HasType Δ (ids.slot (K.Address.read b.w.traces id))
    rw [addr]
    exact valid.extend first.admitted selected.admitted inc (under src) opened
  · have all : (K.Slot.sources 26).all (fun s => decide
        (s.air ∈ [201,202,203,204] ∨ s.air ∈ [211,212,213,214,242])) = true := by decide
    rcases of_decide_eq_true (List.all_eq_true.mp all route src.listed) with single | group
    · exact points inc selected past eq sent src single (under src)
    · exact packages inc selected past eq sent src group (under src)

end VLean.EndToEnd.Selection
