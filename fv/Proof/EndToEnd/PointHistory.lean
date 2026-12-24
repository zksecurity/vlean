import Proof.EndToEnd.TargetFields
import Proof.EndToEnd.ModelTransfer
import Proof.K.Point.Term

/-! Extend an admitted prefix by the theorem from AIR 203. The term
admission proof supplies the model once the prefix and all records of
the claimed dependency context have been identified. -/

set_option autoImplicit false
namespace VLean.EndToEnd
open Core.Admission Core.Families TermAdmission Swirl K.Point

theorem TargetColumns.admits {key : OracleCircuit} {params : Array F}
    {pvs : List (Array F)} {traces : List (Option Trace)} {r : Frame} {events : List Event}
    {d : Reading} {Γ : Context} {c : Claim} {log : J0.Log} {entry : K.Entry}
    {prior : List Declaration}
    (target : TargetColumns log c entry r)
    (providers : TheoremAdmissionProviders key params pvs traces r events)
    (descent : K.Ranks.TheoremAdmissionRankDescent r)
    (stores : TheoremAdmissionStoreRows r traces) (read : ReadsSort d traces)
    (ih : Below key params pvs traces events d Γ (K.Ranks.parentRank r).val)
    (previous : Admits prior Γ)
    (fresh : Fresh Γ (d.slot (cell r.cur 30)))
    (name : ∀ prev ∈ prior, ∀ old ∈ prev.constants, c.target.name ≠ old.2)
    (typeClosed : Closed (cell r.cur 32).val (d.expr (cell r.cur 33)))
    (proofClosed : Closed (cell r.cur 32).val (d.expr (cell r.cur 34))) :
    Admits (.point (d.theoremDecl r c.target.name) :: prior)
      (publishPoint Γ (d.theoremDecl r c.target.name)) := by
  refine .point previous ?_ (providers.pointStep descent stores read ih fresh ?_ typeClosed proofClosed)
  · intro pair mem
    obtain rfl := List.mem_singleton.mp mem
    exact name
  · intro protectedName
    exact (target.fields.1 protectedName).elim

open CoreSoundness PublicRename

/-- Only references in the theorem type need to be resolved by this
translation. The same name map will also apply to the dependencies. -/
def consumerNames (history : List Declaration) (names : ConLeche.Name → ConLeche.Name) :
    Names :=
  { inputNames history with constant := names ∘ (inputNames history).constant }

/-- The selected statement may already have been published by an earlier
batch, with a different proof and an internal name. -/
theorem matchPublishedTheorem {c : Claim} {history : List Declaration}
    {point : Core.Admission.Point} {body : VLean.Expr} {names : ConLeche.Name → ConLeche.Name}
    (mem : Declaration.point point ∈ history) (isThm : point.value = .theoremDecl body)
    (label : names point.name = c.target.name) (distinct : c.target.levelParams.Nodup)
    (count : point.universes = c.target.levelParams.length)
    (closed : Closed point.universes point.type)
    (translated : term (declarationNames (consumerNames history names)
      c.target.levelParams) id point.type = c.target.type) :
    ∃ src ∈ ConLeche.constantsOf (translate history),
      ConstantMatch names src (.thmInfo c.target) := by
  let arity := point.universes
  let ty := point.type
  let n := inputNames history
  let m := consumerNames history names
  let src := inputValue n point.name arity ty
  have align : (universeNames arity).length = c.target.levelParams.length :=
    (universeNames_length _).trans count
  refine ⟨.thmInfo src, ?_, ?_⟩
  · apply List.mem_flatMap.mpr
    refine ⟨inputPoint n point, ?_, ?_⟩
    · exact List.mem_map.mpr ⟨.point point, List.mem_reverse.mpr mem, rfl⟩
    rw [inputPoint, isThm]
    exact List.mem_singleton.mpr rfl
  · refine ⟨termLevelsDefined n (universeNames arity) ty ?_, universeNames_nodup _,
      distinct, align, ?_⟩
    · rw [universeNames_length]
      exact closed.2.2
    have references : References (fun _ => True) ty := by
      generalize ty = x
      induction x <;> simp_all only [References, and_true]
    have eq := renameTranslatedTerm
      (a := declarationNames n (universeNames arity)) (b := declarationNames m c.target.levelParams)
      (f := names) (fun _ _ => rfl) (renameLevelParamAt n m arity _ count.symm) id references
    change ConLeche.ConstantInfo.thmInfo
      ⟨names point.name, (universeNames arity).map (renameParams (universeNames arity)
        c.target.levelParams), renameExpr names (renameParams (universeNames arity)
        c.target.levelParams) (term (declarationNames n (universeNames arity)) id ty)⟩ =
      .thmInfo c.target
    rw [label, renameParams_map (universeNames_nodup _) align, eq, translated]

theorem TargetColumns.matchTarget {c : Claim} {log : J0.Log} {entry : K.Entry}
    {r : Frame} {d : Reading} {prior : List Declaration} {names : ConLeche.Name → ConLeche.Name}
    (target : TargetColumns log c entry r) (fixed : names c.target.name = c.target.name)
    (closed : Closed (cell r.cur 32).val (d.expr (cell r.cur 33)))
    (translated :
      term (declarationNames (consumerNames (.point (d.theoremDecl r c.target.name) :: prior)
        names) c.target.levelParams) id (d.expr (cell r.cur 33)) = c.target.type) :
    ∃ src ∈ ConLeche.constantsOf (translate (.point (d.theoremDecl r c.target.name) :: prior)),
      ConstantMatch names src (.thmInfo c.target) := by
  exact matchPublishedTheorem (point := d.theoremDecl r c.target.name)
    List.mem_cons_self (body := d.expr (cell r.cur 34)) rfl fixed target.fields.2.1
    target.fields.2.2 closed translated

/-- Slot numbers in separate batches need not agree. The translation
uses one numbering for this history and a single name map for all
consumer constants, including the target. -/
theorem TargetColumns.matched {key : OracleCircuit} {params : Array F}
    {pvs : List (Array F)} {traces : List (Option Trace)} {r : Frame} {events : List Event}
    {d : Reading} {Γ : Context} {c : Claim} {log : J0.Log} {entry : K.Entry}
    {prior : List Declaration} {names : ConLeche.Name → ConLeche.Name}
    (target : TargetColumns log c entry r)
    (providers : TheoremAdmissionProviders key params pvs traces r events)
    (descent : K.Ranks.TheoremAdmissionRankDescent r)
    (stores : TheoremAdmissionStoreRows r traces) (read : ReadsSort d traces)
    (ih : Below key params pvs traces events d Γ (K.Ranks.parentRank r).val)
    (previous : Admits prior Γ) (standard : StandardAxiomsOnly prior)
    (fresh : Fresh Γ (d.slot (cell r.cur 30)))
    (name : ∀ prev ∈ prior, ∀ old ∈ prev.constants, c.target.name ≠ old.2)
    (typeClosed : Closed (cell r.cur 32).val (d.expr (cell r.cur 33)))
    (proofClosed : Closed (cell r.cur 32).val (d.expr (cell r.cur 34)))
    (fixed : names c.target.name = c.target.name)
    (translated :
      term (declarationNames (consumerNames (.point (d.theoremDecl r c.target.name) :: prior)
        names) c.target.levelParams) id (d.expr (cell r.cur 33)) = c.target.type)
    (context : ∀ k ∈ ConLeche.constantsOf c.context,
      ∃ source ∈ ConLeche.constantsOf (translate (.point (d.theoremDecl r c.target.name) :: prior)),
        ConstantMatch names source k) :
    MatchedAdmittedClaim names c := by
  have reached := target.admits providers descent stores read ih previous fresh name typeClosed proofClosed
  refine ⟨_, ⟨_, reached⟩, standard_theorem standard d r c.target.name, ?_⟩
  intro k hk
  rcases List.mem_cons.mp hk with rfl | member
  · exact target.matchTarget fixed typeClosed translated
  · exact context k member

end VLean.EndToEnd
