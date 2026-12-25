import Proof.EndToEnd.Selection.Inputs

/-! A declaration is replayed with the particular proof of the selected
row. The slot may already have another proof in the full history. At the
row's rank we only need the intersection of its earlier references and
the slots supported by the selected axiom set. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Selection
open Swirl Core.Admission TermAdmission
open Core.Families (Context)
open CoreSoundness.Locality (Kept)
open K.History K.AxiomSets

variable {key : OracleCircuit} {params : Array F} {log : J0.Log} {ids : Assignment}
  {ds start kept : List Declaration} {Γ Δ : Context} {b : Batch key params log} {claim : Claim}
  {n : Nat} {bound : List J0.Digest}

theorem meet {P Q R : Nat → Prop} (h : ∀ i, P i → Q i → R i)
    {e : VLean.Expr} (typed : References P e) (kept : Kept Q e) : Kept R e := by
  induction e <;> simp only [References,Kept] at *
  all_goals grind

theorem widen {small : List J0.Digest} (sub : small ⊆ bound) (i : Nat)
    (under : Within b ids small i) : Within b ids bound i := by
  obtain ⟨id, kind, ax, row, eq, below⟩ := under
  exact ⟨id, kind, ax, row, eq, Expression.below_mono below sub⟩

theorem mono_blocks {m : Nat} (big : b.Blocks ids Γ m) (le : n ≤ m) : b.Blocks ids Γ n := by
  intro target eq id arity ty rank kind value hasValue ax last tail route a r out
    selected unit read nz below
  exact big eq selected unit read nz (below.trans_le le)

theorem point_step (env : SelectionSetup key params log ids) (checks : Checks key)
    (full : Admitted ids log ds Γ) (imports : Supplies ids log ds b.events)
    (before : b.Earlier ids ds (2^28)) (packages : b.Members ids ds (2^28))
    (pending : ∃ arity, b.Pending ids Γ arity)
    (logged : K.AxiomSets.SetupLogged params log) (signed : Union.EmptySigned params)
    (allowed : ∀ a ∈ bound, K.AxiomSets.Permitted log claim a)
    (inputs : Inputs ids log ds start b.events) :
    LocalStep b ids bound ds start n (· ∈ [201,202,203,204]) := by
  intro kept Δ inc selected past id k u ty v hv ax last tail route a r out eq sent src single under
  have rankBound := (K.Slot.owner_of_request b.evaluated env.layout.judgments.declarations.owner sent).rankBound
  obtain ⟨rank,_,_⟩ := K.Point.point_type_rank env.layout.points b.evaluated env.layout.stages
    sent (.atSlot rfl) src single
  let name := ids.name (ids.slot (route.entry params r).address)
  let q := (b.reading ids).point route.air r name
  have binding : K.Point.Binding log (K.Judgment.references log ids.slot) (route.entry params r).address q :=
    K.Point.binding_of_row env.layout.points b.evaluated env.layout.terms env.layout.addresses
      b.logged (b.store ids env.layout env.setup) src.member src.active single name
  have label : ids.name q.index = q.name := by
    rw [binding.index]
    exact ((b.reading ids).point_name route.air r name).symm
  obtain ⟨_,replay⟩ := env.setup.replay
  have atSlot : q.index = (b.localReader ids).slot id :=
    binding.index.trans (congrArg ids.slot (src.address b.evaluated replay).symm)
  by_cases fresh : Fresh Δ q.index
  · have le : (K.Point.rank route.air r).val ≤ 2^28 := by rw [rank]; exact rankBound.le
    have prior : b.Earlier ids ds (K.Point.rank route.air r).val := Batch.earlier_at_start before le
    have blocks : b.Blocks ids Γ (K.Point.rank route.air r).val := mono_blocks (b.stable_of_members env.rules.packages.nested.members .full
      packages (List.suffix_refl _) full) le
    have cut : b.Cut (K.Point.rank route.air r).val := .point src.member src.active single
    have havePast : Available b ids bound Δ (K.Point.rank route.air r).val := by
      rwa [rank,eq]
    obtain ⟨arity,tables⟩ := pending
    have small := selected.projection.admitted full env.rules.retain selected.admitted
    have reads := b.reads_before ids env.layout env.setup full tables
    have rows := b.below_masked ids env.layout env.setup full imports prior blocks reads
      (eligible env small cut havePast logged)
      (inputs (List.suffix_refl _) full inc small (mask_allows small) reads.agreement)
    have current := src.active.point_checked (name := name) env.layout.points b.evaluated src.member single rows
    have terms := current.typed (keep := HasType Γ) fun _ known => known
    let tmp := temporary Γ ids params log arity
    have view : K.History.Locality.Transfer (HasType Γ)
        (K.Judgment.masked tmp (mask Δ)) (K.Judgment.masked Γ (mask Δ)) :=
      ⟨mask_closed (Γ := tmp) _ (temporary.closed (closed_of_admits full.reaches)),
        mask_agrees (Γ := tmp) (Δ := Γ) _ temporary.backward⟩
    have checked : PointChecked (K.Judgment.masked Γ (mask Δ)) q :=
      current.replay view terms.1 terms.2
    obtain ⟨type,body⟩ := point_references_prior (ids:=ids) (name:=name) env.layout checks.scope
      env.rules.packages src.member src.active single
    rw [rank, eq] at type body
    obtain ⟨small,opening,sorted,sub⟩ := under
    obtain ⟨support,axiom_mem⟩ := point_support (b:=b) (ids:=ids) env.layout env.setup
      checks.sets logged signed src.member src.active single opening sorted (widen sub) name
    have base := mask_transfer selected.projection full.reaches selected.admitted
    have localCheck := checked.replay base (meet past type support.type)
      (fun x mem => meet past (body x mem) (support.body x mem))
    obtain ⟨t,pub⟩ := b.slot_published env.layout env.setup env.rules.packages.nested.arities
      full imports before packages sent (.inr rankBound)
    have old : ¬Fresh Γ q.index := by
      rw [atSlot]
      exact fun h => h _ _ _ pub
    have added := selected.point env full binding label old fresh localCheck
      (fun h => allowed _ (sub (axiom_mem h)))
    refine ⟨_,_,List.suffix_cons _ _,added,?_⟩
    rw [← atSlot]
    exact (typeInHistory added.admitted _).mpr ⟨q.name, List.mem_flatMap.mpr
      ⟨.point q, List.mem_cons_self, List.mem_cons_self⟩⟩
  · refine ⟨_,_,List.suffix_refl _,selected,?_⟩
    rw [← atSlot]
    unfold Fresh at fresh
    push Not at fresh
    exact fresh

end VLean.EndToEnd.Selection
