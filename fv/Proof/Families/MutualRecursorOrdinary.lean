import ConLeche.Model.Inductives.StoredRecs
import ConLeche.Model.Install
import ConLeche.Model.BasisCons
import ConLeche.Model.NatEqs
import ConLeche.Model.DivMod
import ConLeche.Model.RecRulesCons

set_option autoImplicit false
namespace VLean.Core.Families
open ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory
open ConLeche (Env ConstantInfo RecRule)

variable {V : Type _} [ConLeche.SetTheory V]

/-- `FreshRecs` with the ordinary name guards (basis, literal and `Nat`
operation) in place of `reservedRecName`. -/
def FreshRecsOrdinary (envC : Env) (new : List ConstantInfo) : Prop :=
  (∀ c ∈ new, envC.find? c.name = none) ∧ (new.map (·.name)).Nodup ∧
  (∀ c ∈ new, ∃ cv mI rP isK rules, c = .recInfo cv mI rP isK rules ∧
    ∀ r ∈ rules, ∃ cvj cnP cnF T, envC.find? (RecRule.ctor r) = some (.ctorInfo cvj cnP cnF T)) ∧
  (∀ c ∈ new, ConLeche.reservedBasisNames.contains c.name = false ∧
    ConLeche.litGuardNames.contains c.name = false ∧ ConLeche.natOpName c.name = false)

/-- `lawsS_consList` under the ordinary name guards: only the `Nat`
operation exclusions of `reservedRecName` are used. -/
theorem lawsS_consListOrdinary {envC : Env} {M : ConLeche.Name → List Nat → V} (h : EnvLaws V envC M) :
    ∀ (new : List ConstantInfo), FreshRecsOrdinary envC new →
      let E : Env := ⟨new ++ envC.consts, envC.tables⟩
      NatHeads E M ∧ NatOps E M ∧ DivMod E M ∧ EqLaw E M ∧ ReduceOps E M ∧
        BasisPinned E M ∧ ConLeche.RecCtorsStored E
  | [], _ => ⟨h.nat_heads, h.nat_ops, h.div_mod, h.eq_law, h.reduce_ops, h.basis_pinned,
      h.rec_ctors⟩
  | c :: rest, ⟨hfr, hnd, hrec, hres⟩ => by
    have hfr' : ∀ c' ∈ rest, envC.find? c'.name = none :=
      fun c' h' => hfr c' (List.mem_cons_of_mem _ h')
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := lawsS_consListOrdinary h rest
      ⟨hfr', (List.nodup_cons.mp hnd).2, fun c' h' => hrec c' (List.mem_cons_of_mem _ h'),
        fun c' h' => hres c' (List.mem_cons_of_mem _ h')⟩
    have hfresh : (⟨rest ++ envC.consts, envC.tables⟩ : Env).find? c.name = none := by
      show List.find? _ (_ ++ _) = none
      rw [List.find?_append, List.find?_eq_none.mpr fun c' hc' he => by
        have : c'.name = c.name := by simpa using he
        exact (List.nodup_cons.mp hnd).1
          (by show c.name ∈ _; rw [← this]; exact List.mem_map_of_mem hc')]
      exact hfr c List.mem_cons_self
    have hag : AgreeOn (⟨rest ++ envC.consts, envC.tables⟩ : Env) M M := fun _ _ => rfl
    obtain ⟨hrb, _, hnat⟩ := hres c List.mem_cons_self
    obtain ⟨cv, mI, rP, isK, rules, hc, hctors⟩ := hrec c List.mem_cons_self
    have hnN := nat_names_of_unreserved hrb
    have hop : c.name ∉ ConLeche.natOpNames ∧ c.name ∉ ConLeche.natDivModNames :=
      ConLeche.not_mem_natOpNames_of hnat
    have hctors' : ∀ cvR mI rP isK rules', c = .recInfo cvR mI rP isK rules' →
        ∀ r ∈ rules', ∃ cvj cnP cnF T, (⟨rest ++ envC.consts, envC.tables⟩ : Env).find?
          (RecRule.ctor r) = some (.ctorInfo cvj cnP cnF T) := by
      intro cvR mI' rP' isK' rules' hc' r hr
      rw [hc] at hc'
      cases hc'
      obtain ⟨cvj, cnP, cnF, T, hf⟩ := hctors r hr
      exact ⟨cvj, cnP, cnF, T, find?_append_of_fresh' hf hfr'⟩
    exact ⟨natHeadsS_cons_offNat h1 hag hnN.1 hnN.2.1 hnN.2.2,
      natOpsS_cons_fresh h2 hfresh hag hop.1, divModS_cons_fresh h3 hfresh hag hop.2,
      eqLawS_cons_fresh h4 hag (fun he => by rw [he] at hrb; revert hrb; decide),
      reduceOpsS_cons_fresh h5 hfresh hag (Or.inl fun cv' he => by rw [hc] at he; cases he),
      basisPinnedS_cons_fresh h6 h7 hfresh hag (fun hr => by rw [hrb] at hr; exact nomatch hr),
      ConLeche.RecCtorsStored.cons h7 hfresh hctors'⟩

/-- `envLawsS_recsCons` under the ordinary name guards. -/
theorem envLawsS_recsConsOrdinary {envC : Env} {M : ConLeche.Name → List Nat → V}
    (hwfC : ConLeche.EnvWF envC) (h : EnvLaws V envC M)
    {new : List ConstantInfo} (hnew : FreshRecsOrdinary envC new)
    (hrec : RecRules ⟨new ++ envC.consts, envC.tables⟩ M) :
    EnvLaws V ⟨new ++ envC.consts, envC.tables⟩ M := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := lawsS_consListOrdinary h new hnew
  have hx := envExtS_recsCons hwfC hnew.1
  exact { proj_ok := fun T tbl hf => ConLeche.TableHead.mono
            (fun _ _ _ hf' => hx.find _ _ hf') (h.proj_ok T tbl (by rw [← hx.table]; exact hf))
          rec_ctors := h7
          nat_heads := h1
          nat_ops := h2
          div_mod := h3
          eq_law := h4
          rec_rules := hrec
          reduce_ops := h5
          tower_ok := fun φ => towerOkS_ext hx hwfC h.proj_ok (fun _ _ => rfl) (h.tower_ok φ)
          basis_pinned := h6 }

end VLean.Core.Families
