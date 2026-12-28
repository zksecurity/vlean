import Proof.K.History.Evidence.RuleRead

/-! A history retains the contributing rows of the batch that admitted
each family. A later rule lookup at a typed slot can then be interpreted
at the corresponding ordinal of the declared recursor. -/
set_option autoImplicit false
namespace VLean.K.History
open Swirl J0 Expressions Core Core.Admission TermAdmission
open Core.Families (Context)
open Core.Families.Nested (RuleRecord)
open FamilySoundness.NestedPublicContextFold (familyStep_published)

variable {key : OracleCircuit} {params : Array F} {log : Log} {ids : Assignment}
  {ds : List Declaration} {Γ : Context} {c index : Nat} {item : RuleRecord}

def Contributed (key : OracleCircuit) (params : Array F) (log : Log) (ids : Assignment) :
    Declaration → Prop
  | .family B => ∃ b : Batch key params log, FamilyRules b ids B
  | .nested p => ∃ b : Batch key params log, NestedRules b ids p
  | _ => True

def RuleHistory (key : OracleCircuit) (params : Array F) (log : Log) (ids : Assignment)
    (ds : List Declaration) : Prop :=
  ∀ d ∈ ds, Contributed key params log ids d

theorem RuleHistory.add (prior : RuleHistory key params log ids ds) {d : Declaration}
    (here : Contributed key params log ids d) : RuleHistory key params log ids (d :: ds) := by
  intro x mem
  rcases List.mem_cons.mp mem with rfl | earlier
  · exact here
  · exact prior _ earlier

theorem RuleHistory.transport {other : Assignment} (same : ids.slot = other.slot)
    (prior : RuleHistory key params log ids ds) : RuleHistory key params log other ds := by
  cases ids; cases other
  dsimp only at same
  cases same
  intro d mem
  have source := prior d mem
  cases d with
  | point | quotient => trivial
  | family B =>
    obtain ⟨b, rows⟩ := source
    exact ⟨b, fun m hit => ⟨(rows m hit).size, (rows m hit).rows⟩⟩
  | nested p =>
    obtain ⟨b, rows⟩ := source
    exact ⟨b, fun r hit => ⟨(rows r hit).size, (rows r hit).rows⟩⟩

def HasRules (i : Nat) (items : List RuleRecord) : Declaration → Prop
  | .family B => ∃ m ∈ B.members, m.recursor.index = i ∧
      (m.ctors.map fun k => (⟨k.index, k.numFields, k.rhs⟩ : RuleRecord)) = items
  | .nested p => ∃ r ∈ p.recursors, r.constant.index = i ∧ r.rules = items
  | _ => False

theorem RecursorAt.table (owner : RecursorAt ds c) (rows : RuleHistory key params log ids ds) :
    ∃ d ∈ ds, ∃ items, HasRules c items d ∧ ∃ b : Batch key params log, RuleTable b ids c items := by
  rcases owner with ⟨B, mem, m, hit, rfl⟩ | ⟨p, mem, r, hit, rfl⟩
  · obtain ⟨b, tables⟩ := rows (.family B) mem
    exact ⟨_, mem, _, ⟨m, hit, rfl, rfl⟩, b, tables m hit⟩
  · obtain ⟨b, tables⟩ := rows (.nested p) mem
    exact ⟨_, mem, _, ⟨r, hit, rfl, rfl⟩, b, tables r hit⟩

theorem HasRules.published {d : Declaration} {items : List RuleRecord}
    (rules : HasRules c items d) (at_ : items[index]? = some item) :
    ∀ {ds Γ}, Admits ds Γ → d ∈ ds → Γ.2.recItem c index item.numFields item.ctor item.rhs
  | [], _, _, mem => (List.not_mem_nil mem).elim
  | _ :: _, _, history, mem => by
    cases history with
    | point prior _ step =>
      cases step
      rcases List.mem_cons.mp mem with rfl | before
      · exact rules.elim
      · have known := rules.published at_ prior before
        exact known
    | quotient prior _ step =>
      cases step
      rcases List.mem_cons.mp mem with rfl | before
      · exact rules.elim
      · have known := rules.published at_ prior before
        unfold publishQuotient
        split; exact known
    | family prior _ _ _ step =>
      obtain ⟨rfl, _⟩ := familyStep_published step
      rcases List.mem_cons.mp mem with rfl | before
      · obtain ⟨m, hit, rfl, rfl⟩ := rules
        rw [List.getElem?_map, Option.map_eq_some_iff] at at_
        obtain ⟨k, pos, rfl⟩ := at_
        exact .inr ⟨m, hit, k, pos, rfl, rfl, rfl, rfl⟩
      · exact .inl (rules.published at_ prior before)
    | nested prior _ _ step =>
      rw [step.publication]
      rcases List.mem_cons.mp mem with rfl | before
      · obtain ⟨r, hit, rfl, rfl⟩ := rules
        exact .inr ⟨r, hit, item, at_, rfl, rfl, rfl, rfl⟩
      · exact .inl (rules.published at_ prior before)

theorem Batch.rule_of_history (b : Batch key params log) (layout : Layout key)
    (setup : Setup params log) (checks : Family.Common.Checks key)
    (ok : Admitted ids log ds Γ) (rows : RuleHistory key params log ids ds)
    {q i j ctor nf rhs : F}
    (sent : ((134, [q, i, j, ctor, nf, rhs]), (-1 : F)) ∈ b.events)
    (typed : HasType Γ ((b.localReader ids).slot i)) :
    Γ.2.recItem ((b.localReader ids).slot i) j.val nf.val ((b.localReader ids).slot ctor)
      (readExpr (b.localReader ids) b.w.traces rhs) := by
  obtain ⟨_, _, _, bound⟩ := b.rule_contribution layout setup checks sent
  have owner := ok.recursor_of_bound (b := b) setup.good bound typed
  obtain ⟨_, mem, _, declared, _, table⟩ := owner.table rows
  exact declared.published (table.read layout setup checks sent) ok.reaches mem

end VLean.K.History
