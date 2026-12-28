import Proof.K.Nested.Recursor.Agreement

/-! NpRuleOk: one rule of a stream recursor against the generated one. -/

set_option autoImplicit false
namespace VLean.K.Nested.Recursor
open Swirl Expressions Core Core.Families.Nested Core.Families.Nested.PublicCheck
open Judgment.Normal (Active provider_of_request)
open Shift (readTerm readTerms)
open Typing (levelNames Request GeneratedScope Typed)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {b first : F} {p : PublicBlock} {w : RelaxedWitness}
  {source : Environment} {S : StageBundle}

/-- The clauses `generatedRules`, `ruleBinders`, `streamRules` and `ruleKeys`
of the relaxed certificate at rule `j` of recursor `r`, whose class is `i`. -/
structure RuleAt (source : Environment) (S : StageBundle) (view : ConLeche.Env) (p : PublicBlock)
    (w : RelaxedWitness) (r j i : Nat) (rule : RuleRecord) (x : ConLeche.ClassCtor)
    (g : ConLeche.Expr) : Prop where
  generated : ConLeche.classGenRule w.gen
      (ConLeche.classRecOf w.read.recCls (generatedConsts (shape p w.sort).recs w.gtys))
      ((recursorFormals p.original).map .param) i x = some g
  bound : g.looseBVarsBounded 0 = true
  noFvar : g.hasFvar = false
  defined : g.allLevelParamsDefined (recursorFormals p.original) = true
  resolved : ∃ rbs body, g.stripLams (w.gen.nP + w.gen.slots.length + x.nF) = some (rbs, body) ∧
    ∀ e ∈ rbs, ResolvesAt source view e
  typed : ∃ ty, S.infer source 0 g ty
  binders : ((encode (recursorFormals p.original) rule.rhs).stripLams
    (p.recPrefix + rule.numFields)).isSome = true
  stream : encode (recursorFormals p.original) rule.rhs = g ∨
    RuleAgreeAt source S (recursorFormals p.original) (encode (recursorFormals p.original) rule.rhs) g
  keys : KeysPrefix p r j j

private theorem rule_of_live (set : Setting key params pvs heights traces events d b first p w)
    (ids : ConstructorIds events d b first) {view : ConLeche.Env}
    (resolve : Tables.ResolveReads events d b first source view 2)
    (typed : Typed events d traces b first 4 source p.original.large S)
    {sel : Nat} {same : Bool} {row : Frame} (live : Active params events (ruleRow sel same) row)
    (hb : cell row.cur 108 = b) (hfirst : cell row.cur 142 = first) :
    ∃ rc i gens rule x g, p.recursors[(cell row.cur 248).val]? = some rc ∧
      w.read.recCls[(cell row.cur 248).val]? = some i ∧ w.gens[(cell row.cur 248).val]? = some gens ∧
      rc.rules[(cell row.cur 236).val]? = some rule ∧
      (w.gen.ctors.getD i [])[(cell row.cur 236).val]? = some x ∧
      gens[(cell row.cur 236).val]? = some g ∧
      RuleAt source S view p w (cell row.cur 248).val (cell row.cur 236).val i rule x g := by
  have small {col : Nat} (mem : col ∈ [178, 190, 199, 205, 211, 245, 319]) : (cell row.cur col).val < 2 ^ 28 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact live.natBound (by simp [ruleRow, member, naturals])
  have ask {bus : Nat} {message : List Swirl.Expr} (mem : LevelNorm.need sel bus message ∈ ruleReads sel) :
      Request events bus (message.map (total params row)) :=
    live.request (List.mem_append_left _ mem)
  have entry := ask (bus := 229) (message := [c 108, c 142, c 248, c 236, c 118, c 245, c 274, c 154])
    (by simp [ruleReads])
  have recursor := ask (bus := 228)
    (message := [c 108, c 142, c 248, c 283, c 239, c 307, c 242, c 310, c 115, c 163]) (by simp [ruleReads])
  have header := ask (bus := 222)
    (message := [c 108, c 142, c 208, c 205, c 190, c 178, c 175, c 193, c 181, c 199, c 184, c 187,
      c 196, c 202, c 211, c 217, c 172, c 214]) (by simp [ruleReads])
  have arrays := ask (bus := 223)
    (message := [c 108, c 142, c 68, c 41, c 101, c 75, c 27, c 48, c 95, c 82, c 34, c 61, c 88, c 54])
    (by simp [ruleReads])
  have ctor := ask (bus := 234) (message := [c 108, c 142, c 115, c 236, c 325, c 319, c 349, c 358, c 322])
    (by simp [ruleReads])
  have computed := ask (bus := 368) (message := [c 108, c 142, c 115, c 236, c 82, c 154])
    (by simp [ruleReads])
  have bound := ask (bus := 194) (message := [c 154, k 0]) (by simp [ruleReads])
  have noFvar := ask (bus := 195) (message := [c 154]) (by simp [ruleReads])
  have range := ask (bus := 190) (message := [c 154, k 0, c 178 +ₑ c 205]) (by simp [ruleReads])
  have strip := ask (bus := 200) (message := [c 154, (c 190 +ₑ c 199) +ₑ c 319, c 260, c 145])
    (by simp [ruleReads])
  have resolved := ask (bus := 382) (message := [c 108, c 142, c 248, c 236, c 260, k 0])
    (by simp [ruleReads])
  have infer := ask (bus := 253) (message := [c 108, c 142, k 4, c 224, k 0, c 154, c 227])
    (by simp [ruleReads])
  have binders := ask (bus := 200) (message := [c 274, c 211 +ₑ c 245, c 267, c 251])
    (by simp [ruleReads])
  have keys := ask (bus := 377) (message := [c 108, c 142, c 248, c 236, c 236]) (by simp [ruleReads])
  simp only [List.map_cons, List.map_nil, total, hb, hfirst] at entry recursor header arrays ctor computed bound noFvar range strip resolved infer binders keys
  obtain ⟨rc, rule, gens, atRec, atRule, _, fields, rhs, atGens, atGen⟩ := set.entries.rules entry
  obtain ⟨rc', _, atRec', _, _, _, _, atClass, _⟩ := set.entries.recursors recursor
  obtain ⟨universes, parameters, isLarge⟩ := set.block.header header
  obtain ⟨_, _, _, slots, _, before, _⟩ := set.entries.header header
  obtain ⟨x, atCtor, count⟩ := set.entries.genCtors ctor
  have closed := set.closed (small (by simp)) (small (by simp)) universes isLarge bound noFvar range
  have g_eq := closed.encoded
  have out := set.generator.rule computed atCtor
  rw [set.entries.recLevels arrays] at out
  have strip := Tele.npStripL_of_request set.store set.helpers.stripLams set.helpers.concat
    (levelNames p.original.large) strip
  have binders := Tele.npStripL_of_request set.store set.helpers.stripLams set.helpers.concat
    (levelNames p.original.large) binders
  rw [val_add_three (small (by simp)) (small (by simp)) (small (by simp)), ← parameters, ← slots, ← count,
    ← set.shaped.parameters, ← set.shaped.slots] at strip
  rw [val_add_small (small (by simp)) (small (by simp)), ← before, ← fields] at binders
  have resolved := npResAll_of_request set resolve resolved
  rw [show (0 : F).val = 0 from rfl, List.drop_zero] at resolved
  have stream : encode (recursorFormals p.original) rule.rhs =
      encode (recursorFormals p.original) (readExpr d traces (cell row.cur 154)) ∨
      RuleAgreeAt source S (recursorFormals p.original) (encode (recursorFormals p.original) rule.rhs)
        (encode (recursorFormals p.original) (readExpr d traces (cell row.cur 154))) := by
    cases same with
    | true =>
      have id : cell row.cur 274 = cell row.cur 154 :=
        live.column (col := 274) (rhs := c 154) (by simp [ruleRow, member])
      rw [rhs, id]
      exact .inl rfl
    | false =>
      have agree := live.request (bus := 381) (message := [c 108, c 142, c 248, c 236])
        (by simp [ruleRow, member])
      simp only [List.map_cons, List.map_nil, total, hb, hfirst] at agree
      exact .inr (npRuleAgree_of_request set typed agree rc rule gens _ atRec atRule atGens atGen
        (g_eq ▸ closed.defined))
  have rhs_eq : stored p rule.rhs = encode (recursorFormals p.original) rule.rhs := by
    rcases stream with same | agree
    · exact stored_eq (by rw [same, ← g_eq]; exact closed.defined)
    · exact stored_eq agree.closed.2.2.2
  refine ⟨rc, _, gens, rule, x, _, atRec, atClass, atGens, atRule, atCtor, atGen, ?_⟩
  rw [← g_eq] at stream ⊢
  exact {
    generated := out
    bound := closed.bound
    noFvar := closed.noFvar
    defined := closed.defined
    resolved := ⟨_, _, strip, resolved⟩
    typed := ⟨_, typed.infer infer⟩
    binders := by
      rw [← rhs_eq, stored, rhs]
      exact Option.isSome_iff_exists.mpr ⟨_, binders⟩
    stream := stream
    keys := npKeys_of_request set ids keys }

/-- A unit NpRuleOk request establishes every clause of the certificate at
that rule. -/
theorem npRuleOk_of_request (set : Setting key params pvs heights traces events d b first p w)
    (ids : ConstructorIds events d b first) {view : ConLeche.Env}
    (resolve : Tables.ResolveReads events d b first source view 2)
    (typed : Typed events d traces b first 4 source p.original.large S)
    {r j : F} (sent : Request events 375 [b, first, r, j]) :
    ∃ rc i gens rule x g, p.recursors[r.val]? = some rc ∧ w.read.recCls[r.val]? = some i ∧
      w.gens[r.val]? = some gens ∧ rc.rules[j.val]? = some rule ∧
      (w.gen.ctors.getD i [])[j.val]? = some x ∧ gens[j.val]? = some g ∧
      RuleAt source S view p w r.val j.val i rule x g := by
  obtain ⟨m, among, row, live, message⟩ :=
    provider_of_request set.store.batch (checkedBus set.checked (bus := 375) (rows := ruleMembers)
      (by simp [buses])) (by decide) sent
  simp only [ruleMembers, List.mem_cons, List.not_mem_nil, or_false] at among
  rcases among with rfl | rfl
  all_goals
    change [cell row.cur 108, cell row.cur 142, cell row.cur 248, cell row.cur 236] = _ at message
    simp only [List.cons.injEq, and_true] at message
    obtain ⟨hb, hfirst, rfl, rfl⟩ := message
    exact rule_of_live set ids resolve typed live hb hfirst

end VLean.K.Nested.Recursor
