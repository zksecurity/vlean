import Proof.Families.MotiveLevel

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel

theorem RecursorOpening.Checked.majorType {ann Γ b member roles} {o : FormerOpening ann Γ b member}
    {r : RecursorOpening o} (h : r.Checked roles) (single : b.members = [member]) (n : Names) :
    ∃ ds tail, (member.recursor.translate n b.recFormals).type.stripPis b.recPrefix = some (ds,.forallE
      (ConLeche.Expr.mkAppN (.const (n.constant member.former.index) ((familyFormals b.numUniverses).map .param))
        ((List.range b.numParams).map (fun i => .bvar (b.recPrefix-1-i)))) tail) := by
  let ns := declarationNames n b.recFormals
  have ord : OrderedBinders r.pre := (orderedOfLocals h.order).left
  have size := h.prefixLength single
  have cl := closePiEq (fun _ _ _ _ _ => id) h.close ns id Function.injective_id
  rw [closePiAt,List.foldr_append] at cl
  let body := (term ns id (.app r.motive r.major)).abstract1 r.majorDepth 0
  change _ = closePiAt ns id r.pre (.forallE (term ns id r.majorType) body) at cl
  obtain ⟨ds,t,cut⟩ := closedMajor ns r.pre ord.locals (term ns id r.majorType) body
  have major : term ns id r.majorType = ConLeche.Expr.mkAppN
      (.const (n.constant member.former.index) ((familyFormals b.numUniverses).map .param)) (o.params.map (term ns id)) := by
    unfold RecursorOpening.majorType apps
    rw [RecursorProof.translateApps]
    simp only [term,show (universes b.numUniverses b.large.toNat).map (level ns) = _ from selectedFormals b n]
    rfl
  rw [major,bindApps] at cut
  have args : (o.params.map (term ns id)).map (bindLocals (r.pre.map localDepth)) =
      (List.range b.numParams).map (fun i => .bvar (b.recPrefix-1-i)) := by
    apply List.ext_getElem (by simp [o.count])
    intro i hi _
    have bound : i < o.params.length := by simpa using hi
    let x := o.params[i]
    have atX : r.pre[i]? = some x := by rw [pre,List.getElem?_append_left bound,List.getElem?_eq_getElem bound]
    have var := ord.locals _ (List.mem_of_getElem? atX)
    have atD : (r.pre.map localDepth)[i]? = some (localDepth x) := by simp [List.getElem?_map,atX]
    have pos := bindAt (ord.increasing.imp (fun lt => Nat.ne_of_lt lt)) atD (term ns id (localDomain x))
    simp only [List.getElem_map,List.getElem_range]
    change bindLocals _ (term ns id x) = _
    conv => lhs; arg 2; arg 3; rw [var]
    simpa only [term,id_eq,List.length_map,size] using pos
  change ∃ ds tail, (term ns id member.recursor.type).stripPis _ = _
  rw [cl,major]
  exact ⟨ds,t,by simpa only [args,size] using cut⟩

def Block.motiveUniverse (b : Block) (n : Names) (ψ : ConLeche.Name → Nat) :=
  if b.large then ψ ((declarationNames n b.recFormals).levelParam 0) else 0

theorem ruleFitFromShape {ann Γ b member} {o : FormerOpening ann Γ b member}
    (single : b.members = [member]) (n : Names)
    {V : Type _} [ConLeche.SetTheory V] {E F : ConLeche.Env} (m : EnvModel V E)
    (M₀ : ConLeche.Name → List Nat → V)
    (recorded : (BlockData.ofRun M₀ (o.blockShape n) [[]]).toLfp ∈ m.lfpBlocks)
    (own : LfpOwn E (BlockData.ofRun M₀ (o.blockShape n) [[]]).toLfp) (idx : member.numIndices = 0)
    (resolved : (member.recursor.translate n b.recFormals).type.constsResolve E = true)
    (levels : (member.recursor.translate n b.recFormals).type.allLevelParamsDefined b.recFormals = true)
    (graded : ∀ ψ, WellDenoted m.M ψ ConLeche.σ₀ ConLeche.ρ₀ (member.recursor.translate n b.recFormals).type)
    {calls : (ConLeche.Name → Nat) → List V → Nat → Nat → List V → List (GenIh V)}
    (split : ∀ ψ, (recursorFamilyWith m _ recorded (Nat.zero_lt_succ _)
      ψ (member.recursor.translate n b.recFormals).type (b.motiveUniverse n ψ) (calls ψ)).Split)
    (extended : EnvExtS E F) {M : ConLeche.Name → List Nat → V} (agree : AgreeOn E m.M M)
    (φ : ConLeche.Name → Nat) (j : Fin member.ctors.length)
    {ds ps : List ConLeche.Expr} {body : ConLeche.Expr}
    (result : (member.recursor.translate n b.recFormals).type.stripPis (b.recPrefix+1) =
      some (ds,.app (.bvar (b.recPrefix-b.numParams)) (.bvar 0)))
    (maj : (member.recursor.translate n b.recFormals).type.stripPis b.recPrefix = some (ps,.forallE
      (ConLeche.Expr.mkAppN (.const (n.constant member.former.index) ((familyFormals b.numUniverses).map .param))
        ((List.range b.numParams).map (fun i => .bvar (b.recPrefix-1-i)))) body))
    (motiveLevel : ∀ us, us.length = b.recFormals.length →
      ∀ {pre indices rest body u},
      ((member.recursor.translate n b.recFormals).type.instantiateLevelParams b.recFormals us).stripPis
        b.recPrefix = some (pre,rest) → rest.stripPis 1 = some (indices,body) →
      ConLeche.motiveLevel? pre 0 body = some u →
      u.eval φ = if b.large then ConLeche.Level.assign b.recFormals (lv φ us)
        ((declarationNames n b.recFormals).levelParam 0) else 0) :
    RecRuleFit F M φ (member.recursor.translate n b.recFormals) b.recPrefix b.recPrefix (blockRule b n member.ctors[j]) := by
  let p := o.blockShape n
  let D := (BlockData.ofRun M₀ p [[]]).toLfp
  let cv := member.recursor.translate n b.recFormals
  let rl := blockRule b n member.ctors[j]
  have present : 0 < D.k := Nat.zero_lt_succ _
  have count : D.nctors 0 = member.ctors.length := o.countCtors n
  have rp : b.recPrefix = D.nP+1+D.nctors 0 := by
    rw [count]; simp [Block.recPrefix,Block.constructors,single,List.zipIdx]; rfl
  have ordinal : j.val < D.nctors 0 := by rw [count]; exact j.isLt
  have ct := o.ctorAt n j j.isLt
  have owner : rl.ctor = D.ctorName 0 j := (congrArg (fun x => x.1.name) ct).symm
  have nf : rl.nfields = D.nF 0 j := (congrArg Prod.snd ct).symm
  have uq (q : ConLeche.Name) (hq : q ∈ D.lps) : q ∈ cv.levelParams := by
    change q ∈ familyFormals b.numUniverses at hq
    change q ∈ b.recFormals; unfold Block.recFormals; split <;> simp [hq]
  rw [rp] at result maj ⊢
  let grd := b.motiveUniverse n
  have tel := plainRuleTelescope m D recorded present cv grd extended agree own resolved levels graded
    maj φ ordinal owner nf rfl idx uq
  apply genRecRuleFitL split (by decide : 0 < 1)
    (plainRuleSpine m D recorded present cv grd agree resolved levels result φ)
    (recRuleLevelsS_plain (rl := rl) rfl) tel.1
    (plainRuleFit m D recorded present cv grd extended agree own φ ordinal owner nf rfl idx uq) tel.2
  intro us len pre ix rest body u peel tail level
  rw [Nat.sub_self] at tail level
  exact motiveLevel us len (rp ▸ peel) tail level

/-- At every fitting prefix, the constructor selected by one of the block's
rules has the level instance and parameter values used to type the major. -/
theorem RecursorOpening.Checked.ruleFit {ann Γ b member roles} {o : FormerOpening ann Γ b member}
    {r : RecursorOpening o} (h : r.Checked roles) (single : b.members = [member]) (n : Names)
    {V : Type _} [ConLeche.SetTheory V] {E F : ConLeche.Env} (m : EnvModel V E)
    (M₀ : ConLeche.Name → List Nat → V)
    {D : LfpDatum V}
    (dataEq : D = (BlockData.ofRun M₀ (o.blockShape n) [[]]).toLfp)
    (recorded : D ∈ m.lfpBlocks) (own : LfpOwn E D) (idx : member.numIndices = 0)
    (resolved : (member.recursor.translate n b.recFormals).type.constsResolve E = true)
    (levels : (member.recursor.translate n b.recFormals).type.allLevelParamsDefined b.recFormals = true)
    (graded : ∀ ψ, WellDenoted m.M ψ ConLeche.σ₀ ConLeche.ρ₀ (member.recursor.translate n b.recFormals).type)
    (split : ∀ ψ, (plainRecursorFamily m D recorded (by rw [dataEq]; exact Nat.zero_lt_succ _)
      ψ (member.recursor.translate n b.recFormals).type (b.motiveUniverse n ψ)).Split)
    (extended : EnvExtS E F) {M : ConLeche.Name → List Nat → V} (agree : AgreeOn E m.M M)
    (φ : ConLeche.Name → Nat) (j : Fin member.ctors.length) :
    RecRuleFit F M φ (member.recursor.translate n b.recFormals) b.recPrefix b.recPrefix (blockRule b n member.ctors[j]) := by
  subst D
  obtain ⟨_,ds,result⟩ := h.resultType single n
  obtain ⟨ps,body,maj⟩ := h.majorType single n
  exact ruleFitFromShape single n m M₀ recorded own idx resolved levels graded split extended agree φ j
    result maj (fun us len => h.motiveLevel single n us φ len)

end VLean.Core.Families
