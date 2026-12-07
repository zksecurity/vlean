import Proof.Families.DirectRecursiveSyntax
import Proof.Families.RecursorRecord
import ConLeche.Kernel.Basis.Nat
import ConLeche.Kernel.Basis.Eq
import Proof.Families.Enumeration

set_option autoImplicit false
namespace VLean.Core.Families
open VLean.CoreSoundness

/-- The syntactic test `minorsOf` applies at the ordinal `j` of a minor premise. -/
def MinorHead (T : ConLeche.Expr) (j : Nat) : Prop :=
  T.piTele.2.getAppFn = .bvar (T.piTele.1 + j)

theorem minorsOf_template (motive : ConLeche.Expr) (ts : List ConLeche.Expr)
    (heads : ∀ j (h : j < ts.length), MinorHead ts[j] j) :
    ConLeche.minorsOf (motive :: ts) 0 = (List.range ts.length).map (· + 1) := by
  unfold ConLeche.minorsOf
  rw [List.length_cons, List.range_succ_eq_map, List.filter_cons, List.filter_map]
  rw [ite_eq_right_iff.mpr (by split <;> simp)]
  rw [List.filter_eq_self.mpr]
  intro q hq
  have hj := List.mem_range.mp hq
  have := heads q hj
  have at_q : (motive :: ts).getD (q + 1) default = ts[q] := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  simp only [Function.comp_apply, Nat.succ_eq_add_one, at_q]
  unfold MinorHead at this
  rw [this]
  simp

theorem stripPis_foldr (ds : List ConLeche.Expr) (t : ConLeche.Expr) :
    (ds.foldr ConLeche.Expr.forallE t).stripPis ds.length = some (ds, t) := by
  induction ds with
  | nil => rfl
  | cons d ds ih => simp [ConLeche.Expr.stripPis, ih]

theorem iotaPartsOf_template (cv : ConLeche.ConstantVal) (motive major : ConLeche.Expr)
    (ts : List ConLeche.Expr) (u : ConLeche.Level) (k : ConLeche.Name) (us : List ConLeche.Level)
    (type : cv.type = .forallE motive (ts.foldr ConLeche.Expr.forallE
      (.forallE major (.app (.bvar (ts.length + 1)) (.bvar 0)))))
    (sort : motive.piResult = .sort u) (isMajor : major = .const k us)
    (heads : ∀ j (h : j < ts.length), MinorHead ts[j] j)
    {i : Nat} (hi : i < ts.length) (rl : ConLeche.RecRule) :
    ConLeche.iotaPartsOf cv (ts.length + 1) (ts.length + 1) i rl =
      (ts[i].stripPis rl.nfields).map fun (fd, _) =>
        ⟨fd.mapIdx (fun j d => d.liftLooseBVars (ts.length - i) j), [], us, []⟩ := by
  have strip : cv.type.stripPis (ts.length + 1) = some (motive :: ts, .forallE major
      (.app (.bvar (ts.length + 1)) (.bvar 0))) := by
    rw [type]
    have := stripPis_foldr (motive :: ts) (.forallE major (.app (.bvar (ts.length + 1)) (.bvar 0)))
    simpa [ConLeche.Expr.stripPis, List.foldr] using this
  have frame : ConLeche.iotaFrame cv (ts.length + 1) (ts.length + 1) =
      some (motive :: ts, [major], .app (.bvar (ts.length + 1)) (.bvar 0), u) := by
    simp [ConLeche.iotaFrame, strip, ConLeche.Expr.stripPis, ConLeche.motiveLevel?,
      ConLeche.Expr.getAppFn, sort]
  unfold ConLeche.iotaPartsOf
  simp only [frame, Nat.sub_self]
  simp [ConLeche.Expr.getAppFn]
  rw [minorsOf_template motive ts heads]
  subst isMajor
  have at_i : ((List.range ts.length).map (· + 1))[i]? = some (i + 1) := by simp [hi]
  have at_q : (motive :: ts)[i + 1]? = some ts[i] := by simp [hi]
  simp [at_i, at_q, ConLeche.Expr.getAppFn, ConLeche.Expr.getAppArgs]
  cases ConLeche.Expr.stripPis rl.nfields ts[i] <;> rfl

theorem iotaPartsAt_plain (cvj : ConLeche.ConstantVal) (rP : Nat) (rl : ConLeche.RecRule)
    (plain : rl.fire = .plain) (ds : List ConLeche.Expr) (K : ConLeche.Expr)
    (strip : cvj.type.stripPis rl.nfields = some (ds, K)) (noArgs : K.getAppArgs = []) :
    ConLeche.iotaPartsAt cvj 0 rP rP rl = some ⟨ds, [], cvj.levelParams.map .param, []⟩ := by
  unfold ConLeche.iotaPartsAt
  simp [ConLeche.RecRule.ctorLevels, ConLeche.RecRule.iotaParams, plain,
    ConLeche.Expr.instantiateLevelParams_self, ConLeche.Expr.stripPis,
    ConLeche.Expr.instantiateLift_nil, strip, noArgs, guard]

theorem listRel_lvlEq_refl : ∀ ds : List ConLeche.Expr, ConLeche.listRel ConLeche.Expr.lvlEq ds ds = true
  | [] => rfl
  | d :: ds => by
    have h : d.lvlEq d = true := by unfold ConLeche.Expr.lvlEq; simp
    simp [ConLeche.listRel, h, listRel_lvlEq_refl ds]

theorem ruleReadsB_template (find? : ConLeche.Name → Option ConLeche.ConstantInfo)
    (cv : ConLeche.ConstantVal) (motive major : ConLeche.Expr) (ts : List ConLeche.Expr)
    (u : ConLeche.Level) (k : ConLeche.Name) (us : List ConLeche.Level)
    (type : cv.type = .forallE motive (ts.foldr ConLeche.Expr.forallE
      (.forallE major (.app (.bvar (ts.length + 1)) (.bvar 0)))))
    (sort : motive.piResult = .sort u) (isMajor : major = .const k us)
    (heads : ∀ j (h : j < ts.length), MinorHead ts[j] j)
    {i : Nat} (hi : i < ts.length) (rl : ConLeche.RecRule) (plain : rl.fire = .plain)
    (cvj : ConLeche.ConstantVal) (fields : Nat) (former : ConLeche.Name)
    (stored : find? rl.ctor = some (.ctorInfo cvj 0 fields former))
    (ds fd : List ConLeche.Expr) (K inner : ConLeche.Expr)
    (ctor : cvj.type.stripPis rl.nfields = some (ds, K)) (noArgs : K.getAppArgs = [])
    (minor : ts[i].stripPis rl.nfields = some (fd, inner))
    (levels : cvj.levelParams.map ConLeche.Level.param = us)
    (agree : fd.mapIdx (fun j d => d.liftLooseBVars (ts.length - i) j) = ds) :
    ConLeche.ruleReadsB find? cv (ts.length + 1) (ts.length + 1) i rl = true := by
  unfold ConLeche.ruleReadsB
  rw [iotaPartsOf_template cv motive major ts u k us type sort isMajor heads hi rl, stored]
  simp only [minor, Option.map_some]
  rw [iotaPartsAt_plain cvj _ rl plain ds K ctor noArgs]
  unfold ConLeche.iotaPartsRel
  simp [agree, levels, listRel_lvlEq_refl]

theorem term_foldr_pi (ns : Names) (ds : List Expr) (t : Expr) :
    term ns id (ds.foldr Expr.pi t) = (ds.map (term ns id)).foldr ConLeche.Expr.forallE (term ns id t) := by
  induction ds with
  | nil => rfl
  | cons d ds ih => simp [term, ih]

/-- One constructor's rule against its minor premise, read syntactically. -/
def MinorArm (b : Block) (m : Member) (n : Names) (j : Nat) (c : Constructor)
    (minor : Expr) : Prop :=
  MinorHead (term (declarationNames n b.recFormals) id minor) j ∧
  ∃ ds K fd inner, (c.toConstant.translate n (familyFormals b.numUniverses)).type.stripPis c.numFields = some (ds, K) ∧
    K.getAppArgs = [] ∧
    (term (declarationNames n b.recFormals) id minor).stripPis c.numFields = some (fd, inner) ∧
    fd.mapIdx (fun i d => d.liftLooseBVars (m.ctors.length - j) i) = ds

theorem recReads_of_arms {b : Block} {m : Member} (n : Names) (single : b.members = [m])
    (np : b.numParams = 0) (minors : List Expr)
    (count : minors.length = m.ctors.length)
    (typeShape : m.recursor.type = .pi (directMotive b m)
      (minors.foldr Expr.pi (directResult b m)))
    (find? : ConLeche.Name → Option ConLeche.ConstantInfo)
    (stored : ∀ c ∈ m.ctors, find? (n.constant c.index) = some (.ctorInfo
      (c.toConstant.translate n (familyFormals b.numUniverses)) b.numParams c.numFields
      (n.constant m.former.index)))
    (arms : ∀ j c minor, m.ctors[j]? = some c → minors[j]? = some minor → MinorArm b m n j c minor) :
    ConLeche.RecReads find? (recursorInfo b m n) := by
  intro cv mI rP isK rules same i rl hrl
  change ConLeche.ConstantInfo.recInfo _ _ _ _ _ = .recInfo cv mI rP isK rules at same
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := ConLeche.ConstantInfo.recInfo.inj same
  have hi : i < m.ctors.length := by
    have := (List.getElem?_eq_some_iff.mp hrl).1
    simpa using this
  have hrule : rl = blockRule b n m.ctors[i] := by
    have := List.getElem?_eq_some_iff.mp hrl
    obtain ⟨h, e⟩ := this
    simp only [List.getElem_map] at e
    exact e.symm
  subst hrule
  let ns := declarationNames n b.recFormals
  let ts := minors.map (term ns id)
  have len : ts.length = m.ctors.length := by simp [ts, count]
  have recPrefix : b.recPrefix = m.ctors.length + 1 := by
    simp [Block.recPrefix, Block.constructors, single, np, List.zipIdx]
    omega
  have hmin : minors[i]? = some minors[i] := List.getElem?_eq_getElem (by omega)
  have arm := arms i m.ctors[i] minors[i] (List.getElem?_eq_getElem hi) hmin
  have type : (m.recursor.translate n b.recFormals).type = .forallE (term ns id (directMotive b m))
      (ts.foldr ConLeche.Expr.forallE (.forallE (term ns id (directMajor b m))
        (.app (.bvar (ts.length + 1)) (.bvar 0)))) := by
    change term ns id m.recursor.type = _
    rw [typeShape]
    simp [term, term_foldr_pi, directResult, ts, count]
  have major : term ns id (directMajor b m) = .const (n.constant m.former.index)
      ((familyFormals b.numUniverses).map ConLeche.Level.param) := by
    simp only [directMajor, term]
    rw [selectedFormals]
    rfl
  have sort : (term ns id (directMotive b m)).piResult = .sort (level ns (if b.large then .param 0 else .zero)) := by
    simp [directMotive, term, ConLeche.Expr.piResult]
  have heads : ∀ j (h : j < ts.length), MinorHead ts[j] j := by
    intro j h
    have hj : j < m.ctors.length := len ▸ h
    have hm : j < minors.length := count ▸ hj
    have := (arms j m.ctors[j] minors[j] (List.getElem?_eq_getElem hj) (List.getElem?_eq_getElem hm)).1
    simpa [ts] using this
  obtain ⟨_, ds, K, fd, inner, ctor, noArgs, minor, agree⟩ := arm
  rw [recPrefix, ← len]
  have hstored := stored m.ctors[i] (List.getElem_mem hi)
  rw [np] at hstored
  refine ruleReadsB_template find? _ _ _ ts _ _ _ type sort major heads (by omega) _ rfl
    (m.ctors[i].toConstant.translate n (familyFormals b.numUniverses)) _ _ hstored ds fd K inner ctor noArgs ?_ ?_ ?_
  · have at_i : ts[i]'(by omega) = term ns id minors[i] := by simp [ts]
    rw [at_i]; exact minor
  · rfl
  · rw [len]; exact agree

private theorem formerRead {b : Block} (m : Member) (n : Names) :
    term (declarationNames n (familyFormals b.numUniverses)) id
        (.const m.former.index (universes b.numUniverses 0)) =
      .const (n.constant m.former.index) ((familyFormals b.numUniverses).map ConLeche.Level.param) := by
  simp only [term]
  rw [rawLevels]
  rfl

theorem MinorArm.nullary {b : Block} {m : Member} (n : Names) {j : Nat} {c : Constructor}
    (count : c.numFields = 0)
    (shape : c.type = .const m.former.index (universes b.numUniverses 0)) :
    MinorArm b m n j c (directMinor (.const c.index (universes b.numUniverses b.large.toNat)) j none) := by
  refine ⟨?_, [], .const (n.constant m.former.index) ((familyFormals b.numUniverses).map ConLeche.Level.param), [],
    term (declarationNames n b.recFormals) id
      (directMinor (.const c.index (universes b.numUniverses b.large.toNat)) j none), ?_, ?_, ?_, rfl⟩
  · simp [directMinor, term, MinorHead, ConLeche.Expr.piTele, ConLeche.Expr.getAppFn]
  · rw [count]
    change ConLeche.Expr.stripPis 0 (term _ id c.type) = _
    rw [shape, formerRead]
    rfl
  · rfl
  · rw [count]; rfl

theorem MinorArm.field {b : Block} {m : Member} (n : Names) {j : Nat} {c : Constructor}
    {domain shifted : Expr} (count : c.numFields = 1)
    (shape : c.type = .pi domain (.const m.former.index (universes b.numUniverses 0)))
    (closed : Closed b.numUniverses domain)
    (shift : LInst domain (universes b.numUniverses b.large.toNat) shifted) :
    MinorArm b m n j c (directMinor (.const c.index (universes b.numUniverses b.large.toNat)) j (some shifted)) := by
  have same : term (declarationNames n b.recFormals) id shifted =
      term (declarationNames n (familyFormals b.numUniverses)) id domain := translatedShift b n id shift
  have lift (d : Nat) (k : Nat) : (term (declarationNames n (familyFormals b.numUniverses)) id domain).liftLooseBVars d k =
      term (declarationNames n (familyFormals b.numUniverses)) id domain := by
    apply ConLeche.Expr.liftLooseBVars_eq_self
    apply ConLeche.Expr.looseBVarsBounded_iff.mpr
    rw [boundedTerm, closed.2.1]
    exact Nat.zero_le _
  refine ⟨?_, [term (declarationNames n (familyFormals b.numUniverses)) id domain],
    .const (n.constant m.former.index) ((familyFormals b.numUniverses).map ConLeche.Level.param),
    [term (declarationNames n b.recFormals) id shifted],
    term (declarationNames n b.recFormals) id
      (.app (.bvar (j + 1)) (.app (.const c.index (universes b.numUniverses b.large.toNat)) (.bvar 0))),
    ?_, rfl, ?_, ?_⟩
  · simp [directMinor, term, MinorHead, ConLeche.Expr.piTele, ConLeche.Expr.getAppFn, Nat.add_comm]
  · rw [count]
    change ConLeche.Expr.stripPis 1 (term _ id c.type) = _
    rw [shape]
    simp only [term, ConLeche.Expr.stripPis, Option.map_some]
    rw [rawLevels]
    rfl
  · rw [count]
    simp [directMinor, term, ConLeche.Expr.stripPis]
  · simp [same, lift]

theorem MinorArm.recursive {b : Block} {m : Member} (n : Names) {j : Nat} {c : Constructor}
    (count : c.numFields = 1)
    (shape : let head := Expr.const m.former.index (universes b.numUniverses 0)
      c.type = .pi head head) :
    MinorArm b m n j c (directRecursiveMinor (directMajor b m)
      (.const c.index (universes b.numUniverses b.large.toNat)) j) := by
  have major : term (declarationNames n b.recFormals) id (directMajor b m) =
      .const (n.constant m.former.index) ((familyFormals b.numUniverses).map ConLeche.Level.param) := by
    simp only [directMajor, term]
    rw [selectedFormals]
    rfl
  refine ⟨?_, [.const (n.constant m.former.index) ((familyFormals b.numUniverses).map ConLeche.Level.param)],
    .const (n.constant m.former.index) ((familyFormals b.numUniverses).map ConLeche.Level.param),
    [.const (n.constant m.former.index) ((familyFormals b.numUniverses).map ConLeche.Level.param)],
    term (declarationNames n b.recFormals) id (.pi (.app (.bvar (j+1)) (.bvar 0))
      (.app (.bvar (j+2)) (.app (.const c.index (universes b.numUniverses b.large.toNat)) (.bvar 1)))),
    ?_, rfl, ?_, ?_⟩
  · simp [directRecursiveMinor, term, MinorHead, ConLeche.Expr.piTele, ConLeche.Expr.getAppFn, Nat.add_comm]
  · rw [count]
    change ConLeche.Expr.stripPis 1 (term _ id c.type) = _
    rw [shape]
    simp only [term, ConLeche.Expr.stripPis, Option.map_some]
    rw [rawLevels]
    rfl
  · rw [count]
    simp only [directRecursiveMinor, term, major, ConLeche.Expr.stripPis]
    rfl
  · simp [ConLeche.Expr.liftLooseBVars]

theorem MinorArm.ofDirect {ann before ΓR b m l j c minor} (n : Names)
    (h : DirectConstructor ann before ΓR b m l j c minor) : MinorArm b m n j c minor := by
  obtain ⟨field, kind, rfl, _⟩ := h.shape
  cases kind with
  | nullary count shape => exact MinorArm.nullary n count shape
  | field domain shifted count shape closed _ _ _ _ shift =>
    exact MinorArm.field n count shape closed shift

theorem MinorArm.ofRecursive {ann before ΓR b m l j c minor flag} (n : Names)
    (h : DirectRecursiveConstructor ann before ΓR b m l j c minor flag) : MinorArm b m n j c minor := by
  cases h with
  | ordinary step => exact MinorArm.ofDirect n step
  | recursive count shape minorShape =>
    subst minorShape
    exact MinorArm.recursive n count shape

/-- **The checker's reading rule holds at a direct nonrecursive recursor.** With the family's
own names and the constructors stored as the translation records them, every rule of the stored
recursor reads: its fields, indices, levels and parameters are the constructor's. -/
theorem DirectMember.recReads {roles ann before b m} (h : DirectMember roles ann before b m)
    (n : Names) (find? : ConLeche.Name → Option ConLeche.ConstantInfo)
    (stored : ∀ c ∈ m.ctors, find? (n.constant c.index) = some (.ctorInfo
      (c.toConstant.translate n (familyFormals b.numUniverses)) b.numParams c.numFields
      (n.constant m.former.index))) :
    ConLeche.RecReads find? (recursorInfo b m n) := by
  obtain ⟨l, minors, _, _, ⟨count, typeShape, _⟩, ctors⟩ := h.shape
  refine recReads_of_arms n h.single h.noParams minors count typeShape find? stored ?_
  intro j c minor hc hm
  exact MinorArm.ofDirect n (ctors j c minor hc hm)

/-- **The checker's reading rule holds at a direct recursive recursor.** -/
theorem DirectRecursiveMember.recReads {roles ann before b m}
    (h : DirectRecursiveMember roles ann before b m)
    (n : Names) (find? : ConLeche.Name → Option ConLeche.ConstantInfo)
    (stored : ∀ c ∈ m.ctors, find? (n.constant c.index) = some (.ctorInfo
      (c.toConstant.translate n (familyFormals b.numUniverses)) b.numParams c.numFields
      (n.constant m.former.index))) :
    ConLeche.RecReads find? (recursorInfo b m n) := by
  obtain ⟨l, minors, flags, _, _, ⟨count, typeShape, _⟩, flagCount, _, ctors⟩ := h.shape
  refine recReads_of_arms n h.single h.noParams minors count typeShape find? stored ?_
  intro j c minor hc hm
  have hj : j < m.ctors.length := (List.getElem?_eq_some_iff.mp hc).1
  have hf : j < flags.length := flagCount ▸ hj
  exact MinorArm.ofRecursive n (ctors j c minor flags[j] hc hm (List.getElem?_eq_getElem hf))

/-- **The checker's reading rule holds at an empty family's recursor**: it has no rules. -/
theorem EmptyMember.recReads {roles before b m} (h : EmptyMember roles before b m)
    (n : Names) (find? : ConLeche.Name → Option ConLeche.ConstantInfo) :
    ConLeche.RecReads find? (recursorInfo b m n) := by
  intro cv mI rP isK rules same i rl hrl
  change ConLeche.ConstantInfo.recInfo _ _ _ _ _ = .recInfo cv mI rP isK rules at same
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := ConLeche.ConstantInfo.recInfo.inj same
  simp [h.noConstructors] at hrl

/-- A recursor whose rules are listed reads once each listed rule does. -/
theorem recReads_of_rules {find? : ConLeche.Name → Option ConLeche.ConstantInfo}
    {cv : ConLeche.ConstantVal} {mI rP : Nat} {isK : Bool} {rules : List ConLeche.RecRule}
    (reads : ∀ i rl, rules[i]? = some rl → ConLeche.ruleReadsB find? cv mI rP i rl = true) :
    ConLeche.RecReads find? (.recInfo cv mI rP isK rules) := by
  intro cv' mI' rP' isK' rules' same i rl hrl
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := ConLeche.ConstantInfo.recInfo.inj same
  exact reads i rl hrl

/-- The syntactic part of `ruleReadsB`, once the constructor is fixed. -/
def firstReads (cv : ConLeche.ConstantVal) (mI rP i : Nat) (rl : ConLeche.RecRule)
    (cvj : ConLeche.ConstantVal) (cnP : Nat) : Bool :=
  match ConLeche.iotaPartsOf cv mI rP i rl, ConLeche.iotaPartsAt cvj cnP mI rP rl with
  | some p', some p =>
    p'.idx == p.idx && p'.us == p.us && p'.params == p.params &&
      ConLeche.listRel ConLeche.Expr.lvlEq p'.fieldDoms p.fieldDoms
  | _, _ => false

theorem ruleReadsB_of_firstReads {find? : ConLeche.Name → Option ConLeche.ConstantInfo}
    {cv : ConLeche.ConstantVal} {mI rP i : Nat} {rl : ConLeche.RecRule}
    {cvj : ConLeche.ConstantVal} {cnP : Nat} {a : Nat} {b : ConLeche.Name}
    (stored : find? rl.ctor = some (.ctorInfo cvj cnP a b))
    (h : firstReads cv mI rP i rl cvj cnP = true) :
    ConLeche.ruleReadsB find? cv mI rP i rl = true := by
  unfold firstReads at h
  unfold ConLeche.ruleReadsB
  split at h
  · next p' p hp' hp =>
    rw [hp', stored]
    simp only [hp]
    unfold ConLeche.iotaPartsRel
    simp only [Bool.and_eq_true, Bool.or_eq_true] at h ⊢
    exact ⟨h.1, Or.inl h.2⟩
  · exact absurd h (by simp)

theorem natRec_reads (find? : ConLeche.Name → Option ConLeche.ConstantInfo)
    (zero : find? ConLeche.natZeroName = some ConLeche.natZeroA)
    (succ : find? ConLeche.natSuccName = some ConLeche.natSuccA) :
    ConLeche.RecReads find? ConLeche.natRecA := by
  unfold ConLeche.natRecA
  apply recReads_of_rules
  intro i rl hrl
  rcases i with _ | _ | i
  · cases hrl
    exact ruleReadsB_of_firstReads (cvj := ConLeche.natZeroA.toConstantVal) zero (by decide +kernel)
  · cases hrl
    exact ruleReadsB_of_firstReads (cvj := ConLeche.natSuccA.toConstantVal) succ (by decide +kernel)
  · simp at hrl

/-- `Nat.rec` under the level-parameter name the translation gives a large recursor. -/
theorem natRecAt_reads (find? : ConLeche.Name → Option ConLeche.ConstantInfo)
    (zero : find? ConLeche.natZeroName = some ConLeche.natZeroA)
    (succ : find? ConLeche.natSuccName = some ConLeche.natSuccA) :
    ConLeche.RecReads find? (ConLeche.natRecA.atLps [motiveFormal]) := by
  unfold ConLeche.natRecA ConLeche.ConstantInfo.atLps
  simp only
  apply recReads_of_rules
  intro i rl hrl
  rcases i with _ | _ | i
  · simp only [List.map_cons, List.map_nil, List.getElem?_cons_zero, Option.some.injEq] at hrl
    subst hrl
    exact ruleReadsB_of_firstReads (cvj := ConLeche.natZeroA.toConstantVal) zero (by decide +kernel)
  · simp only [List.map_cons, List.map_nil, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq] at hrl
    subst hrl
    exact ruleReadsB_of_firstReads (cvj := ConLeche.natSuccA.toConstantVal) succ (by decide +kernel)
  · simp at hrl

theorem eqRec_reads (find? : ConLeche.Name → Option ConLeche.ConstantInfo)
    (reflStored : find? ConLeche.eqReflName = some ConLeche.eqReflA) :
    ConLeche.RecReads find? ConLeche.eqRecA := by
  unfold ConLeche.eqRecA
  apply recReads_of_rules
  intro i rl hrl
  rcases i with _ | i
  · cases hrl
    exact ruleReadsB_of_firstReads (cvj := ConLeche.eqReflA.toConstantVal) reflStored (by decide +kernel)
  · simp at hrl

/-- `Eq.rec` under the level-parameter names the translation gives a large recursor. -/
theorem eqRecAt_reads (find? : ConLeche.Name → Option ConLeche.ConstantInfo)
    (reflStored : find? ConLeche.eqReflName = some (ConLeche.eqReflA.atLps (familyFormals 1))) :
    ConLeche.RecReads find? (ConLeche.eqRecA.atLps (motiveFormal :: familyFormals 1)) := by
  unfold ConLeche.eqRecA ConLeche.ConstantInfo.atLps
  simp only
  apply recReads_of_rules
  intro i rl hrl
  rcases i with _ | i
  · simp only [List.map_cons, List.map_nil, List.getElem?_cons_zero, Option.some.injEq] at hrl
    subst hrl
    exact ruleReadsB_of_firstReads
      (cvj := (ConLeche.eqReflA.atLps (familyFormals 1)).toConstantVal) reflStored (by decide +kernel)
  · simp at hrl

/-- The Boolean-style enumeration examples' recursor reads, at any names. -/
theorem Example.Enumeration.recReads (isBool : Bool) (n : Names)
    (find? : ConLeche.Name → Option ConLeche.ConstantInfo)
    (stored : ∀ c ∈ (Example.Enumeration.exampleMember isBool).ctors, find? (n.constant c.index) =
      some (.ctorInfo (c.toConstant.translate n (familyFormals (Example.Enumeration.exampleBlock isBool).numUniverses))
        (Example.Enumeration.exampleBlock isBool).numParams c.numFields
        (n.constant (Example.Enumeration.exampleMember isBool).former.index))) :
    ConLeche.RecReads find? (recursorInfo (Example.Enumeration.exampleBlock isBool)
      (Example.Enumeration.exampleMember isBool) n) :=
  (Example.Enumeration.exampleDirectCertificate isBool (fun _ _ => none) (fun _ => none) Core.Admission.empty).recReads n find? stored
end VLean.Core.Families
