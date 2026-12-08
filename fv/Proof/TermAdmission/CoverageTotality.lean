import Proof.TermAdmission.ReservedCoverage
import Proof.TermAdmission.ListReplayShape
import Proof.TermAdmission.EqualityReuse
import Proof.TermAdmission.BooleanReuse
import Proof.Families.DeterministicOpening
import Proof.Families.DeterministicNullary
import Proof.TermAdmission.ReservedPointMatches
import Proof.StringCertificate.Coverage

set_option autoImplicit false
namespace VLean.TermAdmission
namespace CoverageTotality
open Core Core.Admission Core.Families CoreSoundness

/-! ## Points -/

def coveredPoints : List ConLeche.Name :=
  [ConLeche.Name.str .anonymous "optParam", .str .anonymous "outParam",
    .str .anonymous "semiOutParam", ConLeche.eagerReduceName, ConLeche.quotSoundName,
    ConLeche.autoParamName] ++ StructuralNatNames ++ CertificateBackedNatNames

def allowedPoints : List ConLeche.Name :=
  coveredPoints ++ ConLeche.natDivModNames ++ [ConLeche.stringOfListName, ConLeche.charOfNatName]

set_option maxRecDepth 100000 in
theorem protectedPointNames : ∀ n ∈ Reserved.protectedNames,
    ((Reserved.record n).isSome = true ∨ (Reserved.generatedPoints.lookup n).isSome = true ∨
      n = Reserved.autoParamName) → n ∈ allowedPoints := by
  decide

theorem point_covered {prior : List Declaration} {h : Reserved.History} {p : Point}
    (auth : p.name ∈ Reserved.protectedNames →
      Reserved.pointMatchesWithAutoParam (nestedBlocks prior) h p = true) :
    StringCovered (.point p) := by
  by_cases pin : p.name ∈ Reserved.protectedNames
  · have matched := auth pin
    have mem : p.name ∈ allowedPoints := by
      apply protectedPointNames _ pin
      rcases ReservedPointMatches.cases_of_matches matched with old | auto
      · simp only [Reserved.pointMatches] at old
        cases rec : Reserved.record p.name with
        | some _ => exact .inl rfl
        | none =>
          right; left
          cases gen : Reserved.generatedPoints.lookup p.name with
          | some _ => rfl
          | none =>
            exfalso
            cases value : p.value <;>
              simp [rec, value, Reserved.generatedPointMatches, gen] at old
      · exact .inr (.inr (ReservedPointMatches.auto_name auto))
    simp only [allowedPoints, List.mem_append] at mem
    rcases mem with (covered | divMod) | strings
    · exact .inl (.inl fun _ => covered)
    · exact .inl (.inr divMod)
    · rcases List.mem_cons.mp strings with eq | eq
      · exact .inr (.inl eq)
      · exact .inr (.inr (List.mem_singleton.mp eq))
  · exact .inl (.inl fun hp => (pin hp).elim)

/-! ## Generated families -/

def familyKeys (key : ConLeche.Name) (id : Reserved.FamilyIdentity) : List ConLeche.Name :=
  id.former.1 :: (id.constructors.map Prod.fst ++ [key.str "rec"])

set_option maxRecDepth 100000 in
theorem generatedKeys : Reserved.generatedFamilies.all (fun e =>
    (Reserved.familyRecord e.1).isSome ||
      (familyKeys e.1 e.2).all (fun n => !Reserved.protectedNames.contains n)) = true := by
  decide

/-! ## The recursive flag of the reserved families -/

theorem spine_of_named {n : Names} {e : Expr} {k : Nat} (h : namedPiCount (term n id e) = k) :
    ∃ z, PiTail e k z ∧ z.isPi = false := by
  obtain ⟨k', z, spine, last⟩ := ctorSpine e
  have := namedPiCount_of spine last n
  exact ⟨z, (h.symm.trans this) ▸ spine, last⟩

theorem spine_of_namedTerm {h : Reserved.History} {ps : List ConLeche.Name} {e : Expr} {k : Nat}
    (hh : namedPiCount (Reserved.namedTerm h ps e) = k) : ∃ z, PiTail e k z ∧ z.isPi = false :=
  spine_of_named (n := ⟨fun i => (h i).getD .anonymous, fun i => ps[i]?.getD .anonymous⟩) hh

theorem recursiveFields_nil {ann : Nat → Option Nat} {ΓF : Context} {b : Block} {m : Member}
    {params : List Expr} {minDepth : Nat} {motive recApplied : Expr} {ds hs cs ws rs : List Expr}
    {flag : Bool}
    (h : RecursiveFields ann ΓF b m params minDepth motive recApplied [] ds hs cs ws rs flag) :
    flag = false := by
  generalize e : ([] : List Expr) = fs at h
  cases h <;> first | rfl | simp at e

theorem recursiveConstructor_noFlag {ann ΓF ΓR b m c params prefixVars motive minor lvl erased rec}
    (h : RecursiveConstructor ann ΓF ΓR b m c params prefixVars motive minor lvl erased rec)
    {k : Nat} {z : Expr} (spine : PiTail c.type k z) (last : z.isPi = false)
    (pl : params.length = k) : rec = false := by
  obtain ⟨shifted, fields, pd, ds, ri, hyps, calls, walked, rfs, md, mt, sorts, opening, _, fieldsRec, _⟩ :=
    h.shape
  obtain ⟨_, sh, lastSh⟩ := PiTail.shiftRaw spine opening.shift last
  have len := opening.telescope.rawLength sh lastSh (appsNotPi rfl (params ++ ri))
  have none : fields = [] := by
    rw [List.length_append, pl] at len
    exact List.length_eq_zero_iff.mp (by omega)
  subst none
  exact recursiveFields_nil fieldsRec

/-- A family whose constructors have exactly as many leading binders as it has parameters
cannot be recursive. -/
theorem noRecursion {roles ann Γ Δ b m} (step : FamilyStep roles ann Γ b Δ) (one : b.members = [m])
    (several : 2 ≤ b.members.length → False)
    (spines : ∀ c ∈ m.ctors, ∃ z, PiTail c.type b.numParams z ∧ z.isPi = false) :
    b.recursive = false := by
  cases step with
  | nonrecursive _ family _ _ _ _ _ => exact family.nonrecursive
  | empty _ family _ _ _ _ => exact family.nonrecursive
  | direct _ family _ _ _ _ => exact family.nonrecursive
  | «mutual» _ family _ _ _ _ _ => exact (several family.several).elim
  | directRecursive m' family _ _ _ _ =>
    exfalso
    obtain rfl : m' = m := by
      have := family.single.symm.trans one
      exact (List.cons.inj this).1
    obtain ⟨l, minorTypes, flags, _, _, recShape, flagCount, any, rows⟩ := family.shape
    obtain ⟨flag, hflag, isTrue⟩ := List.any_eq_true.mp any
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hflag
    have jc : j < m'.ctors.length := flagCount ▸ (List.getElem?_eq_some_iff.mp hj).1
    have jm : j < minorTypes.length := recShape.minorCount ▸ jc
    have atC : m'.ctors[j]? = some m'.ctors[j] := List.getElem?_eq_getElem jc
    have atM : minorTypes[j]? = some minorTypes[j] := List.getElem?_eq_getElem jm
    have cert := rows j _ _ _ atC atM hj
    obtain rfl : flag = true := isTrue
    cases cert with
    | recursive _ typeShape =>
      obtain ⟨z, spine, last⟩ := spines _ (List.getElem_mem jc)
      rw [family.noParams] at spine
      rw [typeShape] at spine
      cases spine
      simp [Expr.isPi] at last
  | recursive m' family _ _ _ _ _ =>
    obtain rfl : m' = m := by
      have := family.single.symm.trans one
      exact (List.cons.inj this).1
    obtain ⟨result, blockLevel, params, indices, pd, id', minors, md, jd, shifted, terminal, mt, erasure,
      recursion, former, elim, nm, ne, nr, any, ctors, rec⟩ := family.shape
    rw [any]
    apply Bool.eq_false_iff.mpr
    intro bad
    obtain ⟨flag, hflag, isTrue⟩ := List.any_eq_true.mp bad
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hflag
    have jr : j < recursion.length := (List.getElem?_eq_some_iff.mp hj).1
    have jc : j < m'.ctors.length := nr ▸ jr
    have jm : j < minors.length := nm ▸ jc
    have je : j < erasure.length := ne ▸ jc
    obtain ⟨z, spine, last⟩ := spines _ (List.getElem_mem jc)
    have cert := ctors j _ _ _ _ (List.getElem?_eq_getElem jc) (List.getElem?_eq_getElem jm)
      (List.getElem?_eq_getElem je) hj
    have := recursiveConstructor_noFlag cert spine last former.paramCount
    simp [this] at isTrue

theorem eq_nonrecursive {roles ann Γ Δ h b m}
    (step : FamilyStep roles ann Γ b Δ) (one : b.members = [m])
    (name : m.former.name = ConLeche.eqName) (matched : Reserved.blockMatches h b = true) :
    b.recursive = false := by
  obtain ⟨c, ctors, _, params, _, _, ct⟩ := ReservedEquality.eqMatchShape one name matched
  refine noRecursion step one (ReservedEquality.blockMatchNotSeveral matched) ?_
  intro c' mem
  rw [ctors] at mem
  obtain rfl := List.mem_singleton.mp mem
  rw [params]
  exact spine_of_namedTerm (by rw [ct]; rfl)

theorem bool_nonrecursive {roles ann Γ Δ h b m}
    (step : FamilyStep roles ann Γ b Δ) (one : b.members = [m])
    (name : m.former.name = ConLeche.boolName) (matched : Reserved.blockMatches h b = true) :
    b.recursive = false := by
  obtain ⟨c₀, c₁, ctors, _, params, _, _, _, t₀, t₁⟩ := ReservedBoolean.matchFields one name matched
  refine noRecursion step one (ReservedEquality.blockMatchNotSeveral matched) ?_
  intro c mem
  rw [ctors] at mem
  rw [params]
  rcases List.mem_cons.mp mem with rfl | mem
  · exact spine_of_namedTerm (by rw [t₀]; rfl)
  · obtain rfl := List.mem_singleton.mp mem
    exact spine_of_namedTerm (by rw [t₁]; rfl)

/-! ### Nat and List are recursive -/

theorem naturalIdentity {prior b m}
    (one : b.members = [m]) (name : m.former.name = ConLeche.natName)
    (new : NewNames prior (.family b))
    (matched : Reserved.blockMatches (canonical prior) b = true) :
    ∃ z s, SmallBasis.NaturalIdentity b m z s := by
  obtain ⟨z,s,ctors,u,p,zn,sn,ft,zt,st⟩ := ReservedNatural.matchFields one name matched
  have noOld (i : Nat) (hit : canonical prior i = some ConLeche.natName) : False := by
    obtain ⟨d,hd,hk⟩ := List.mem_flatMap.mp (canonicalEntry hit)
    exact new _ (List.mem_map_of_mem (formerEntry one)) _ hd _ hk name
  have raw (e : Expr)
      (read : Reserved.namedTerm (ReservedNatural.localNames (canonical prior) m) [] e =
        .const ConLeche.natName []) :
      e = .const m.former.index [] := by
    cases e <;> try contradiction
    case const c ls =>
      obtain ⟨key,lvs⟩ := ConLeche.Expr.const.inj read
      by_cases same : c = m.former.index
      · rw [same,List.map_eq_nil_iff.mp lvs]
      · change ((ReservedNatural.localNames (canonical prior) m c).getD .anonymous) = ConLeche.natName at key
        rw [ReservedNatural.localNames,ite_eq_right same] at key
        cases h : canonical prior c with
        | none => rw [h] at key; contradiction
        | some a =>
          rw [h] at key
          exact (noOld c (h.trans (congrArg some key))).elim
  have form : m.former.type = .sort (.succ .zero) := by
    generalize h : m.former.type = e at ft ⊢
    cases e <;> try contradiction
    case sort k => exact congrArg Expr.sort (ReservedNatural.sourceSort h (h.symm ▸ ft))
  have successor : s.type = .pi (.const m.former.index []) (.const m.former.index []) := by
    generalize s.type = e at st ⊢
    cases e <;> try contradiction
    case pi a d =>
      obtain ⟨ha,hd⟩ := ConLeche.Expr.forallE.inj st
      rw [raw a ha,raw d hd]
  exact ⟨z,s,ctors,u,p,zn,sn,form,raw _ zt,successor⟩

theorem nat_recursive {prior Γ Δ b m}
    (step : FamilyStep (Reserved.roles (canonical prior)) (Reserved.annotations (canonical prior)) Γ b Δ)
    (one : b.members = [m]) (name : m.former.name = ConLeche.natName)
    (new : NewNames prior (.family b))
    (matched : Reserved.blockMatches (canonical prior) b = true) :
    b.recursive = true := by
  obtain ⟨z, s, ident⟩ := naturalIdentity one name new matched
  cases step with
  | directRecursive _ family _ _ _ _ => exact family.recursive
  | recursive _ family _ _ _ _ _ => exact family.recursive
  | «mutual» _ family _ _ _ _ _ =>
    exact (ReservedEquality.blockMatchNotSeveral matched family.several).elim
  | empty m' family _ _ _ _ =>
    obtain rfl : m' = m := (List.cons.inj (family.single.symm.trans one)).1
    have := family.noConstructors
    rw [ident.ctors] at this
    cases this
  | direct m' family _ _ _ _ =>
    exfalso
    obtain rfl : m' = m := (List.cons.inj (family.single.symm.trans one)).1
    obtain ⟨l, minorTypes, _, _, recShape, rows⟩ := family.shape
    have two : m'.ctors.length = 2 := by rw [ident.ctors]; rfl
    have jm : 1 < minorTypes.length := by rw [recShape.minorCount, two]; omega
    have cert := rows 1 s _ (by rw [ident.ctors]; rfl) (List.getElem?_eq_getElem jm)
    obtain ⟨field, df, _⟩ := cert.shape
    cases df with
    | nullary _ shape => rw [ident.succ] at shape; cases shape
    | field domain _ _ shape _ independent =>
      rw [ident.succ] at shape
      obtain ⟨rfl, _⟩ := Expr.pi.inj shape
      exact NaturalGeneral.occursSelf independent
  | nonrecursive m' family _ _ _ _ _ =>
    exfalso
    obtain rfl : m' = m := (List.cons.inj (family.single.symm.trans one)).1
    obtain ⟨result, blockLevel, params, indices, pd, id', minors, md, jd, shifted, terminal, mt, erasure,
      former, elim, nm, ne, rows, _⟩ := family.shape
    have two : m'.ctors.length = 2 := by rw [ident.ctors]; rfl
    have jm : 1 < minors.length := by rw [nm, two]; omega
    have je : 1 < erasure.length := by rw [ne, two]; omega
    have cert := rows 1 s _ _ (by rw [ident.ctors]; rfl) (List.getElem?_eq_getElem jm)
      (List.getElem?_eq_getElem je)
    obtain ⟨sh, fields, pds, ds, ri, md', mt', sorts, opening, _⟩ := cert.shape
    have shifted : sh = .pi (.const m'.former.index []) (.const m'.former.index []) := by
      have := opening.shift
      rw [ident.succ] at this
      exact NaturalGeneral.linstConstPi this
    have pl : params.length = 0 := former.paramCount.trans ident.params
    have tele := opening.telescope
    rw [shifted, pl] at tele
    obtain ⟨d, _, hds, _⟩ := NaturalGeneral.opensArrow tele (appsNotPi rfl _)
    exact NaturalGeneral.occursSelf (opening.independentDomains (.const m'.former.index []) (by rw [hds]; simp))

theorem list_recursive {prior Γ Δ b m}
    (earlier : Admits prior Γ) (fresh : Fresh Γ m.former.index)
    (step : FamilyStep (Reserved.roles (canonical prior)) (Reserved.annotations (canonical prior)) Γ b Δ)
    (one : b.members = [m]) (name : m.former.name = ConLeche.listName)
    (new : NewNames prior (.family b))
    (matched : Reserved.blockMatches (canonical prior) b = true) :
    b.recursive = true := by
  obtain ⟨nil, cons, ident⟩ := ReservedListShape.listIdentity one name new matched
  cases step with
  | directRecursive _ family _ _ _ _ => exact family.recursive
  | recursive _ family _ _ _ _ _ => exact family.recursive
  | «mutual» _ family _ _ _ _ _ =>
    exact (ReservedEquality.blockMatchNotSeveral matched family.several).elim
  | empty m' family _ _ _ _ =>
    obtain rfl : m' = m := (List.cons.inj (family.single.symm.trans one)).1
    have := family.noParams
    rw [ident.params] at this
    cases this
  | direct m' family _ _ _ _ =>
    obtain rfl : m' = m := (List.cons.inj (family.single.symm.trans one)).1
    have := family.noParams
    rw [ident.params] at this
    cases this
  | nonrecursive m' family _ _ _ _ _ =>
    exfalso
    obtain rfl : m' = m := (List.cons.inj (family.single.symm.trans one)).1
    obtain ⟨result, blockLevel, params, indices, pd, id', minors, md, jd, shifted, terminal, mt, erasure,
      former, elim, nm, ne, rows, _⟩ := family.shape
    have two : m'.ctors.length = 2 := by rw [ident.ctors]; rfl
    have jm : 1 < minors.length := by rw [nm, two]; omega
    have je : 1 < erasure.length := by rw [ne, two]; omega
    have cert := rows 1 cons _ _ (by rw [ident.ctors]; rfl) (List.getElem?_eq_getElem jm)
      (List.getElem?_eq_getElem je)
    obtain ⟨sh, fields, pds, ds, ri, md', mt', sorts, opening, _⟩ := cert.shape
    have levels : universes b.numUniverses b.large.toNat = [.param (0 + b.large.toNat)] := by
      rw [ident.universes]; simp [universes]
    have shape : sh = .pi (.sort (.succ (.param (0 + b.large.toNat)))) (.pi (.bvar 0)
        (.pi (.app (.const m'.former.index [.param (0 + b.large.toNat)]) (.bvar 1))
          (.app (.const m'.former.index [.param (0 + b.large.toNat)]) (.bvar 2)))) := by
      have := opening.shift
      rw [ident.consType, levels] at this
      exact ReservedListShape.linstCons this
    have pl : params.length = 1 := former.paramCount.trans ident.params
    have tele := opening.telescope
    rw [shape, pl, levels] at tele
    have plain : Reserved.annotations (canonical prior) m'.former.index ≠ some 1 := by
      rw [SmallBasis.freshFamilyAnnotations earlier fresh]; simp
    obtain ⟨d, X, d2, d3, _, hds, _⟩ := ReservedListShape.opensCons tele plain (appsNotPi rfl _)
    exact ReservedListShape.occursApp (opening.independentDomains
      (.app (.const m'.former.index [.param (0 + b.large.toNat)]) (.fvar d X)) (by rw [hds]; simp))

/-! ## Families -/

theorem familyRecord_names {name : ConLeche.Name} {id : Reserved.FamilyIdentity}
    (found : Reserved.familyRecord name = some id) :
    name = ConLeche.eqName ∨ name = ConLeche.natName ∨ name = ConLeche.boolName ∨
      name = ConLeche.listName ∨ name = ConLeche.charName ∨ name = ConLeche.stringName := by
  unfold Reserved.familyRecord at found
  dsimp only at found
  split at found
  · rename_i h; exact .inl h
  · split at found
    · rename_i _ h; exact .inr (.inl h)
    · split at found
      · rename_i _ _ h; exact .inr (.inr (.inl h))
      · split at found
        · rename_i _ _ _ h; exact .inr (.inr (.inr (.inl h)))
        · split at found
          · rename_i _ _ _ _ h; exact .inr (.inr (.inr (.inr (.inl h))))
          · split at found
            · rename_i _ _ _ _ _ h; exact .inr (.inr (.inr (.inr (.inr h))))
            · contradiction

theorem generated_unprotected {b : Block} {h : Reserved.History} {roles annotations Γ Δ}
    (step : FamilyStep roles annotations Γ b Δ) (matched : Reserved.blockMatches h b = true)
    {m : Member} (members : b.members = [m]) (info : Reserved.familyRecord m.former.name = none) :
    ∀ e ∈ b.entries, e.constant.name ∉ Reserved.protectedNames := by
  cases generated : Reserved.generatedFamilies.lookup m.former.name with
  | none => simp [Reserved.blockMatches,members,info,generated] at matched
  | some id =>
    simp [Reserved.blockMatches,members,info,generated,Reserved.matchesType] at matched
    have table := List.all_eq_true.mp generatedKeys
    obtain ⟨l,r,eq,_⟩ := List.lookup_eq_some_iff.mp generated
    have mem : (m.former.name,id) ∈ Reserved.generatedFamilies :=
      eq ▸ List.mem_append_right l (.head r)
    have disjoint := table _ mem
    simp only [info,Option.isSome_none,Bool.false_or] at disjoint
    have none_ (n : ConLeche.Name) (hn : n ∈ familyKeys m.former.name id) :
        n ∉ Reserved.protectedNames := by
      intro hp
      have := List.all_eq_true.mp disjoint n hn
      rw [List.contains_iff_mem.mpr hp] at this
      contradiction
    intro e he
    rcases singleEntries members he with rfl | ⟨j,rfl⟩ | rfl
    · exact none_ _ (List.mem_cons.mpr (.inl matched.1.1.2.1.1))
    · let j' : Fin id.constructors.length := ⟨j,Nat.lt_of_lt_of_eq j.isLt matched.1.2.symm⟩
      have pair : (m.ctors[j],id.constructors[j']) ∈ m.ctors.zip id.constructors :=
        List.mem_iff_getElem?.mpr ⟨j,List.getElem?_zip_eq_some.mpr
          ⟨List.getElem?_eq_getElem j.isLt,List.getElem?_eq_getElem j'.isLt⟩⟩
      have name := (matched.2 _ _ _ pair).1.1
      exact none_ _ (List.mem_cons.mpr (.inr (List.mem_append_left _
        (name.symm ▸ List.mem_map_of_mem (f := Prod.fst) (List.getElem_mem j'.isLt)))))
    · rw [SmallBasis.stepRecursorName step (members ▸ .head _)]
      exact none_ _ (List.mem_cons.mpr (.inr (List.mem_append_right _ (.head _))))

theorem family_covered {prior : List Declaration} {Γ Δ : Context} {b : Block}
    (earlier : Admits prior Γ) (fresh : ∀ e ∈ b.entries, Fresh Γ e.constant.index)
    (new : NewNames prior (.family b))
    (auth : ∀ e ∈ b.entries, e.constant.name ∈ Reserved.protectedNames →
      Reserved.blockMatches (canonical prior) b = true)
    (step : FamilyStep (Reserved.roles (canonical prior)) (Reserved.annotations (canonical prior)) Γ b Δ) :
    StringCovered (.family b) := by
  by_cases plain : ∀ e ∈ b.entries, e.constant.name ∉ Reserved.protectedNames
  · exact .inl (.inl (.inl plain))
  have ⟨e, he, pin⟩ : ∃ e ∈ b.entries, e.constant.name ∈ Reserved.protectedNames := by
    apply Classical.byContradiction
    intro off
    exact plain fun e he pin => off ⟨e, he, pin⟩
  have matched := auth e he pin
  cases members : b.members with
  | nil => simp [Reserved.blockMatches, members] at matched
  | cons m ms =>
    cases ms with
    | cons => simp [Reserved.blockMatches, members] at matched
    | nil =>
      have mem : m ∈ b.members := by rw [members]; exact .head _
      cases info : Reserved.familyRecord m.former.name with
      | none => exact (plain (generated_unprotected step matched members info)).elim
      | some id =>
        rcases familyRecord_names info with name | name | name | name | name | name
        · exact .inl (.inl (.inr (.inl ⟨eq_nonrecursive step members name matched, m, mem, .inl name⟩)))
        · exact .inl (.inl (.inr (.inr ⟨nat_recursive step members name new matched, m, mem, .inl name⟩)))
        · exact .inl (.inl (.inr (.inl ⟨bool_nonrecursive step members name matched, m, mem, .inr name⟩)))
        · exact .inl (.inl (.inr (.inr ⟨list_recursive earlier (fresh _ (formerEntry members)) step members name
            new matched, m, mem, .inr name⟩)))
        · exact .inr ⟨m, mem, .inr name⟩
        · exact .inr ⟨m, mem, .inl name⟩

end CoverageTotality

/-- Every admitted declaration lies in the string-certified fragment. -/
theorem admits_stringCovered {xs : List Core.Admission.Declaration} {Γ : Core.Families.Context}
    (h : Core.Admission.Admits xs Γ) : ∀ d ∈ xs, StringCovered d := by
  induction h with
  | empty => intro d hd; cases hd
  | point previous names step ih =>
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · cases step with
      | admit _ authentic => exact CoverageTotality.point_covered authentic
    · exact ih d hd
  | quotient previous names step ih =>
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact .inl (.inl trivial)
    · exact ih d hd
  | family previous fresh names authentic step ih =>
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact CoverageTotality.family_covered previous fresh names authentic step
    · exact ih d hd
  | nested previous names unprotected step ih =>
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact .inl (.inl unprotected)
    · exact ih d hd

end VLean.TermAdmission
