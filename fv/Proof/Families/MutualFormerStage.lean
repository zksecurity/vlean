import Proof.Families.MutualBlock
import Proof.Families.CandidateStage
import ConLeche.Model.Inductives.BlockFormers

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel
open ConLeche.SetTheory ConLeche.SetTheory.Tower

variable {V : Type _} [ConLeche.SetTheory V]

/-- The declared formers of a mutual block, in declaration order. -/
def mutualDeclared (b : Block) (n : Names) : List ConLeche.ConstantVal :=
  b.members.map fun member => member.former.translate n (familyFormals b.numUniverses)

theorem mutualBlock_declared (b : Block) (n : Names) (normalized : Nat → ConLeche.Expr)
    (result : ConLeche.Level) :
    (mutualBlock b n normalized result).members.map (·.declared) = mutualDeclared b n := by
  simp only [mutualBlock,mutualDeclared,List.map_map]
  conv => rhs; rw [← List.zipIdx_map_fst 0 b.members]
  rw [List.map_map]
  rfl

theorem mutualBlock_declaredMemberNames (b : Block) (n : Names) (normalized : Nat → ConLeche.Expr)
    (result : ConLeche.Level) :
    (mutualBlock b n normalized result).memberNames =
      b.members.map fun member => n.constant member.former.index := by
  change List.map _ (mutualBlock b n normalized result).members = _
  simp only [mutualBlock,List.map_map]
  conv => rhs; rw [← List.zipIdx_map_fst 0 b.members]
  rw [List.map_map]
  rfl

theorem mutualDeclared_names (b : Block) (n : Names) :
    (mutualDeclared b n).map (·.name) = b.members.map fun member => n.constant member.former.index := by
  simp [mutualDeclared,Constant.translate,Function.comp_def]

theorem mutualDeclared_getElem? (b : Block) (n : Names) {i : Nat} (h : i < b.members.length) :
    (mutualDeclared b n)[i]? = some (b.members[i].former.translate n (familyFormals b.numUniverses)) := by
  simp [mutualDeclared,h]

theorem mutualDeclared_read {b : Block} {n : Names} {j : Nat} {cv : ConLeche.ConstantVal}
    (h : (mutualDeclared b n)[j]? = some cv) :
    ∃ hj : j < b.members.length, cv = b.members[j].former.translate n (familyFormals b.numUniverses) := by
  simp only [mutualDeclared,List.getElem?_map] at h
  obtain ⟨member,hm,rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨hj,rfl⟩ := List.getElem?_eq_some_iff.mp hm
  exact ⟨hj,rfl⟩

theorem mutualBlock_declaredAt (b : Block) (n : Names) (normalized : Nat → ConLeche.Expr)
    (result : ConLeche.Level) {j : Nat} (hj : j < b.members.length) :
    ((mutualBlock b n normalized result).members.getD j default).declared =
      b.members[j].former.translate n (familyFormals b.numUniverses) := by
  have at_ := mutualBlock_memberAt b n normalized result ⟨j,hj⟩
  change (mutualBlock b n normalized result).members.getD j default = _ at at_
  rw [at_]
  rfl

theorem consBlockInds_tables (p : ConLeche.BlockShape) (isRec : Bool) :
    ∀ (rest : List ConLeche.ConstantVal) (i : Nat) (env : ConLeche.Env),
      (ConLeche.consBlockInds p isRec rest i env).tables = env.tables
  | [], _, _ => rfl
  | _ :: rest, i, _ => consBlockInds_tables p isRec rest (i + 1) _

/-- The formers' conses as a list: each declared former with the
capability record of its position, member 0 deepest. -/
theorem consBlockInds_consts (p : ConLeche.BlockShape) (isRec : Bool) :
    ∀ (rest : List ConLeche.ConstantVal) (i : Nat) (env : ConLeche.Env),
      (ConLeche.consBlockInds p isRec rest i env).consts =
        ((rest.zipIdx i).map fun (cv,j) => ConLeche.ConstantInfo.indInfo cv (ConLeche.blockCapsAt p j isRec)).reverse ++
          env.consts
  | [], _, _ => rfl
  | cv :: rest, i, env => by
    rw [ConLeche.consBlockInds,consBlockInds_consts p isRec rest (i + 1)]
    simp

/-- One member's former, consed at its block position onto any
well-formed environment that resolves its type. -/
theorem mutualFormerConsWF {Γ : Context} {b : Block} {member : Member} {n : Names}
    (formed : ∃ u, HasSort Γ member.former.type u) (closed : Closed b.numUniverses member.former.type)
    (p : ConLeche.BlockShape) (j : Nat) (isRec : Bool)
    (declared : (p.members.getD j default).declared = member.former.translate n (familyFormals b.numUniverses))
    (lit : ConLeche.litGuardNames.contains (n.constant member.former.index) = false)
    {env : ConLeche.Env} (wf : ConLeche.EnvWF env)
    (res : (member.former.translate n (familyFormals b.numUniverses)).type.constsResolve env = true) :
    ConLeche.EnvWF (env.consC (.indInfo (member.former.translate n (familyFormals b.numUniverses))
      (ConLeche.blockCapsAt p j isRec))) := by
  have _ := formed
  let cv := member.former.translate n (familyFormals b.numUniverses)
  let c := ConLeche.ConstantInfo.indInfo cv (ConLeche.blockCapsAt p j isRec)
  have nr : ∀ a b d e f, c ≠ .recInfo a b d e f := fun _ _ _ _ _ h => nomatch h
  have nc : ∀ a b d e, c ≠ .ctorInfo a b d e := fun _ _ _ _ h => nomatch h
  have noVar : ∀ (n : Names) (t : Expr), t.fvb = 0 → (term n id t).hasFvar = false := by
    intro n t
    induction t <;> simp_all [Expr.fvb,term,ConLeche.Expr.hasFvar]
  have bounded : (term (declarationNames n (familyFormals b.numUniverses)) id member.former.type).looseBVarsBounded 0 = true := by
    apply ConLeche.Expr.looseBVarsBounded_iff.mpr
    rw [boundedTerm,closed.2.1]
    exact Nat.le_refl _
  have defined := templateLevels n (familyFormals b.numUniverses) member.former.type
    (by simpa [familyFormals] using closed.2.2)
  apply ConLeche.EnvWF.cons (ConLeche.litShapeOk_of_not_lit (c := c) lit) wf _
    _ (.of_not_ctor nc) (.of_not_rec nr)
  · unfold ConLeche.ConstWF
    exact ⟨noVar _ _ closed.1,defined,ConLeche.Expr.constsResolve_mono res,bounded,
      (fun _ _ _ h => nomatch h),(fun _ _ _ _ _ h => nomatch h)⟩
  · intro cv' caps' h
    change ConLeche.ConstantInfo.indInfo _ _ = .indInfo cv' caps' at h
    cases h
    change (ConLeche.blockCapsAt p j isRec).neverZero = true → (ConLeche.formerZ cv).isNever = true
    rw [show cv = (p.members.getD j default).declared from declared.symm]
    exact fun yes => (ConLeche.blockCapsAt_neverZero p j isRec).symm.trans yes

/-- **The formers of a mutual block, staged together.** Every member's
former is consed in declaration order (`consBlockInds`, member 0
deepest) with its capability record, and read at the given leaf `L i`.
The only semantic obligation is that each leaf lies in its member's
declared type at the pre-block model; no closure of the
least-fixed-point operator is assumed. -/
theorem installMutualFormers {Γ : Context} {b : Block} {roles : Roles} (n : Names)
    (normalized : Nat → ConLeche.Expr) (result : ConLeche.Level)
    (formed : ∀ member ∈ b.members, ∃ u, HasSort Γ member.former.type u)
    (closed : ∀ member ∈ b.members, Closed b.numUniverses member.former.type)
    {E : ConLeche.Env} (m : EnvModel V E)
    (ag : CoreSoundness.Agreements Γ.1 Γ.2 n E) (owners : OwnersTyped Γ)
    (freshIndices : ∀ e ∈ b.entries, Admission.Fresh Γ e.constant.index)
    (noRole : ∀ e ∈ b.entries, roles b e.position = none)
    (distinct : (b.members.map fun member => n.constant member.former.index).Nodup)
    (fresh : ∀ member ∈ b.members, E.find? (n.constant member.former.index) = none)
    (ordinary : ∀ member ∈ b.members,
      ConLeche.reservedBasisNames.contains (n.constant member.former.index) = false)
    (literal : ∀ member ∈ b.members,
      ConLeche.litGuardNames.contains (n.constant member.former.index) = false)
    (operation : ∀ member ∈ b.members, ConLeche.natOpName (n.constant member.former.index) = false)
    (off : OffBase E m.M) (cover : LfpCover m [])
    (L : Nat → List Nat → V)
    (inhabits : ∀ (i : Nat) (h : i < b.members.length) (vs : List Nat), vs.length = b.numUniverses →
      L i vs ∈ˢ evalS m.M (ConLeche.Level.assign (familyFormals b.numUniverses) vs)
        (b.members[i].former.translate n (familyFormals b.numUniverses)).type) :
    let p := mutualBlock b n normalized result
    let EF := ConLeche.consBlockInds p b.recursive (mutualDeclared b n) 0 E
    let ΓF := withTypes Γ b roles b.formers
    ∃ mF : EnvModel V EF, AgreeOn E m.M mF.M ∧ mF.lfpBlocks = m.lfpBlocks ∧ OffBase EF mF.M ∧
      LfpCover mF p.memberNames ∧ CoreSoundness.Agreements ΓF.1 ΓF.2 n EF ∧
      ∀ (i : Nat) (h : i < b.members.length),
        EF.find? (n.constant b.members[i].former.index) =
          some (.indInfo (b.members[i].former.translate n (familyFormals b.numUniverses))
            (ConLeche.blockCapsAt p i b.recursive)) ∧
        mF.M (n.constant b.members[i].former.index) = L i := by
  intro p EF ΓF
  have agF := agreementsAtFormals ag (familyFormals b.numUniverses)
  have ndDecl : ((mutualDeclared b n).map (·.name)).Nodup := by
    rw [mutualDeclared_names]; exact distinct
  have resolves : ∀ (j : Nat) (cv : ConLeche.ConstantVal), (mutualDeclared b n)[j]? = some cv →
      cv.type.constsResolve E = true := by
    intro j cv h
    obtain ⟨hj,rfl⟩ := mutualDeclared_read h
    have mem := List.getElem_mem hj
    obtain ⟨_,_,check,_⟩ := formed _ mem
    exact closedCheckResolves m agF.environment check (closed _ mem).1
  obtain ⟨mF,agree,blocks,offF,coverF,values⟩ := consBlockInds_leaves p b.recursive m L ndDecl
    (fun j cv h => by obtain ⟨hj,rfl⟩ := mutualDeclared_read h; exact ordinary _ (List.getElem_mem hj))
    (fun j cv h => by obtain ⟨hj,rfl⟩ := mutualDeclared_read h; exact operation _ (List.getElem_mem hj))
    resolves
    (fun j cv h vs len => by
      obtain ⟨hj,rfl⟩ := mutualDeclared_read h
      have mem := List.getElem_mem hj
      obtain ⟨_,sort⟩ := formed _ mem
      exact ⟨sort.closedDenotation m agF (closed _ mem) _,
        inhabits j hj vs (by simpa [Constant.translate,familyFormals] using len)⟩)
    (fun j cv h env' wf' res' => by
      obtain ⟨hj,rfl⟩ := mutualDeclared_read h
      have mem := List.getElem_mem hj
      exact mutualFormerConsWF (formed _ mem) (closed _ mem) p j b.recursive
        (mutualBlock_declaredAt b n normalized result hj) (literal _ mem) wf' res')
    (mutualDeclared b n) 0 E m [] (fun j => by rw [Nat.zero_add]) resolves
    (fun j cv _ h => by obtain ⟨hj,rfl⟩ := mutualDeclared_read h; exact fresh _ (List.getElem_mem hj))
    (fun _ _ => rfl) (fun _ h => h) off cover
  have found : ∀ (i : Nat) (h : i < b.members.length),
      EF.find? (n.constant b.members[i].former.index) =
        some (.indInfo (b.members[i].former.translate n (familyFormals b.numUniverses))
          (ConLeche.blockCapsAt p i b.recursive)) := by
    intro i h
    have hit := consBlockInds_find_self p b.recursive (mutualDeclared b n) 0 E ndDecl i _
      (mutualDeclared_getElem? b n h)
    rw [Nat.zero_add] at hit
    exact hit
  -- Earlier facts read through the conses, which only add fresh names.
  have kept : ∀ c, (E.find? (n.constant c)).isSome = true → EF.find? (n.constant c) = E.find? (n.constant c) := by
    intro c hit
    apply ConLeche.Semantics.consBlockInds_find?_of_ne
    intro cv hcv eq
    simp only [mutualDeclared,List.mem_map] at hcv
    obtain ⟨member,mem,rfl⟩ := hcv
    change n.constant member.former.index = n.constant c at eq
    rw [← eq,fresh _ mem] at hit
    contradiction
  have stored {c} (ht : HasType Γ c) : (E.find? (n.constant c)).isSome = true := by
    obtain ⟨u,t,q,h⟩ := ht
    obtain ⟨_,hit,_⟩ := ag.environment.typeLookup _ _ _ _ h
    exact Option.isSome_iff_exists.mpr ⟨_,hit⟩
  have scope : PublicationScope Γ.1 Γ.2 fun c => (E.find? (n.constant c)).isSome = true :=
    ⟨fun _ _ _ _ h => stored (owners.constType _ _ _ _ h),fun _ _ _ h => stored (owners.constValue _ _ _ h),
     fun _ _ _ _ h => stored (owners.recData _ _ _ _ h),fun _ _ _ h => (owners.ctorOf _ _ _ h).imp stored stored,
     fun _ _ _ _ _ h => stored (owners.indData _ _ _ _ _ h),fun _ _ _ _ h => stored (owners.ctorData _ _ _ _ h),
     fun _ _ _ h => stored (owners.recK _ _ _ h),fun _ _ _ _ _ h => (owners.recItem _ _ _ _ _ h).imp stored stored⟩
  have prior : CoreSoundness.Agreements Γ.1 Γ.2 n EF :=
    preserveAgreements ag scope kept (fun c hit => by
      simp only [ConLeche.Env.findTable?,kept c hit,EF,consBlockInds_tables])
  refine ⟨mF,agree,blocks,offF,?_,?_,fun i h => ⟨found i h,?_⟩⟩
  · rw [List.nil_append,mutualDeclared_names,← mutualBlock_declaredMemberNames b n normalized result] at coverF
    exact coverF
  · apply stagedAgreements prior owners (fun e he => List.mem_append_left _ (List.mem_append_left _ he))
      freshIndices noRole
    intro e he
    simp only [Block.formers,List.mem_map] at he
    obtain ⟨⟨member,i⟩,hmem,rfl⟩ := he
    obtain ⟨hi,eq⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hmem)
    simp only at hi eq
    subst eq
    exact ⟨_,found i hi,
      by simp [Constant.translate,familyFormals,ConLeche.ConstantInfo.toConstantVal],
      familyFormalsDistinct _,rfl⟩
  · exact values i _ (Nat.zero_le _) (by simpa [mutualDeclared] using h) (mutualDeclared_getElem? b n h)

end VLean.Core.Families
