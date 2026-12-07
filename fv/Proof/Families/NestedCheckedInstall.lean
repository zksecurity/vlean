import Proof.Families.NestedPublicBridge
import Proof.TermAdmission.PublicNestedModel
import ConLeche.Model.IndTier
import ConLeche.Verify.Inductives.BlockShapeInv
import ConLeche.Verify.Inductives.IotaRead

/-!
# Completion lemma for an accepted nested public declaration

This is a COMPLETION lemma. It does not prove that the checker accepts the public stream
`NestedPublicBridge.records p n`, nor that the stream is readable; both are hypotheses. From an
accepted `checkDecl` of that stream at a model of the prefix it derives what the public rename
needs: the prefix is kept, the model extends with fixed-point cover and `Nat` facts, the stored
entries have the exact shape of `StoredNested`, and every stored recursor rule reads
(`NestedIotaReads`), at every model of the extended environment.

The recogniser's output is determined by the stream except for three computed readings, which
are the structural premise `ParsedNested` (and nothing else): the members' index counts, the
grouping of constructors by member, and the block's recursive flag. The rest of the alignment
(parameter count, formers, recursors with their rules) is derived from the recogniser equation.
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedCheckedInstall
open Core Core.Families Core.Families.Nested Core.Admission CoreSoundness
open ConLeche (BlockShape ConstantInfo Env)
open ConLeche.Model ConLeche.Sem
open VLean.FamilySoundness.NestedPublicBridge (records)
open VLean.TermAdmission (StoredNested NestedIotaReads Keeps)

/-! ## Splitting the public stream -/

private theorem split_recs {α : Type} (L : List α) (cv : α → ConLeche.ConstantVal) (mI rP : α → Nat)
    (isK : α → Bool) (rules : α → List ConLeche.RecRule) :
    ConLeche.blockSplitRecs (L.map fun x => ConLeche.ConstantInfo.recInfo (cv x) (mI x) (rP x) (isK x) (rules x)) =
      some (L.map fun x => (cv x,mI x,rP x,isK x,rules x)) := by
  induction L with
  | nil => rfl
  | cons x L ih => simp [ConLeche.blockSplitRecs,ih]

private def ctorTriple : ConstantInfo → ConLeche.ConstantVal × Nat × Nat
  | .ctorInfo cv nP nF _ => (cv,nP,nF)
  | _ => (default,0,0)

private theorem split_ctors (Cs rest : List ConstantInfo)
    (hC : ∀ c ∈ Cs, ∃ cv nP nF T, c = .ctorInfo cv nP nF T)
    (hrest : ∀ r ∈ rest, ∃ a b c d e, r = .recInfo a b c d e) :
    ConLeche.blockSplitCtors (Cs ++ rest) =
      (ConLeche.blockSplitRecs rest).map fun rs => (Cs.map ctorTriple,rs) := by
  induction Cs with
  | nil =>
    cases rest with
    | nil => rfl
    | cons r rest =>
      obtain ⟨a,b,c,d,e,rfl⟩ := hrest r (List.mem_cons_self ..)
      simp [ConLeche.blockSplitCtors]
  | cons x Cs ih =>
    obtain ⟨cv,nP,nF,T,rfl⟩ := hC x (List.mem_cons_self ..)
    simp only [List.cons_append,ConLeche.blockSplitCtors,
      ih (fun c hc => hC c (List.mem_cons_of_mem _ hc))]
    cases ConLeche.blockSplitRecs rest <;> rfl

private theorem split_inds {α : Type} (L : List α) (cv : α → ConLeche.ConstantVal) (caps : α → ConLeche.IndCaps)
    (rest : List ConstantInfo)
    (hrest : ∀ r ∈ rest, ∀ cv caps, r ≠ .indInfo cv caps) :
    ConLeche.blockSplit ((L.map fun x => ConstantInfo.indInfo (cv x) (caps x)) ++ rest) =
      (ConLeche.blockSplitCtors rest).map fun q => (L.map cv,q.1,q.2) := by
  induction L with
  | nil =>
    cases rest with
    | nil => rfl
    | cons r rest =>
      cases r <;> first
        | rfl
        | exact absurd rfl (hrest _ (List.mem_cons_self ..) _ _)
  | cons x L ih =>
    simp only [List.map_cons,List.cons_append,ConLeche.blockSplit,ih]
    cases ConLeche.blockSplitCtors rest <;> rfl

/-- The recogniser's first split of the public stream. -/
theorem split_records (p : PublicBlock) (n : Names) :
    ConLeche.blockSplit (records p n) =
      some (p.original.members.map (fun m => m.former.translate n (familyFormals p.original.numUniverses)),
        p.original.members.flatMap (fun m => m.ctors.map fun c =>
          (c.toConstant.translate n (familyFormals p.original.numUniverses),p.original.numParams,c.numFields)),
        p.recursors.map fun r => (r.constant.translate n p.original.recFormals,
          p.recPrefix + r.numIndices,p.recPrefix,false,
          r.rules.map fun row => ⟨n.constant row.ctor,row.numFields,.plain,
            term (declarationNames n p.original.recFormals) id row.rhs⟩)) := by
  unfold records
  rw [List.append_assoc,split_inds _ _ _ _ (by
    intro r hr
    rcases List.mem_append.mp hr with h | h
    · obtain ⟨m,_,h⟩ := List.mem_flatMap.mp h
      obtain ⟨d,_,rfl⟩ := List.mem_map.mp h
      intro _ _; simp
    · obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
      intro _ _; simp),
    split_ctors _ _ (by
      intro c hc
      obtain ⟨m,_,h⟩ := List.mem_flatMap.mp hc
      obtain ⟨d,_,rfl⟩ := List.mem_map.mp h
      exact ⟨_,_,_,_,rfl⟩) (by
      intro r hr
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp hr
      exact ⟨_,_,_,_,_,rfl⟩),
    split_recs]
  simp only [Option.map_some]
  congr 3
  simp [ctorTriple,List.map_flatMap,Function.comp_def]


/-! ## The structural premise -/

/-- The computed readings of the recogniser that the stream does not determine by itself: the
members' index counts (read off the former telescopes), the grouping of the constructors by
member (read off their result heads, forced when there is one member) and the block's
recursive flag (read off the constructor domains). Everything else the recogniser reads is
derived from its equation in `Aligned`. This is a premise of the completion lemma, to be
discharged from the certificate's shapes. -/
structure ParsedNested (p : PublicBlock) (n : Names) (shape : BlockShape) : Prop where
  nIdx : shape.members.map (·.nIdx) = p.original.members.map (·.numIndices)
  groups : shape.members.map (·.ctors) = p.original.members.map fun m => m.ctors.map fun c =>
    (c.toConstant.translate n (familyFormals p.original.numUniverses),c.numFields)
  recursive : ConLeche.blockIsRec shape = p.original.recursive

/-- The recogniser's reading of the public stream, aligned with the public block. -/
structure Aligned (p : PublicBlock) (n : Names) (shape : BlockShape) : Prop where
  nP : shape.nP = p.original.numParams
  recursive : ConLeche.blockIsRec shape = p.original.recursive
  names : shape.memberNames = p.original.members.map fun m => n.constant m.former.index
  members : ∀ (i : Nat) (m : Member), p.original.members[i]? = some m →
    ∃ ms, shape.members[i]? = some ms ∧
      ms.declared = m.former.translate n (familyFormals p.original.numUniverses) ∧ ms.cvT = ms.declared ∧
      ms.nIdx = m.numIndices ∧
      ms.ctors = m.ctors.map fun c => (c.toConstant.translate n (familyFormals p.original.numUniverses),c.numFields)
  recs : shape.recs.map (fun rc => (rc.cvR,rc.mI,rc.rP,rc.isK,rc.rules)) =
    p.recursors.map fun r => (r.constant.translate n p.original.recFormals,
      p.recPrefix + r.numIndices,p.recPrefix,false,
      r.rules.map fun row => ⟨n.constant row.ctor,row.numFields,.plain,
        term (declarationNames n p.original.recFormals) id row.rhs⟩)

private theorem map_at {α β γ : Type} (xs : List α) (ys : List β) (f : α → γ) (g : β → γ)
    (h : xs.map f = ys.map g) {i : Nat} {y : β} (hy : ys[i]? = some y) :
    ∃ x, xs[i]? = some x ∧ f x = g y := by
  have := congrArg (fun l => l[i]?) h
  simp only [List.getElem?_map,hy,Option.map_some] at this
  obtain ⟨x,hx,eq⟩ := Option.map_eq_some_iff.mp this
  exact ⟨x,hx,eq⟩

theorem aligned {p : PublicBlock} {n : Names} {shape : BlockShape}
    (hread : ConLeche.readBlock p.original.numParams (records p n) = .ok shape)
    (parsed : ParsedNested p n shape) : Aligned p n shape := by
  have decl := ConLeche.readBlock_declared hread
  obtain ⟨hnP,-,-,-,-,-,-,cvTs,cs,rs,nIdxs,hsp,hk,hrs,hnI,-,-,hmem,hrecs⟩ := ConLeche.readBlock_inv hread
  rw [split_records] at hsp
  have hsp' := Option.some.inj hsp
  simp only [Prod.mk.injEq] at hsp'
  obtain ⟨hA,-,hC⟩ := hsp'
  have hlenG : (ConLeche.blockGroups shape.memberNames shape.lps shape.nP shape.k
      (cs.map fun c => (c.1,c.2.2))).length = cvTs.length := by
    rw [ConLeche.blockGroups_length]; exact hk.symm
  obtain ⟨hcv,hid,hct⟩ := ConLeche.blockMembers_proj (cvTs := cvTs) (nIdxs := nIdxs)
    (groups := ConLeche.blockGroups shape.memberNames shape.lps shape.nP shape.k
      (cs.map fun c => (c.1,c.2.2))) (hnI.trans hk.symm) hlenG
  rw [← hmem] at hcv hid hct
  have hdecl : shape.members.map (·.declared) = cvTs := by
    rw [← hcv]
    exact List.map_congr_left fun ms hms => decl ms hms
  have hnames : shape.memberNames = p.original.members.map fun m => n.constant m.former.index := by
    have : shape.memberNames = (shape.members.map (·.cvT)).map (·.name) := by
      simp [ConLeche.BlockShape.memberNames]
    rw [this,hcv,← hA]
    simp [Constant.translate]
  refine ⟨hnP,parsed.recursive,hnames,?_,?_⟩
  · intro i m hi
    obtain ⟨ms,hms,e1⟩ := map_at shape.members p.original.members (·.declared)
      (fun m => m.former.translate n (familyFormals p.original.numUniverses)) (hdecl.trans hA.symm) hi
    obtain ⟨ms',hms',e2⟩ := map_at shape.members p.original.members (·.nIdx) (·.numIndices) parsed.nIdx hi
    obtain ⟨ms'',hms'',e3⟩ := map_at shape.members p.original.members (·.ctors) _ parsed.groups hi
    obtain rfl := Option.some.inj (hms.symm.trans hms')
    obtain rfl := Option.some.inj (hms.symm.trans hms'')
    exact ⟨ms,hms,e1,(decl ms (List.mem_of_getElem? hms)).symm,e2,e3⟩
  · rw [hrecs]
    simp only [List.map_map,Function.comp_def]
    rw [← hC]
    simp


/-! ## What the push stores -/

theorem keeps_pushDelta {E : Env} {L : List ConstantInfo} {Q : List ConLeche.ProjTable}
    (fresh : ∀ c ∈ L, E.find? c.name = none) : Keeps E (E.pushDelta L Q) := by
  intro k ci hit
  unfold ConLeche.Env.find? ConLeche.Env.pushDelta at *
  rw [List.find?_append]
  have none_ : L.reverse.find? (fun c => c.name == k) = none := by
    rw [List.find?_eq_none]
    intro c hc eq
    have hc' := List.mem_reverse.mp hc
    have := fresh c hc'
    simp only [beq_iff_eq] at eq
    unfold ConLeche.Env.find? at this
    rw [eq] at this
    rw [this] at hit
    exact nomatch hit
  rw [none_]
  exact hit

theorem find?_pushDelta_self {E : Env} {L : List ConstantInfo} {Q : List ConLeche.ProjTable}
    (nd : (L.map (·.name)).Nodup) {c : ConstantInfo} (hc : c ∈ L) :
    (E.pushDelta L Q).find? c.name = some c := by
  have inner : (⟨L.reverse,[]⟩ : Env).find? c.name = some c := by
    apply ConLeche.Model.find?_self_of_nodup
    · exact (((List.reverse_perm L).map (·.name)).nodup_iff).mpr nd
    · exact List.mem_reverse.mpr hc
  unfold ConLeche.Env.find? ConLeche.Env.pushDelta at *
  rw [List.find?_append]
  change L.reverse.find? _ = some c at inner
  rw [inner]
  rfl

theorem mem_blockRecs (p : BlockShape) {rc : ConLeche.RecShape} :
    ∀ {L : List ConLeche.RecShape}, rc ∈ L →
      ConstantInfo.recInfo rc.cvR rc.mI rc.rP rc.isK
        (rc.rules.map ({ · with fire := ConLeche.recFire p rc })) ∈ ConLeche.blockRecs p L
  | [], h => nomatch h
  | x :: rest, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (mem_blockRecs p h)


theorem familyFormals_nodup (k : Nat) : (familyFormals k).Nodup :=
  List.Pairwise.map (fun i => ConLeche.Name.num .anonymous i)
    (fun a b h e => h (by simpa using e)) List.nodup_range

theorem familyFormals_length (k : Nat) : (familyFormals k).length = k := by simp [familyFormals]

theorem recFormals_nodup (b : Block) : b.recFormals.Nodup := by
  unfold Block.recFormals
  split
  · refine List.nodup_cons.mpr ⟨?_,familyFormals_nodup _⟩
    simp [familyFormals,motiveFormal]
  · exact familyFormals_nodup _

theorem recFormals_length (b : Block) : b.recFormals.length = b.numUniverses + b.large.toNat := by
  unfold Block.recFormals
  cases h : b.large <;> simp [familyFormals_length]

theorem blockCapsAt_facts {shape : BlockShape} {i : Nat} {ms : ConLeche.MemberShape} {isRec : Bool}
    (hget : shape.members[i]? = some ms) :
    (ConLeche.blockCapsAt shape i isRec).all = shape.memberNames ∧
    (ConLeche.blockCapsAt shape i isRec).nparams = shape.nP ∧
    (ConLeche.blockCapsAt shape i isRec).nIdx = ms.nIdx ∧
    (ConLeche.blockCapsAt shape i isRec).eta = (ms.nIdx == 0 && ms.ctors.length == 1 && !isRec) ∧
    (ConLeche.blockCapsAt shape i isRec).ctors = ms.ctors.map (·.1.name) := by
  have hd : shape.members.getD i default = ms := by
    simp [List.getD_eq_getElem?_getD,hget]
  unfold ConLeche.blockCapsAt
  rw [hd]
  split
  · next c hc => simp [hc]
  · next cs nIdx hne =>
    have : ms.ctors.length ≠ 1 := by
      intro h
      obtain ⟨c,hc⟩ := List.length_eq_one_iff.mp h
      exact hne c hc
    simp [this]


/-! ## The stored entries -/

theorem stored_of_push {env env₂ : Env} {p : PublicBlock} {n : Names} {shape : BlockShape}
    {Q : List ConLeche.ProjTable} (al : Aligned p n shape)
    (nd : ((ConLeche.blockConstants shape).map (·.name)).Nodup)
    (pushed : env₂ = env.pushDelta (ConLeche.blockConstants shape) Q) :
    StoredNested n env₂ p := by
  subst pushed
  have stored {ci : ConstantInfo} (h : ci ∈ ConLeche.blockConstants shape) :
      (env.pushDelta (ConLeche.blockConstants shape) Q).find? ci.name = some ci :=
    find?_pushDelta_self nd h
  refine ⟨?_,?_,?_⟩
  · intro i m hi
    obtain ⟨ms,hms,hdecl,hcvT,hnIdx,hctors⟩ := al.members i m hi
    have mem : ConstantInfo.indInfo ms.declared (ConLeche.blockCapsAt shape i (ConLeche.blockIsRec shape)) ∈
        ConLeche.blockConstants shape := by
      unfold ConLeche.blockConstants
      refine List.mem_append_left _ (List.mem_append_left _ ?_)
      unfold ConLeche.blockFormers
      refine List.mem_map.mpr ⟨(ms.declared,i),?_,rfl⟩
      exact List.mk_mem_zipIdx_iff_getElem?.mpr (by simp [hms])
    have hit := stored mem
    have facts := blockCapsAt_facts (isRec := ConLeche.blockIsRec shape) hms
    refine ⟨ms.declared,ConLeche.blockCapsAt shape i (ConLeche.blockIsRec shape),?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · rw [← show ms.declared.name = n.constant m.former.index by rw [hdecl]; rfl]
      exact hit
    · rw [hdecl]; exact familyFormals_nodup _
    · rw [hdecl]; exact familyFormals_length _
    · rw [hdecl]; rfl
    · rw [facts.1,al.names]
    · rw [facts.2.1,al.nP]
    · rw [facts.2.2.1,hnIdx]
    · rw [facts.2.2.2.1,al.recursive,hctors,hnIdx]; simp [Member.eta]
    · rw [facts.2.2.2.2,hctors]; simp [Constant.translate]
  · intro i j m c hi hj
    obtain ⟨ms,hms,hdecl,hcvT,hnIdx,hctors⟩ := al.members i m hi
    have hcj : ms.ctors[j]? = some (c.toConstant.translate n (familyFormals p.original.numUniverses),c.numFields) := by
      rw [hctors]; simp [hj]
    have mem : ConstantInfo.ctorInfo (c.toConstant.translate n (familyFormals p.original.numUniverses))
        shape.nP c.numFields ms.cvT.name ∈ ConLeche.blockConstants shape := by
      unfold ConLeche.blockConstants
      refine List.mem_append_left _ (List.mem_append_right _ ?_)
      unfold ConLeche.blockCtors ConLeche.BlockShape.ctorGroups
      refine List.mem_flatMap.mpr ⟨(ms.cvT.name,ms.ctors),List.mem_map.mpr ⟨ms,List.mem_of_getElem? hms,rfl⟩,?_⟩
      exact List.mem_map.mpr ⟨_,List.mem_of_getElem? hcj,rfl⟩
    have hit := stored mem
    have pname : ms.cvT.name = n.constant m.former.index := by rw [hcvT,hdecl]; rfl
    refine ⟨c.toConstant.translate n (familyFormals p.original.numUniverses),shape.nP,c.numFields,ms.cvT.name,?_,?_,?_,?_,al.nP,rfl,pname⟩
    · exact hit
    · exact familyFormals_nodup _
    · exact familyFormals_length _
    · rfl
  · intro r hr
    have hmem : (r.constant.translate n p.original.recFormals,p.recPrefix + r.numIndices,p.recPrefix,false,
        r.rules.map fun row => (⟨n.constant row.ctor,row.numFields,.plain,
          term (declarationNames n p.original.recFormals) id row.rhs⟩ : ConLeche.RecRule)) ∈
        shape.recs.map (fun rc => (rc.cvR,rc.mI,rc.rP,rc.isK,rc.rules)) := by
      rw [al.recs]; exact List.mem_map_of_mem hr
    obtain ⟨rc,hrc,htuple⟩ := List.mem_map.mp hmem
    simp only [Prod.mk.injEq] at htuple
    obtain ⟨h1,h2,h3,h4,h5⟩ := htuple
    have mem := mem_blockRecs shape hrc
    have hit := stored (ci := .recInfo rc.cvR rc.mI rc.rP rc.isK
      (rc.rules.map ({ · with fire := ConLeche.recFire shape rc })))
      (List.mem_append_right _ mem)
    refine ⟨rc.cvR,rc.mI,rc.rP,rc.isK,rc.rules.map ({ · with fire := ConLeche.recFire shape rc }),?_,?_,?_,?_,h3,?_,h4,?_⟩
    · rw [h1]; rw [h1] at hit; exact hit
    · rw [h1]; exact recFormals_nodup _
    · rw [h1]; exact recFormals_length _
    · rw [h1]; rfl
    · rw [h2,h3]
    · simp only [List.map_map,Function.comp_def,h5,h1]
      simp [Constant.translate]


/-! ## The completion lemma -/

/-- The block's accepted run, read off the acceptance of the declaration at the recogniser's
reading of it. -/
theorem blockRun_of_accepted {pins : List ConLeche.NatOpPinSet} {env env₂ : Env} {p : PublicBlock}
    {n : Names} {shape : BlockShape}
    (accepted : ConLeche.checkDecl .verified (ConLeche.pureOps .verified) pins env
      (.indDecl (records p n) p.original.numParams) = .ok env₂)
    (hread : ConLeche.readBlock p.original.numParams (records p n) = .ok shape) :
    ConLeche.Semantics.BlockRun env (records p n) shape env₂ := by
  obtain ⟨-, hrun⟩ := ConLeche.Semantics.checkDeclRun_ofEnvFactsK accepted
  simp only [ConLeche.Semantics.DeclKindRun,ConLeche.Semantics.DeclIndRunDispatchK,hread] at hrun
  exact hrun

/-- **Completion, not acceptance.** Suppose con-leche accepted the public stream of the nested
block `p` at an environment `env` with a covered model and `Nat` facts, that the stream's
names are not reserved, and that the recogniser's computed readings are as in `ParsedNested`.
Then the block's run exists, the prefix is kept, the model extends the old one, the stored
entries are those of `StoredNested`, every stored recursor rule reads at every model of the new
environment, and each recursor is stored with exactly the rules the install computes
(`recFire`). Nothing here shows that the checker accepts the stream. -/
theorem nestedCompletion (V : Type _) [ConLeche.SetTheory V]
    {pins : List ConLeche.NatOpPinSet} {env env₂ : Env} {p : PublicBlock} {n : Names} {shape : BlockShape}
    (accepted : ConLeche.checkDecl .verified (ConLeche.pureOps .verified) pins env
      (.indDecl (records p n) p.original.numParams) = .ok env₂)
    (hread : ConLeche.readBlock p.original.numParams (records p n) = .ok shape)
    (parsed : ParsedNested p n shape)
    (m : EnvModel V env) (cover : LfpCover m []) (nat : NatFacts env)
    (unreserved : ∀ c ∈ records p n, ConLeche.reservedBasisNames.contains c.name = false) :
    ConLeche.Semantics.BlockRun env (records p n) shape env₂ ∧
    Keeps env env₂ ∧
    StoredNested n env₂ p ∧
    (∀ mm : EnvModel V env₂, NestedIotaReads mm n p) ∧
    (∀ rc ∈ shape.recs, env₂.find? rc.cvR.name =
      some (.recInfo rc.cvR rc.mI rc.rP rc.isK (rc.rules.map ({ · with fire := ConLeche.recFire shape rc })))) ∧
    ∃ m' : EnvModel V env₂, AgreeOn env m.M m'.M ∧ AgreeOn env m.normalize.M m'.M ∧
      LfpCover m' [] ∧ NatFacts env₂ := by
  have run := blockRun_of_accepted accepted hread
  have pushes := ConLeche.Cached.checkDecl_pushes accepted
  have fresh := ConLeche.Cached.checkDecl_fresh accepted
  simp only [ConLeche.declConstants,ConLeche.declTables,hread] at pushes fresh
  have al := aligned hread parsed
  have keep : Keeps env env₂ := by rw [pushes]; exact keeps_pushDelta fresh.2
  have stored : StoredNested n env₂ p := stored_of_push al fresh.1 pushes
  have recsRead := ConLeche.blockReadsOk_reads (ConLeche.Cached.checkDecl_blockReadsOk accepted hread)
  have fires : ∀ rc ∈ shape.recs, env₂.find? rc.cvR.name =
      some (.recInfo rc.cvR rc.mI rc.rP rc.isK (rc.rules.map ({ · with fire := ConLeche.recFire shape rc }))) := by
    intro rc hrc
    have mem : ConstantInfo.recInfo rc.cvR rc.mI rc.rP rc.isK
        (rc.rules.map ({ · with fire := ConLeche.recFire shape rc })) ∈ ConLeche.blockConstants shape :=
      List.mem_append_right _ (mem_blockRecs shape hrc)
    rw [pushes]
    exact find?_pushDelta_self fresh.1 mem
  refine ⟨run,keep,stored,?_,fires,?_⟩
  · intro mm r hr cv k pre major rules hfind i rl hrl
    obtain ⟨cv0,major0,pre0,k0,rs0,hit,-⟩ := stored.recursors r hr
    have hmem : (r.constant.translate n p.original.recFormals,p.recPrefix + r.numIndices,p.recPrefix,false,
        r.rules.map fun row => (⟨n.constant row.ctor,row.numFields,.plain,
          term (declarationNames n p.original.recFormals) id row.rhs⟩ : ConLeche.RecRule)) ∈
        shape.recs.map (fun rc => (rc.cvR,rc.mI,rc.rP,rc.isK,rc.rules)) := by
      rw [al.recs]; exact List.mem_map_of_mem hr
    obtain ⟨rc,hrc,htuple⟩ := List.mem_map.mp hmem
    simp only [Prod.mk.injEq] at htuple
    obtain ⟨h1,-⟩ := htuple
    have f := fires rc hrc
    rw [h1] at f
    have name : (r.constant.translate n p.original.recFormals).name = n.constant r.constant.index := rfl
    rw [name] at f
    have eq := Option.some.inj (hfind.symm.trans f)
    cases eq
    have reads := recsRead _ (mem_blockRecs shape hrc) _ _ _ _ _ rfl i rl hrl
    rw [h1] at reads
    exact VLean.TermAdmission.PublicIotaBridge.iotaRead_of_ruleReadsB mm reads
  · have wf := ConLeche.Semantics.blockRun_envWF m.wf run
    obtain ⟨m',ag,cov,nat'⟩ := (indTier (V := V)).install m.normalize m.normalize_offBase
      (cover.ofLfpBlocks m.normalize_lfpBlocks) nat hread unreserved run wf
    exact ⟨m',fun k hk => (m.normalize_agree k hk).trans (ag k hk),ag,cov,nat'⟩

end VLean.FamilySoundness.NestedCheckedInstall
