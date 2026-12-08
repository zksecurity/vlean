import Proof.Families.NestedTypedWalkRows

/-!
# The seeds, walked from typed frame certificates

After the root frame, the check walks every outside class (`nestSeeds`). A `SeedCertTyped` supplies,
per seed, the container instance's type (`NestInstLit`), the parameter count and a typed frame walk
(`TypedWalk`, rows with `P`) within the seed's fuel; the walk's typing, normalization and key
judgments are proof-side run interfaces, proved once per concrete judgment. `nestSeeds_typedRows`
shows the seeds run from every state with empty active list whose rows satisfy `P`, keeping `P`.
-/

set_option autoImplicit false
namespace VLean.Families.NestedTypedSeeds
open ConLeche VLean.Families.NestedLiteralKeys VLean.Families.NestedLiteralWalk
  VLean.Families.NestedLiteralWalkRows VLean.FamilySoundness.NestedInferredStages
  VLean.FamilySoundness.NestedTypedWalk VLean.FamilySoundness.NestedTypedWalkRows

/-- The walk stack of a seed (no enclosing frames) is empty. -/
theorem nestWalkStack_nil (ctx : NestCtx) (ds : List ConLeche.Expr) : nestWalkStack ctx [] ds = [] := by
  unfold nestWalkStack
  split <;> rfl

/-- **The literal certificate of one seed.** -/
def SeedCertTyped (Ty : Typing) (NF : Normalization) (KT : KeyTyping) (P : NestCtorNf → Prop) (env : Env) (ctx : NestCtx) (s : NestKey × Nat) : Prop :=
  ∃ (nI : Nat) (cty : ConLeche.Expr) (n : Nat) (grp : List (Name × ConLeche.Expr)),
    NestInstLit ctx (ctx.hiAt 0) s.1 nI cty ∧ s.1.ds.length = s.2 ∧
    TypedWalk Ty NF KT P env ctx n (.frame [] [] s.1.lvls s.1.ds grp) ∧
    (grp.headD default).1 = s.1.cname ∧
    n ≤ s.1.ds.foldl (fun a d => max a (whnfWalkFuel d)) fuelSlack

/-- **The seeds run on their literal certificates**, from every state with empty active list
whose rows satisfy `P`, and keep `P`. -/
theorem nestSeeds_typedRows {Ty : Typing} {NF : Normalization} {KT : KeyTyping}
    (typed : TypingRun Ty) (normal : NormalizationRun NF) (keys : KeyTypingRun KT)
    {P : NestCtorNf → Prop} {env : Env} {ctx : NestCtx}
    (seeds : List (NestKey × Nat)) :
    ∀ (st : NestState), RInvP P st [] →
      (∀ s ∈ seeds, SeedCertTyped Ty NF KT P env ctx s) →
      ∃ st', nestSeeds (pureOps .verified) env ctx seeds st = .ok st' ∧ RInvP P st' [] := by
  induction seeds with
  | nil => intro st hI _; exact ⟨st, rfl, hI⟩
  | cons s ks ih =>
    intro st hI hall
    obtain ⟨key, nPc⟩ := s
    obtain ⟨nI, cty, n, grp, hnI, hnPc, hfr, hhead, hn⟩ := hall (key, nPc) List.mem_cons_self
    have hrun := typedWalk_run typed normal keys hfr
    have hfr' : TypedWalk Ty NF KT P env ctx n
        (.frame [] (nestWalkStack ctx [] key.ds) key.lvls key.ds grp) := by
      rw [nestWalkStack_nil]; exact hfr
    have hFR : FrameRunP P (pureOps .verified) env ctx
        (nestPos (pureOps .verified) env ctx
          (key.ds.foldl (fun a d => max a (whnfWalkFuel d)) fuelSlack)) [] (nestWalkStack ctx [] key.ds)
        key.lvls key.ds grp := by
      rw [nestWalkStack_nil]
      exact hrun _ hn
    have hnew := newOkTyped_of hfr' hhead hFR
    have hnI' : nestInstType (m := CheckM) ctx (pureOps .verified) env (ctx.hiAt ([] : List NestHole).length)
        ⟨key.cname, key.lvls, key.ds⟩ = .ok (nI, cty) := hnI.run _ env
    have hact : (⟨key.cname, key.lvls, key.ds⟩ : NestKey) ∉ ([] : List NestKey) := by simp
    obtain ⟨k, st₁, hk, -, hI₁⟩ := nestContKey_okP (P := P) (kb := 0) (c := key.cname)
      (us := key.lvls) (ds := key.ds) (nPc := nPc) (nI := nI) (cty := cty) hI hnPc hnI' hact hnew
    obtain ⟨st', hs, hI'⟩ := ih st₁ hI₁ (fun s' hs' => hall s' (List.mem_cons_of_mem _ hs'))
    refine ⟨st', ?_, hI'⟩
    show (do
      let F := key.ds.foldl (fun a d => max a (whnfWalkFuel d)) fuelSlack
      let (_, cty) ← nestInstType ctx (pureOps .verified) env (ctx.hiAt 0) key
      let (_, st) ← nestContKey ctx (pureOps .verified) env
        (nestPos (pureOps .verified) env ctx F) [] 0 key.cname key.lvls key.ds nPc cty st
      nestSeeds (pureOps .verified) env ctx ks st) = .ok st'
    have h1 : nestInstType ctx (pureOps .verified) env (ctx.hiAt 0) key = .ok (nI, cty) :=
      hnI.run _ env
    simp only [h1, bind, Except.bind]
    rw [hk]
    simp only []
    exact hs

/-! ## The root's outputs, member by member -/

/-- **The root's outputs from a literal walk**: the check succeeds, its table keeps `P`, and for
every member's constructor the recorded kinds and normal form are the derivation's, with the
telescope's sub-walk and the constructor's own row (`P`). -/
theorem nestedBlockPositivity_typedOutputs {Ty : Typing} {NF : Normalization} {KT : KeyTyping}
    (typed : TypingRun Ty) (normal : NormalizationRun NF) (keys : KeyTypingRun KT)
    {P : NestCtorNf → Prop} {env : Env} {ctx : NestCtx}
    {holes : List ConLeche.Expr} (hh : nestHoles ctx = some holes)
    {ctorss : List (List (ConstantVal × Nat))}
    (hunif : ∀ cs ∈ ctorss, ∀ ctor ∈ cs, nestUniformOk ctx ctor.1 = true)
    (hall : ∀ cs ∈ ctorss, ∃ n, (∀ x ∈ cs, ∀ crest,
        nestCrest ctx.names (ctx.lps.map .param) ctx.params holes
          (x.1.type.instantiateLevelParams x.1.levelParams (ctx.lps.map .param)) = some crest →
        n ≤ whnfWalkFuel crest) ∧
      TypedWalk Ty NF KT P env ctx n (.ctors [] [] (ctx.hiAt 0) (ctx.lps.map .param) ctx.params
        ctx.names holes cs)) :
    ∃ r : NestedPositivity, nestedBlockPositivity (pureOps .verified) env ctx ctorss = .ok r ∧
      (∀ e ∈ r.ctorNfs.toList, P e) ∧
      ∀ (c : Nat) (cs : List (ConstantVal × Nat)) (j : Nat) (ctor : ConstantVal × Nat),
        ctorss[c]? = some cs → cs[j]? = some ctor →
        ∃ (crest : ConLeche.Expr) (m : Nat) (ks : List NestFieldKind) (nds : List ConLeche.Expr) (cur : ConLeche.Expr),
          nestCrest ctx.names (ctx.lps.map .param) ctx.params holes
            (ctor.1.type.instantiateLevelParams ctor.1.levelParams (ctx.lps.map .param))
            = some crest ∧
          TypedWalk Ty NF KT P env ctx m (.tele [] [] (ctx.hiAt 0) ctor.2 0 crest ks nds cur) ∧
          (∃ kc, r.kinds[c]? = some kc ∧ kc[j]? = some ks) ∧
          (∃ nc, r.normals[c]? = some nc ∧ nc[j]? = some (closeTelescope nds (ctx.hiAt 0) cur)) ∧
          P (nestCtorNf ctx [] (ctx.hiAt 0) (ctx.lps.map .param) ctx.params ctor.1 nds cur) := by
  obtain ⟨outs, st', h, hI, hol, hosl, houts⟩ := nestRoot_typedRows typed normal keys (P := P) (env := env)
    (ctx := ctx) (holes := holes) ctorss {} ⟨rfl, fun e he => by simp at he⟩ hall
  have hU : nestUniform (m := CheckM) ctx ctorss = .ok () := by
    unfold nestUniform
    rw [(List.findSome?_eq_none_iff).mpr fun cs hcs =>
      List.find?_eq_none.mpr fun ctor hctor => by simp [hunif cs hcs ctor hctor]]
    rfl
  refine ⟨⟨st'.keys, outs.map (·.map (·.1)), outs.map (·.map (·.2)), st'.ctorNfs⟩, ?_, hI.2, ?_⟩
  · simp only [nestedBlockPositivity, bind, Except.bind, hh, unwrapOr, pure, Except.pure, hU, h]
  · intro c cs j ctor hc hj
    have hcl : c < ctorss.length := (List.getElem?_eq_some_iff.mp hc).1
    obtain ⟨os, ho⟩ : ∃ os, outs[c]? = some os :=
      ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have hlen := hosl c cs os hc ho
    have hjl : j < cs.length := (List.getElem?_eq_some_iff.mp hj).1
    obtain ⟨o, hoj⟩ : ∃ o, os[j]? = some o := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨crest, m, ks, nds, cur, hcrest, htele, hk, hn, hrow⟩ := houts c cs os hc ho j ctor o hj hoj
    refine ⟨crest, m, ks, nds, cur, hcrest, htele, ⟨os.map (·.1), ?_, ?_⟩,
      ⟨os.map (·.2), ?_, ?_⟩, hrow⟩
    · simp [List.getElem?_map, ho]
    · simp [List.getElem?_map, hoj, hk]
    · simp [List.getElem?_map, ho]
    · simp [List.getElem?_map, hoj, hn]

end VLean.Families.NestedTypedSeeds
