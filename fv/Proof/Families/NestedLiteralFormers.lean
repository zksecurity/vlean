import Proof.Families.NestedLiteralConstant

/-!
The first stage of a block's installation, from literal syntax and typing alone: every member's former
passes the constant check and the telescope reading, the members' parameter locals are one list, and
their result sorts are one sort. No pure checker operation is run by a premise; the stage's run is
derived from the guards, the literal typing and the literal telescope readings.
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedLiteralFormers
open ConLeche VLean.FamilySoundness.NestedLiteralInference

theorem defeq_self (mode : CheckMode) (eager : Bool) (env : Env) (d : Nat) (e : Expr) :
    isDefEqCore mode eager env d e e = .ok true := by
  rw [isDefEqCore_unfold]
  simp only [defeqBody,beq_self_eq_true,ite_true]
  rfl

/-- One member's former, from its guards, literal typing and literal telescope. -/
theorem checkBlockTele_of_literal {env : Env} {nP : Nat} {ms : MemberShape} {s u : Level}
    (guards : ConstantSyntax env ms.cvT) (typed : LiteralInfer env 0 ms.cvT.type (.sort u))
    (strip : ∃ ds, ms.cvT.type.stripPis (nP + ms.nIdx) = some (ds, .sort s)) :
    checkBlockTele (pureOps .verified) env nP ms = .ok (ms.cvT, s) := by
  have constant : checkConstantVal (pureOps .verified) env ms.cvT = .ok () := by
    rw [← checkConstantValF_eq]
    exact checkConstantValF_of_literal guards typed
  obtain ⟨ds, hs⟩ := strip
  simp [checkBlockTele, constant, checkSumTele, hs, unwrapOr, bind, Except.bind, pure, Except.pure]

theorem checkBlockTeles_of_literal {env : Env} {nP : Nat} {s : Level} :
    ∀ (ms : List MemberShape),
      (∀ m ∈ ms, ConstantSyntax env m.cvT) →
      (∀ m ∈ ms, ∃ u, LiteralInfer env 0 m.cvT.type (.sort u)) →
      (∀ m ∈ ms, ∃ ds, m.cvT.type.stripPis (nP + m.nIdx) = some (ds, .sort s)) →
      checkBlockTeles (pureOps .verified) env nP ms = .ok (ms.map fun m => (m.cvT, s))
  | [], _, _, _ => rfl
  | m :: rest, g, t, st => by
    obtain ⟨u, hu⟩ := t m (List.mem_cons_self ..)
    have head := checkBlockTele_of_literal (g m (List.mem_cons_self ..)) hu (st m (List.mem_cons_self ..))
    have tail := checkBlockTeles_of_literal rest (fun x hx => g x (List.mem_cons_of_mem _ hx))
      (fun x hx => t x (List.mem_cons_of_mem _ hx)) (fun x hx => st x (List.mem_cons_of_mem _ hx))
    simp [checkBlockTeles, head, tail, bind, Except.bind, pure, Except.pure]

theorem checkBlockDomsAt_self {env : Env} {off : Nat} (ps : List Expr) :
    ∀ j, j ≤ ps.length →
      checkBlockDomsAt (pureOps .verified) env off ps (ps.map Expr.fvarTypeD) j = .ok ()
  | 0, _ => rfl
  | j + 1, h => by
    have hj : j < ps.length := h
    have ih := checkBlockDomsAt_self (env := env) (off := off) ps j (by omega)
    have hd : ∀ a : Expr, (pureOps .verified).isDefEq env (off + j) a a = .ok true :=
      fun a => defeq_self .verified false env (off + j) a
    have hget : (ps.map Expr.fvarTypeD)[j]? = some ps[j].fvarTypeD := by simp [hj]
    unfold checkBlockDomsAt
    simp only [unwrapOr, List.getElem?_eq_getElem hj, hget, bind, Except.bind, hd, pure, Except.pure, ih]
    rfl

/-- Members opened at one list of parameter locals agree on them, and equal sorts agree. -/
theorem checkBlockAgree_of_literal {env : Env} {nP : Nat} {cvTa0 : ConstantVal} {s : Level}
    {ps : List Expr} {body0 : Expr} (hps : ps.length = nP)
    (open0 : openPisAtFvars nP cvTa0.type 0 = some (ps, body0)) :
    ∀ (cvs : List ConstantVal),
      (∀ cv ∈ cvs, ∃ body, openPisAtFvars nP cv.type 0 = some (ps, body)) →
      checkBlockAgree (pureOps .verified) env nP cvTa0 s (cvs.map fun cv => (cv, s)) = .ok ()
  | [], _ => rfl
  | cv :: rest, h => by
    obtain ⟨body, hb⟩ := h cv (List.mem_cons_self ..)
    have tail := checkBlockAgree_of_literal (env := env) (s := s) hps open0 rest (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have lev : Level.isEquiv s s = some true := Level.isEquiv_of_beq (by simp)
    have doms := checkBlockDomsAt_self (env := env) (off := 0) ps nP (by omega)
    simp only [List.map_cons, checkBlockAgree, unwrapOr, open0, hb, bind, Except.bind, pure,
      Except.pure, beq_self_eq_true, ite_true, doms, liftFueled, lev]
    simpa [checkBlockAgree, unwrapOr, open0, hb, bind, Except.bind, pure, Except.pure, doms, liftFueled, lev]
      using tail

/-- **The formers' stage, from literal syntax and typing.** Every member of a nonempty block has the
declaration guards and literal typing of its former, a literal telescope of its parameters and
indices ending in the one common sort `s`, and opens at the one list `ps` of parameter locals.
Then the actual stage `checkBlockInds` succeeds, installing the formers at the common sort. -/
theorem checkBlockInds_of_literal {env : Env} {p : BlockShape} {isRec : Bool} {s : Level}
    {ms0 : MemberShape} {rest : List MemberShape} (hmem : p.members = ms0 :: rest)
    (guards : ∀ ms ∈ p.members, ConstantSyntax env ms.cvT)
    (typed : ∀ ms ∈ p.members, ∃ u, LiteralInfer env 0 ms.cvT.type (.sort u))
    (strip : ∀ ms ∈ p.members, ∃ ds, ms.cvT.type.stripPis (p.nP + ms.nIdx) = some (ds, .sort s))
    {ps : List Expr} (hps : ps.length = p.nP)
    (opens : ∀ ms ∈ p.members, ∃ body, openPisAtFvars p.nP ms.cvT.type 0 = some (ps, body)) :
    checkBlockInds (pureOps .verified) env p isRec =
      .ok (consBlockInds (p.withSort s) isRec (p.members.map (·.declared)) 0 env, p.withSort s) := by
  have sub : ∀ ms ∈ rest, ms ∈ p.members := fun ms h => hmem ▸ List.mem_cons_of_mem _ h
  have head := checkBlockTele_of_literal (nP := p.nP) (guards ms0 (hmem ▸ List.mem_cons_self ..))
    (typed ms0 (hmem ▸ List.mem_cons_self ..)).choose_spec (strip ms0 (hmem ▸ List.mem_cons_self ..))
  have tail := checkBlockTeles_of_literal (env := env) (nP := p.nP) (s := s) rest
    (fun m h => guards m (sub m h)) (fun m h => typed m (sub m h)) (fun m h => strip m (sub m h))
  obtain ⟨body0, open0⟩ := opens ms0 (hmem ▸ List.mem_cons_self ..)
  have agree : checkBlockAgree (pureOps .verified) env p.nP ms0.cvT s
      (rest.map fun m => (m.cvT, s)) = .ok () := by
    have := checkBlockAgree_of_literal (env := env) (s := s) hps open0 (rest.map (·.cvT))
      (fun cv h => by
        obtain ⟨m, hm, rfl⟩ := List.mem_map.mp h
        exact opens m (sub m hm))
    simpa [List.map_map, Function.comp_def] using this
  unfold checkBlockInds
  rw [hmem]
  simp only [head, tail, bind, Except.bind, agree, pure, Except.pure]

theorem piResult_of_strip :
    ∀ (n : Nat) {e : Expr} {bs : List Expr} {s : Level},
      e.stripPis n = some (bs, .sort s) → e.piResult = .sort s
  | 0, e, bs, s, h => by
    simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at h
    rw [h.2]; rfl
  | n + 1, e, bs, s, h => by
    match e with
    | .forallE ty b =>
      simp only [Expr.stripPis, Option.map_eq_some_iff] at h
      obtain ⟨⟨bs', r⟩, hr, heq⟩ := h
      simp only [Prod.mk.injEq] at heq
      obtain ⟨-, rfl⟩ := heq
      show b.piResult = _
      exact piResult_of_strip n hr
    | .bvar _ | .fvar _ _ | .sort _ | .const _ _ | .app _ _ | .lam _ _ | .letE _ _ _ | .lit _
    | .proj _ _ _ => simp [Expr.stripPis] at h

theorem formerDefHeaded_false {cv : ConstantVal} {n : Nat} {ds : List Expr} {s : Level}
    (h : cv.type.stripPis n = some (ds, .sort s)) : formerDefHeaded cv = false := by
  simp [formerDefHeaded, formerResSort, piResult_of_strip n h]

/-- **The reduction of the members is the identity** on formers that already show a literal telescope
ending in a sort: no reduction and no comparison run. -/
theorem reduceMembers_of_literal {env : Env} {nP : Nat} {s : Level} :
    ∀ (ms : List MemberShape), (∀ m ∈ ms, m.declared = m.cvT) →
      (∀ m ∈ ms, ∃ ds, m.cvT.type.stripPis (nP + m.nIdx) = some (ds, .sort s)) →
      reduceMembers (pureOps .verified) env nP ms = .ok ms ∧ ∀ m ∈ ms, MemberAt env nP m
  | [], _, _ => ⟨rfl, fun _ h => nomatch h⟩
  | m :: rest, hd, hs => by
    obtain ⟨ds, hds⟩ := hs m (List.mem_cons_self ..)
    have hnot := formerDefHeaded_false hds
    obtain ⟨tail, at'⟩ := reduceMembers_of_literal (env := env) rest (fun x hx => hd x (List.mem_cons_of_mem _ hx))
      (fun x hx => hs x (List.mem_cons_of_mem _ hx))
    refine ⟨?_, fun x hx => ?_⟩
    · simp [reduceMembers, reduceMember, hnot, tail, bind, Except.bind, pure, Except.pure]
    · rcases List.mem_cons.mp hx with rfl | hx
      · have e := hd x (List.mem_cons_self ..)
        refine ⟨by rw [e], by rw [e], .inl ⟨by rw [e]; exact hnot, e.symm⟩⟩
      · exact at' x hx

end VLean.FamilySoundness.NestedLiteralFormers
