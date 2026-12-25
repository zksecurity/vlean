import Proof.EndToEnd.Selection.Pins.Code

/-! The symbolic code of a term evaluates to the digest that the encoder
gives the term. A run of the encoder records each compression in the log. When
the hash function agrees with the log, the recorded output is the value of the
fold over the absorbed blocks. The external names take the digests that the
address table holds. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Encoder.Pin
open ConLeche
open J0.Encoding (unpack)
open private limbs packed digits codePoints from Proof.EndToEnd.Encoder.Term
open private resolve_blocks from Proof.EndToEnd.Readback.Literals
open private resolve_chunks from Proof.EndToEnd.Readback.Fixed.Member.Spelling
open private build_bind_iff from Proof.EndToEnd.EncodingSchedule

variable {log : J0.Log} {h : Hash} {names : Table} {ds : Array Digest}
    {s f : Schedule} {i : Ref}

/-- The end of a logged absorption is the fold of the hash over its blocks. -/
theorem Faithful.absorb (faithful : Faithful log h) {start out : J0.Digest}
    {blocks : List J0.Digest} (run : J0.Absorb log start blocks out) :
    out = blocks.foldl h start := by
  induction run with
  | done => rfl
  | step call _ ih => rw [ih, List.foldl_cons, faithful _ _ _ (.step call .done)]

theorem chain_value (fields : List Code) :
    (chain fields).value h names = (fields.map (Code.value h names)).foldl h J0.zero := by
  have fold (c : Code) : (fields.foldl Code.pair c).value h names =
      (fields.map (Code.value h names)).foldl h (c.value h names) := by
    induction fields generalizing c with
    | nil => rfl
    | cons x xs ih => rw [List.foldl_cons, ih, List.map_cons, List.foldl_cons, Code.value]
  exact fold _

/-- An emitted object has the digest that folds its header and its references. -/
theorem obj_value {tag : Nat} {fields : List Nat} {refs : List Ref}
    (faithful : Faithful log h) (run : (object tag fields refs).run s = some (i, f))
    (done : Logged log ds f) :
    Logged log ds s ∧ digestAt ds i =
      (unpack (limbs (tag :: fields)) :: refs.map (digestAt ds)).foldl h J0.zero := by
  obtain ⟨before, hash⟩ := done.object run
  exact ⟨before, faithful.absorb hash⟩

/-- The symbolic object has the emitted digest when its arguments have the
digests of the references. -/
private theorem obj_code {tag : Nat} {fields : List Nat} {refs : List Ref} {args : List Code}
    (faithful : Faithful log h) (run : (object tag fields refs).run s = some (i, f))
    (done : Logged log ds f) :
    Logged log ds s ∧ (refs.map (digestAt ds) = args.map (Code.value h names) →
      digestAt ds i = (obj tag fields args).value h names) := by
  obtain ⟨before, eq⟩ := obj_value faithful run done
  exact ⟨before, fun same => by rw [eq, same, obj, chain_value, List.map_cons, Code.value]⟩

private theorem pack_code {tag : Nat} {xs : List Nat} {refs : List Ref} {args : List Code}
    (faithful : Faithful log h) (run : (packed tag xs refs).run s = some (i, f))
    (done : Logged log ds f) :
    Logged log ds s ∧ (refs.map (digestAt ds) = args.map (Code.value h names) →
      digestAt ds i = (pack tag xs args).value h names) := by
  unfold packed at run
  obtain ⟨before, all, out, data, output, hash⟩ := Logged.emit run done
  obtain ⟨blocks, payload, split⟩ := resolve_blocks data
  rw [split, resolve_chunks payload] at hash
  refine ⟨before, fun same => ?_⟩
  have words (bs : List J0.Digest) : (bs.map Code.word).map (Code.value h names) = bs := by
    rw [List.map_map]
    exact List.map_id' bs
  rw [pack, obj, chain_value, List.map_cons, List.map_append, words, ← same, digestAt, output,
    Option.getD_some, faithful.absorb hash, Code.value]

theorem name_value {n : Name} (faithful : Faithful log h)
    (run : (nameHash n).run s = some (i, f)) (done : Logged log ds f) :
    Logged log ds s ∧ digestAt ds i = (name n).value h names := by
  induction n generalizing s i f with
  | anonymous =>
    obtain ⟨before, eq⟩ := obj_code faithful run done
    exact ⟨before, eq rfl⟩
  | str _ _ ih | num _ _ ih =>
    rw [nameHash] at run
    obtain ⟨_, _, parent, node⟩ := build_bind_iff.mp run
    obtain ⟨mid, eq⟩ := pack_code faithful node done
    obtain ⟨before, same⟩ := ih parent mid
    exact ⟨before, eq (congrArg (fun d => [d]) same)⟩

theorem level_value {ps : List Name} {u : ConLeche.Level} (faithful : Faithful log h)
    (run : (levelHash ps u).run s = some (i, f)) (done : Logged log ds f) :
    Logged log ds s ∧ digestAt ds i = (level ps u).value h names := by
  induction u generalizing s i f with
  | zero =>
    rw [levelHash] at run
    obtain ⟨before, eq⟩ := obj_code faithful run done
    exact ⟨before, eq rfl⟩
  | param n =>
    rw [levelHash] at run
    obtain ⟨_, _, lookup, node⟩ := build_bind_iff.mp run
    obtain ⟨hit, rfl⟩ := built_option lookup
    obtain ⟨before, eq⟩ := obj_code faithful node done
    refine ⟨before, ?_⟩
    rw [level, hit]
    exact eq rfl
  | succ _ ih =>
    rw [levelHash] at run
    obtain ⟨_, _, child, node⟩ := build_bind_iff.mp run
    obtain ⟨mid, eq⟩ := obj_code faithful node done
    obtain ⟨before, same⟩ := ih child mid
    exact ⟨before, eq (congrArg (fun d => [d]) same)⟩
  | max _ _ left right | imax _ _ left right =>
    rw [levelHash] at run
    obtain ⟨_, _, first, rest⟩ := build_bind_iff.mp run
    obtain ⟨_, _, second, node⟩ := build_bind_iff.mp rest
    obtain ⟨mid, eq⟩ := obj_code faithful node done
    obtain ⟨mid, y⟩ := right second mid
    obtain ⟨before, x⟩ := left first mid
    exact ⟨before, eq (congrArg₂ (fun d e => [d, e]) x y)⟩

theorem levels_value {ps : List Name} {us : List ConLeche.Level} (faithful : Faithful log h)
    (run : (levelList ps us).run s = some (i, f)) (done : Logged log ds f) :
    Logged log ds s ∧ digestAt ds i = (levels ps us).value h names := by
  have each {us : List ConLeche.Level} {is : List Ref} {s f : Schedule}
      (run : (us.mapM (levelHash ps)).run s = some (is, f)) (done : Logged log ds f) :
      Logged log ds s ∧
        is.map (digestAt ds) = (us.map (level ps)).map (Code.value h names) := by
    induction us generalizing s is with
    | nil =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj run)
      exact ⟨done, rfl⟩
    | cons u us ih =>
      rw [List.mapM_cons] at run
      obtain ⟨_, _, head, rest⟩ := build_bind_iff.mp run
      obtain ⟨_, _, tail, last⟩ := build_bind_iff.mp rest
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj last)
      obtain ⟨mid, ys⟩ := ih tail
      obtain ⟨before, y⟩ := level_value faithful head mid
      exact ⟨before, congrArg₂ List.cons y ys⟩
  obtain ⟨_, _, children, node⟩ := build_bind_iff.mp run
  obtain ⟨mid, eq⟩ := obj_code faithful node done
  obtain ⟨before, same⟩ := each children mid
  exact ⟨before, eq same⟩

variable {local_ : Local} {mode : TermMode}

theorem expr_value {ps : List Name} {depth : Nat} {e : ConLeche.Expr}
    (faithful : Faithful log h) (named : NamesAt h names local_ ds mode.addresses)
    (run : (exprHash mode ps depth e).run s = some (i, f)) (done : Logged log ds f) :
    Logged log ds s ∧ digestAt ds i = (expr local_ mode.selfTypes ps e).value h names := by
  induction e generalizing s f i depth with
  | fvar => rw [exprHash] at run; cases run
  | bvar =>
    rw [exprHash] at run
    obtain ⟨_, _, req, node⟩ := build_bind_iff.mp run
    obtain ⟨_, rfl⟩ := built_require req
    obtain ⟨before, eq⟩ := obj_code faithful node done
    exact ⟨before, eq rfl⟩
  | sort =>
    rw [exprHash] at run
    obtain ⟨_, _, child, node⟩ := build_bind_iff.mp run
    obtain ⟨mid, eq⟩ := obj_code faithful node done
    obtain ⟨before, same⟩ := level_value faithful child mid
    exact ⟨before, eq (congrArg (fun d => [d]) same)⟩
  | const n us =>
    rw [exprHash] at run
    obtain ⟨_, _, children, rest⟩ := build_bind_iff.mp run
    rw [expr]
    cases self : mode.selfTypes.lookup n with
    | some entry =>
      simp only [self] at rest
      obtain ⟨_, _, req, node⟩ := build_bind_iff.mp rest
      obtain ⟨_, rfl⟩ := built_require req
      obtain ⟨mid, eq⟩ := obj_code faithful node done
      obtain ⟨before, same⟩ := levels_value faithful children mid
      exact ⟨before, eq (congrArg (fun d => [d]) same)⟩
    | none =>
      simp only [self] at rest
      obtain ⟨_, _, lookup, tail⟩ := build_bind_iff.mp rest
      obtain ⟨hit, rfl⟩ := built_option lookup
      obtain ⟨_, _, req, node⟩ := build_bind_iff.mp tail
      obtain ⟨_, rfl⟩ := built_require req
      obtain ⟨mid, eq⟩ := obj_code faithful node done
      obtain ⟨before, same⟩ := levels_value faithful children mid
      exact ⟨before, eq (congrArg₂ (fun d e => [d, e]) (named _ _ hit) same)⟩
  | app _ _ left right | lam _ _ left right | forallE _ _ left right =>
    rw [exprHash] at run
    obtain ⟨_, _, first, rest⟩ := build_bind_iff.mp run
    obtain ⟨_, _, second, node⟩ := build_bind_iff.mp rest
    obtain ⟨mid, eq⟩ := obj_code faithful node done
    obtain ⟨mid, y⟩ := right second mid
    obtain ⟨before, x⟩ := left first mid
    exact ⟨before, eq (congrArg₂ (fun d e => [d, e]) x y)⟩
  | letE _ _ _ type value body =>
    rw [exprHash] at run
    obtain ⟨_, _, first, rest⟩ := build_bind_iff.mp run
    obtain ⟨_, _, second, rest⟩ := build_bind_iff.mp rest
    obtain ⟨_, _, third, node⟩ := build_bind_iff.mp rest
    obtain ⟨mid, eq⟩ := obj_code faithful node done
    obtain ⟨mid, z⟩ := body third mid
    obtain ⟨mid, y⟩ := value second mid
    obtain ⟨before, x⟩ := type first mid
    exact ⟨before, eq (congrArg₂ List.cons x (congrArg₂ (fun d e => [d, e]) y z))⟩
  | proj _ _ _ ih =>
    rw [exprHash] at run
    obtain ⟨_, _, req, rest⟩ := build_bind_iff.mp run
    obtain ⟨_, rfl⟩ := built_require req
    obtain ⟨_, _, lookup, afterLookup⟩ := build_bind_iff.mp rest
    obtain ⟨hit, rfl⟩ := built_option lookup
    obtain ⟨_, _, fields, afterFields⟩ := build_bind_iff.mp afterLookup
    obtain ⟨_, rfl⟩ := built_option fields
    obtain ⟨_, _, bound, afterBound⟩ := build_bind_iff.mp afterFields
    obtain ⟨_, rfl⟩ := built_require bound
    obtain ⟨_, _, child, node⟩ := build_bind_iff.mp afterBound
    obtain ⟨mid, eq⟩ := obj_code faithful node done
    obtain ⟨before, same⟩ := ih child mid
    exact ⟨before, eq (congrArg₂ (fun d e => [d, e]) (named _ _ hit) same)⟩
  | lit literal =>
    cases literal with
    | natVal | strVal =>
      rw [exprHash] at run
      obtain ⟨before, eq⟩ := pack_code faithful run done
      exact ⟨before, eq rfl⟩

theorem type_value {cv : ConstantVal} (faithful : Faithful log h)
    (named : NamesAt h names local_ ds mode.addresses)
    (run : (termHash mode cv).run s = some (i, f)) (done : Logged log ds f) :
    Logged log ds s ∧ digestAt ds i = (type local_ mode.selfTypes cv).value h names := by
  obtain ⟨_, _, req, body⟩ := build_bind_iff.mp run
  obtain ⟨_, rfl⟩ := built_require req
  exact expr_value faithful named body done

end VLean.EndToEnd.Encoder.Pin
