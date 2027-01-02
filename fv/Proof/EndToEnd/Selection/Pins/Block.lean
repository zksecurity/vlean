import Proof.EndToEnd.Selection.Basis.Block
import Proof.EndToEnd.Selection.Pins.Declaration
import Proof.EndToEnd.Selection.Pins.Eval

/-! The encoder gives each member of an inductive block the digest of its
symbolic address. The proof follows `blockAddresses`: the specifications and
their root, the relative addresses, the interfaces and their root, and then
the public addresses. An interface resolves a member of the block to its
relative address and any other name to the address table. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Encoder.Pin
open ConLeche
open Selection.Basis (Yields specHash)
open private BlockShape.members Member.address BlockShape.projection BlockShape.numIndices
  recRuleHash from Proof.EndToEnd.Encoder.Declaration

variable {log : J0.Log} {h : Hash} {names : Table} {ds : Array Digest}

private theorem object_yields (names : Table) (faithful : Faithful log h) (tag : Nat)
    (fields : List Nat) (refs : List Ref) :
    Yields log ds (object tag fields refs) fun i => ∀ {args : List Code},
      refs.map (digestAt ds) = args.map (Code.value h names) →
        digestAt ds i = (obj tag fields args).value h names := by
  constructor
  intro s f i run done
  obtain ⟨before, eq⟩ := obj_value faithful run done
  exact ⟨before, fun same => by rw [eq, same, obj, chain_value, List.map_cons, Code.value]⟩

private theorem name_yields (names : Table) (faithful : Faithful log h) (n : Name) :
    Yields log ds (nameHash n) fun i => digestAt ds i = (name n).value h names :=
  ⟨name_value faithful⟩

/-- Every address table has local codes that give its digests. -/
private theorem own_names (addresses : Addresses) :
    NamesAt h names (addresses.map fun p => (p.1, .word (digestAt ds p.2.digest))) ds
      addresses := by
  intro n a hit
  induction addresses with
  | nil => cases hit
  | cons p rest ih =>
    obtain ⟨n', a'⟩ := p
    rw [List.lookup_cons] at hit
    rw [List.map_cons, List.lookup_cons]
    split at hit
    · rename_i here
      cases hit
      rw [here]
      rfl
    · rename_i here
      rw [here]
      exact ih hit

/-- The local codes are only needed for the value of the term, because the
start of a run is logged without them. -/
private theorem expr_yields (names : Table) (faithful : Faithful log h) (mode : TermMode)
    (ps : List Name) (depth : Nat) (e : ConLeche.Expr) :
    Yields log ds (exprHash mode ps depth e) fun i => ∀ {local_ : Local},
      NamesAt h names local_ ds mode.addresses →
        digestAt ds i = (expr local_ mode.selfTypes ps e).value h names :=
  ⟨fun run done => ⟨(expr_value (names := fun _ => J0.zero) faithful (own_names _) run done).1,
    fun named => (expr_value faithful named run done).2⟩⟩

private theorem type_yields (names : Table) (faithful : Faithful log h) (mode : TermMode)
    (cv : ConstantVal) :
    Yields log ds (termHash mode cv) fun i => ∀ {local_ : Local},
      NamesAt h names local_ ds mode.addresses →
        digestAt ds i = (type local_ mode.selfTypes cv).value h names :=
  .bind (.require _) fun _ => (expr_yields names faithful mode _ _ _).mono fun _ eq _ => eq

/-- A list of parts has the values of the list of their codes. -/
private theorem list_yields {α : Type} {g : α → Build Ref} {code : α → Code} {given : Prop}
    (each : ∀ x, Yields log ds (g x) fun i => given → digestAt ds i = (code x).value h names)
    (xs : List α) :
    Yields log ds (xs.mapM g) fun out => given →
      out.map (digestAt ds) = (xs.map code).map (Code.value h names) := by
  induction xs with
  | nil => rw [List.mapM_nil]; exact .pure fun _ => rfl
  | cons x xs ih =>
    rw [List.mapM_cons]
    exact .bind (each x) fun _ => .bind ih fun _ => .pure fun more one ok =>
      congrArg₂ List.cons (one ok) (more ok)

/-- The encoder's specification of a former with its constructors. -/
theorem spec_value (faithful : Faithful log h) {mode : TermMode}
    (named : NamesAt h names [] ds mode.addresses) (m : Member) (cs : List Member) :
    Yields log ds (specHash mode (m, cs)) fun i =>
      digestAt ds i = (spec mode.selfTypes m cs).value h names := by
  have typed (cv : ConstantVal) : Yields log ds (termHash mode cv) fun i =>
      digestAt ds i = (type [] mode.selfTypes cv).value h names :=
    (type_yields names faithful mode cv).mono fun _ eq => eq named
  have tails : Yields log ds (cs.mapM fun c => do
      return [← nameHash c.cv.name, ← termHash mode c.cv]) fun out =>
      out.flatten.map (digestAt ds) = (cs.flatMap fun c =>
        [name c.cv.name, type [] mode.selfTypes c.cv]).map (Code.value h names) := by
    induction cs with
    | nil => rw [List.mapM_nil]; exact .pure rfl
    | cons c cs ih =>
      rw [List.mapM_cons]
      have one : Yields log ds (do return [← nameHash c.cv.name, ← termHash mode c.cv])
          fun out => out.map (digestAt ds) =
            [name c.cv.name, type [] mode.selfTypes c.cv].map (Code.value h names) :=
        .bind (name_yields names faithful _) fun _ => .bind (typed _) fun _ =>
          .pure fun y x => congrArg₂ (fun d e => [d, e]) x y
      refine .bind one fun _ => .bind ih fun _ => .pure fun more first => ?_
      rw [List.flatten_cons, List.map_append, first, more, List.flatMap_cons, List.map_append]
  unfold specHash spec
  refine .bind (name_yields names faithful _) fun _ => .bind (typed _) fun _ =>
    .bind tails fun _ => (object_yields names faithful _ _ _).mono fun _ eq all y x => eq ?_
  rw [List.map_append, List.map_append, all]
  exact congrArg (· ++ _) (congrArg₂ (fun d e => [d, e]) x y)

private theorem rule_value (names : Table) (faithful : Faithful log h) (addresses : Addresses)
    (local_ : Local) (ps : List Name) (r : RecRule) :
    Yields log ds (recRuleHash ⟨addresses, []⟩ ps r) fun i =>
      NamesAt h names local_ ds addresses →
        digestAt ds i = (rule local_ ps r).value h names :=
  .bind (.option _) fun _ => .bind (.option _) fun _ =>
    .bind (expr_yields names faithful ⟨addresses, []⟩ _ _ _) fun _ =>
      (object_yields names faithful _ _ _).mono fun _ eq y _ hit named =>
        eq (congrArg₂ (fun d e => [d, e]) (named _ _ hit) (y named))

/-- The encoder's interface of a member. -/
theorem info_value (names : Table) (faithful : Faithful log h) (b : BlockShape)
    (addresses : Addresses) (m : Member) :
    Yields log ds (memberInfo b addresses m) fun i =>
      NamesAt h names (relative b) ds addresses → digestAt ds i = (info b m).value h names := by
  unfold memberInfo info
  dsimp only
  refine .bind (name_yields names faithful _) fun n =>
    .bind (type_yields names faithful ⟨addresses, []⟩ _) fun t => ?_
  have pair (x : digestAt ds n = (name m.cv.name).value h names)
      (y : digestAt ds t = (type (relative b) [] m.cv).value h names) :
      [n, t].map (digestAt ds) =
        [name m.cv.name, type (relative b) [] m.cv].map (Code.value h names) :=
    congrArg₂ (fun d e => [d, e]) x y
  cases m.record with
  | indInfo =>
    refine .bind (.option _) fun _ => .bind (.option _) fun _ =>
      (object_yields names faithful _ _ _).mono fun _ eq children index y x named => ?_
    rw [index, children]
    exact eq (pair x (y named))
  | ctorInfo =>
    exact (object_yields names faithful _ _ _).mono fun _ eq y x named => eq (pair x (y named))
  | recInfo _ major pre k rules =>
    have last : Yields log ds (do
        let rhs ← rules.mapM (recRuleHash ⟨addresses, []⟩ m.cv.levelParams)
        object 70 [m.cv.levelParams.length, b.params, major - pre, b.recursors.length, b.minors,
          k.toNat, rules.length] ([n, t] ++ rhs)) fun i =>
        (∀ {local_ : Local}, NamesAt h names local_ ds addresses →
          digestAt ds t = (type local_ [] m.cv).value h names) →
        digestAt ds n = (name m.cv.name).value h names →
        NamesAt h names (relative b) ds addresses →
        digestAt ds i = (obj 70 [m.cv.levelParams.length, b.params, major - pre,
          b.recursors.length, b.minors, k.toNat, rules.length]
            ([name m.cv.name, type (relative b) [] m.cv] ++
              rules.map (rule (relative b) m.cv.levelParams))).value h names :=
      .bind (list_yields (rule_value names faithful addresses _ _) rules)
        fun _ => (object_yields names faithful _ _ _).mono fun _ eq all y x named => eq (by
          rw [List.map_append, List.map_append, all named, pair x (y named)])
    dsimp only
    split
    · exact .bind (.each (fun _ _ => .bind (.option _) fun _ => .bind (.option _) fun ⟨_, _⟩ =>
        .bind (.require _) fun _ => .pure fun _ _ _ => trivial) _) fun _ =>
          last.mono fun _ eq _ => eq
    · exact last
  | _ => exact ⟨fun run => by cases run⟩

private theorem item_value (names : Table) (faithful : Faithful log h) (b : BlockShape)
    (addresses : Addresses) (m : Member) :
    Yields log ds (do
      let info ← memberInfo b addresses m
      object 59 m.fields [info]) fun i => NamesAt h names (relative b) ds addresses →
        digestAt ds i = (obj 59 m.fields [info b m]).value h names :=
  .bind (info_value names faithful b _ m) fun _ => (object_yields names faithful _ _ _).mono
    fun _ eq one named => eq (args := [info b m]) (congrArg (fun d => [d]) (one named))

/-- The relative addresses of the members come before the address table. -/
private theorem relative_names {members : List Member} {inner prior : Addresses}
    (named : NamesAt h names [] ds prior)
    (same : List.Forall₂ (fun (p : Name × Address) (m : Member) => p.1 = m.cv.name ∧
      digestAt ds p.2.digest = (obj 60 m.fields).value h names) inner members) :
    NamesAt h names (members.map fun m => (m.cv.name, obj 60 m.fields)) ds (inner ++ prior) := by
  intro n a hit
  induction same with
  | nil => exact named n a hit
  | @cons p m _ _ first _ ih =>
    obtain ⟨n', a'⟩ := p
    obtain ⟨rfl, eq⟩ := first
    rw [List.cons_append, List.lookup_cons] at hit
    rw [List.map_cons, List.lookup_cons]
    split at hit
    · cases hit
      exact eq
    · exact ih hit

private theorem addresses_yields {b : BlockShape} {g : Member → Build Ref} {code : Member → Code}
    {given : Prop}
    (each : ∀ m, Yields log ds (g m) fun i => given → digestAt ds i = (code m).value h names)
    (members : List Member) :
    Yields log ds (members.mapM fun m => do
      let a ← g m
      return (m.cv.name, Member.address m a (BlockShape.projection b m))) fun out =>
        given → List.Forall₂ (fun (p : Name × Address) (m : Member) => p.1 = m.cv.name ∧
          digestAt ds p.2.digest = (code m).value h names) out members :=
  (Yields.mapM (ys := members) (post := fun p (m : Member) => given → p.1 = m.cv.name ∧
      digestAt ds p.2.digest = (code m).value h names)
    (List.forall₂_same.mpr fun m _ => .bind (each m) fun _ => .pure fun eq ok =>
      ⟨rfl, eq ok⟩)).mono fun _ all ok => all.imp fun _ _ one => one ok

private theorem block_yields (faithful : Faithful log h) (b : BlockShape) {prior : Addresses}
    (named : NamesAt h names [] ds prior) :
    Yields log ds (blockAddresses prior b) fun out =>
      List.Forall₂ (fun (p : Name × Address) (m : Member) => p.1 = m.cv.name ∧
        digestAt ds p.2.digest = (member b m).value h names) out (BlockShape.members b) := by
  unfold blockAddresses
  refine .bind (.option _) fun first => ?_
  have specs := list_yields (g := specHash ⟨prior, b.formers.map fun m =>
      (m.cv.name, m.i, first.cv.levelParams.length)⟩)
    (given := True) (fun p => (spec_value faithful named p.1 p.2).mono fun _ eq _ => eq)
    (b.formers.zip b.constructors)
  refine .bind specs fun refs => .bind (object_yields names faithful _ _ _) fun root => ?_
  refine .bind (addresses_yields (given := True) (code := fun m => obj 60 m.fields)
    (fun m => (object_yields names faithful _ _ _).mono fun _ eq _ => eq rfl) _) fun inner => ?_
  refine .bind (list_yields (item_value names faithful b _) _) fun outs =>
    .bind (object_yields names faithful _ _ _) fun entry =>
    .bind (object_yields names faithful _ _ _) fun top => ?_
  refine (addresses_yields (given := digestAt ds top = (bound b).value h names)
    (code := member b) (fun m => (object_yields names faithful 54 (addressFields ++ m.fields) [top]).mono
      fun _ eq ok => eq (args := [bound b]) (congrArg (fun d => [d]) ok)) _).mono
        fun _ done atTop atEntry atItems atInner atRoot atSpecs head =>
          done (atTop (congrArg₂ (fun d e => [d, e]) ?_ ?_))
  · have own : arity b = first.cv.levelParams.length := by rw [arity, head]; rfl
    have size := congrArg List.length (atSpecs trivial)
    simp only [List.length_map] at size
    unfold structural selfTypes
    dsimp only
    rw [own, List.length_map, ← size]
    exact atRoot (atSpecs trivial)
  · have made := atItems (relative_names named (atInner trivial))
    have size := congrArg List.length made
    simp only [List.length_map] at size
    unfold interface
    rw [← size]
    exact atEntry made

/-- The public addresses of a block have the values of their symbolic codes. -/
theorem block_value {prior : Addresses} {b : BlockShape} {s f : Schedule} {out : Addresses}
    (faithful : Faithful log h) (named : NamesAt h names [] ds prior)
    (run : (blockAddresses prior b).run s = some (out, f)) (done : Logged log ds f) :
    Logged log ds s ∧ List.Forall₂ (fun m p => m.cv.name = p.1 ∧
      digestAt ds p.2.digest = (member b m).value h names) (BlockShape.members b) out :=
  have ⟨before, all⟩ := (block_yields faithful b named).holds run done
  ⟨before, all.flip.imp fun _ _ one => ⟨one.1.symm, one.2⟩⟩

end VLean.EndToEnd.Encoder.Pin
