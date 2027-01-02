import Proof.EndToEnd.Selection.Basis.Node

/-! A run of the encoder on an inductive block, compared with the setup.

`block_node` takes the setup nodes of each part of the block: the
specification of each former, the relative address and the interface of each
member, and the two roots. It gives the setup node of each public address. The
theorems before it show how to supply the interfaces and specifications from
the checks of `Node`. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Selection.Basis
open Swirl Encoder
open ReservedNames.Catalog.Read (Next generated)
open private BlockShape.members Member.address BlockShape.projection BlockShape.numIndices
  recRuleHash from Proof.EndToEnd.Encoder.Declaration

variable {arena : Nat → Vector F 8} {params : Array F} {log : J0.Log} {ds : Array Digest}
  {table : List (ConLeche.Name × Nat)} {qs : List ConLeche.Name}

/-- Names that can replace the level parameters of a pinned record. -/
def Renames (qs : List ConLeche.Name) (pin : ConLeche.ConstantVal) : Prop :=
  qs.Nodup ∧ qs.length = pin.levelParams.length

theorem Yields.each {α : Type} {xs : List α} {g : α → PUnit → Build (ForInStep PUnit)}
    (each : ∀ x u, Yields log ds (g x u) fun _ => True) (u : PUnit) :
    Yields log ds (ForIn.forIn xs u g) fun _ => True := by
  induction xs with
  | nil => rw [List.forIn_nil]; exact .pure trivial
  | cons x xs ih =>
    rw [List.forIn_cons]
    refine .bind (each x u) fun step => ?_
    cases step with
    | done => exact .pure fun _ => trivial
    | yield => exact ih.mono fun _ _ _ => trivial

/-- The type of a renamed record gives the node of the pinned type. -/
theorem term_node (shared : Shared arena params log) {mode : TermMode}
    (knows : Knows arena ds mode.addresses table) {pin : ConLeche.ConstantVal}
    (names : Renames qs pin) :
    Yields log ds (termHash mode (pin.atLps qs)) fun i => ∀ {n},
      exprOk generated table mode.selfTypes pin.levelParams pin.type n = true →
        At arena ds i n :=
  .bind (.require _) fun _ => (expr_node shared knows names.1 names.2 pin.type 0).mono
    fun _ h _ => h

/-- The interface of a former or a constructor. -/
def plainOk (next : Next) (table : List (ConLeche.Name × Nat)) (tag : Nat) (fields : List Nat)
    (pin : ConLeche.ConstantVal) (n : Nat) : Bool :=
  match args next tag fields n with
  | some [name, type] =>
    nameOk next pin.name name && exprOk next table [] pin.levelParams pin.type type
  | _ => false

theorem plain_node (shared : Shared arena params log) {addresses : Addresses}
    (knows : Knows arena ds addresses table) {pin : ConLeche.ConstantVal} (names : Renames qs pin)
    (tag : Nat) (fields : List Nat) :
    Yields log ds (do
      let n ← nameHash pin.name
      let t ← termHash ⟨addresses, []⟩ (pin.atLps qs)
      object tag fields [n, t]) fun i => ∀ {n},
        plainOk generated table tag fields pin n = true → At arena ds i n := by
  refine .bind (name_node shared _) fun _ => .bind (term_node shared knows names) fun _ =>
    (object_node shared _ _ _).mono fun _ h typed named {n} ok => ?_
  unfold plainOk at ok
  split at ok
  · rename_i found
    rw [Bool.and_eq_true] at ok
    exact h found (.cons (named ok.1) (.cons (typed ok.2) .nil))
  · cases ok

theorem former_node (shared : Shared arena params log) {addresses : Addresses}
    (knows : Knows arena ds addresses table) {b : BlockShape} {i indices : Nat}
    {ctors : List Member} {pin : ConLeche.ConstantVal} {caps : ConLeche.IndCaps}
    (names : Renames qs pin) (index : BlockShape.numIndices b i = some indices)
    (children : b.constructors[i]? = some ctors) :
    Yields log ds (memberInfo b addresses
      ⟨0, i, 0, (ConLeche.ConstantInfo.indInfo pin caps).atLps qs⟩)
      fun ref => ∀ {n}, plainOk generated table 68
        [pin.levelParams.length, b.params, indices, ctors.length, b.isRec.toNat] pin n = true →
          At arena ds ref n := by
  change Yields log ds (do
    let name ← nameHash pin.name
    let type ← termHash ⟨addresses, []⟩ (pin.atLps qs)
    let k ← Encoder.liftOption (BlockShape.numIndices b i)
    let cs ← Encoder.liftOption b.constructors[i]?
    object 68 [qs.length, b.params, k, cs.length, b.isRec.toNat] [name, type]) _
  rw [index, children, names.2]
  exact plain_node shared knows names _ _

theorem constructor_node (shared : Shared arena params log) {addresses : Addresses}
    (knows : Knows arena ds addresses table) {b : BlockShape} {i j np nf : Nat}
    {parent : ConLeche.Name} {pin : ConLeche.ConstantVal} (names : Renames qs pin) :
    Yields log ds (memberInfo b addresses
      ⟨1, i, j, (ConLeche.ConstantInfo.ctorInfo pin np nf parent).atLps qs⟩)
      fun ref => ∀ {n}, plainOk generated table 69 [pin.levelParams.length, np, nf] pin n = true →
        At arena ds ref n := by
  change Yields log ds (do
    let name ← nameHash pin.name
    let type ← termHash ⟨addresses, []⟩ (pin.atLps qs)
    object 69 [qs.length, np, nf] [name, type]) _
  rw [names.2]
  exact plain_node shared knows names _ _

def ruleOk (next : Next) (table : List (ConLeche.Name × Nat)) (ps : List ConLeche.Name)
    (rule : ConLeche.RecRule) (n : Nat) : Bool :=
  match args next 71 [rule.nfields] n with
  | some [ctor, rhs] =>
    decide (table.lookup rule.ctor = some ctor) && exprOk next table [] ps rule.rhs rhs
  | _ => false

/-- The interface of a recursor. -/
def recursorOk (next : Next) (table : List (ConLeche.Name × Nat)) (fields : List Nat)
    (pin : ConLeche.ConstantVal) (rules : List ConLeche.RecRule) (n : Nat) : Bool :=
  match args next 70 fields n with
  | some (name :: type :: nodes) =>
    nameOk next pin.name name && exprOk next table [] pin.levelParams pin.type type &&
      allOk (ruleOk next table pin.levelParams) rules nodes
  | _ => false

/-- A rule of a renamed recursor, as in `ConstantInfo.atLps`. -/
def renamedRule (pin : ConLeche.ConstantVal) (qs : List ConLeche.Name)
    (rule : ConLeche.RecRule) : ConLeche.RecRule :=
  { rule with
    rhs := rule.rhs.instantiateLevelParams pin.levelParams (qs.map .param)
    fire := rule.fire.atLps pin.levelParams (qs.map .param) }

theorem rules_node (shared : Shared arena params log) {addresses : Addresses}
    (knows : Knows arena ds addresses table) {pin : ConLeche.ConstantVal} (names : Renames qs pin)
    (rules : List ConLeche.RecRule) :
    Yields log ds ((rules.map (renamedRule pin qs)).mapM (recRuleHash ⟨addresses, []⟩ qs))
      fun out => ∀ {ns}, allOk (ruleOk generated table pin.levelParams) rules ns = true →
        List.Forall₂ (At arena ds) out ns := by
  induction rules with
  | nil =>
    rw [List.map_nil, List.mapM_nil]
    exact .pure fun {ns} ok => by cases ns with
      | nil => exact .nil
      | cons => cases ok
  | cons rule rules ih =>
    rw [List.map_cons, List.mapM_cons]
    have one : Yields log ds (recRuleHash ⟨addresses, []⟩ qs (renamedRule pin qs rule)) fun i =>
        ∀ {n}, ruleOk generated table pin.levelParams rule n = true → At arena ds i n := by
      refine .bind (.option _) fun a => .bind (.option _) fun _ =>
        .bind (expr_node shared (mode := ⟨addresses, []⟩) knows names.1 names.2 rule.rhs 0) fun _ =>
          (object_node shared _ _ _).mono fun _ h rhs _ hit {n} ok => ?_
      unfold ruleOk at ok
      split at ok
      · rename_i found
        rw [Bool.and_eq_true, decide_eq_true_eq] at ok
        exact h found (.cons (knows hit ok.1) (.cons (rhs ok.2) .nil))
      · cases ok
    refine .bind one fun _ => .bind ih fun _ => .pure ?_
    intro more first ns ok
    cases ns with
    | nil => cases ok
    | cons n ns =>
      rw [allOk, Bool.and_eq_true] at ok
      exact .cons (first ok.1) (more ok.2)

theorem recursor_node (shared : Shared arena params log) {addresses : Addresses}
    (knows : Knows arena ds addresses table) {b : BlockShape} {i major pre : Nat} {k : Bool}
    {pin : ConLeche.ConstantVal} (names : Renames qs pin) (rules : List ConLeche.RecRule) :
    Yields log ds (memberInfo b addresses
      ⟨2, i, 0, (ConLeche.ConstantInfo.recInfo pin major pre k rules).atLps qs⟩)
      fun ref => ∀ {n}, recursorOk generated table [pin.levelParams.length, b.params, major - pre,
        b.recursors.length, b.minors, k.toNat, rules.length] pin rules n = true →
          At arena ds ref n := by
  change Yields log ds (do
    let name ← nameHash pin.name
    let type ← termHash ⟨addresses, []⟩ (pin.atLps qs)
    if i < b.formers.length then
      for rule in rules.map (renamedRule pin qs) do
        let hit ← Encoder.liftOption (addresses.lookup rule.ctor)
        let (_, fields) ← Encoder.liftOption hit.constructor
        require (rule.nfields == fields)
    let rhs ← (rules.map (renamedRule pin qs)).mapM (recRuleHash ⟨addresses, []⟩ qs)
    object 70 [qs.length, b.params, major - pre, b.recursors.length, b.minors, k.toNat,
      (rules.map (renamedRule pin qs)).length] ([name, type] ++ rhs)) _
  have last (name type : Ref) : Yields log ds (do
      let rhs ← (rules.map (renamedRule pin qs)).mapM (recRuleHash ⟨addresses, []⟩ qs)
      object 70 [qs.length, b.params, major - pre, b.recursors.length, b.minors, k.toNat,
        (rules.map (renamedRule pin qs)).length] ([name, type] ++ rhs)) fun ref =>
      (∀ {n}, exprOk generated table [] pin.levelParams pin.type n = true → At arena ds type n) →
      (∀ {n}, nameOk generated pin.name n = true → At arena ds name n) → ∀ {n},
        recursorOk generated table [pin.levelParams.length, b.params, major - pre,
          b.recursors.length, b.minors, k.toNat, rules.length] pin rules n = true →
            At arena ds ref n := by
    refine .bind (rules_node shared knows names rules) fun _ =>
      (object_node shared _ _ _).mono fun _ h all typed named {n} ok => ?_
    unfold recursorOk at ok
    split at ok
    · rename_i found
      rw [Bool.and_eq_true, Bool.and_eq_true] at ok
      rw [List.length_map, names.2] at h
      exact h found (.cons (named ok.1.1) (.cons (typed ok.1.2) (all ok.2)))
    · cases ok
  refine .bind (name_node shared _) fun name => .bind (term_node shared knows names) fun type => ?_
  split
  · exact .bind (.each (fun _ _ => .bind (.option _) fun _ => .bind (.option _) fun ⟨_, _⟩ =>
      .bind (.require _) fun _ => .pure fun _ _ _ => trivial) _) fun _ =>
        (last name type).mono fun _ h _ => h
  · exact last name type

/-- What the addresses are is only needed for the output of a run. -/
theorem Yields.late {β : Type} {x : Build β} {addresses : Addresses}
    {post : List (ConLeche.Name × Nat) → β → Prop}
    (h : ∀ {table}, Knows arena ds addresses table → Yields log ds x (post table)) :
    Yields log ds x fun y => Knows arena ds addresses table → post table y :=
  ⟨fun built logged => ⟨((h (table := []) fun _ hit => by cases hit).holds built logged).1,
    fun knows => ((h knows).holds built logged).2⟩⟩

/-- The specification of a former with its constructors. -/
def specOk (next : Next) (own : List (ConLeche.Name × (Nat × Nat))) (pin : ConLeche.ConstantVal)
    (ctors : List ConLeche.ConstantVal) (n : Nat) : Bool :=
  let pairs (pins : List ConLeche.ConstantVal) :=
    pins.flatMap fun c => [nameOk next c.name, exprOk next [] own c.levelParams c.type]
  match args next 53 [ctors.length] n with
  | some nodes => allOk (fun ok n => ok n) (pairs (pin :: ctors)) nodes
  | none => false

/-- The part of `blockAddresses` that hashes one specification. -/
def specHash (mode : TermMode) (m : Member × List Member) : Build Ref := do
  let n ← nameHash m.1.cv.name
  let t ← termHash mode m.1.cv
  let ctors ← m.2.mapM fun c => do
    return [← nameHash c.cv.name, ← termHash mode c.cv]
  object 53 [m.2.length] ([n, t] ++ ctors.flatten)

theorem spec_node (shared : Shared arena params log) {mode : TermMode} {former : Member}
    {ctors : List Member} {pin : ConLeche.ConstantVal} {pins : List ConLeche.ConstantVal}
    (same : former.cv = pin.atLps qs) (names : Renames qs pin)
    (each : List.Forall₂ (fun (m : Member) p => m.cv = p.atLps qs ∧ Renames qs p) ctors pins)
    {n : Nat} (ok : specOk generated mode.selfTypes pin pins n = true) :
    Yields log ds (specHash mode (former, ctors)) fun i => At arena ds i n := by
  have none : Knows arena ds mode.addresses [] := fun _ h => by cases h
  have tails : Yields log ds (ctors.mapM fun c => do
      return [← nameHash c.cv.name, ← termHash mode c.cv]) fun out => ∀ {ns},
      allOk (fun ok n => ok n) (pins.flatMap fun c =>
        [nameOk generated c.name,
          exprOk generated [] mode.selfTypes c.levelParams c.type]) ns = true →
      List.Forall₂ (At arena ds) out.flatten ns := by
    clear ok
    induction each with
    | nil =>
      rw [List.mapM_nil]
      exact .pure fun {ns} ok => by cases ns with
        | nil => exact .nil
        | cons => cases ok
    | @cons c p _ _ first _ ih =>
      rw [List.mapM_cons]
      have one : Yields log ds (do return [← nameHash c.cv.name, ← termHash mode c.cv])
          fun out => ∀ {x y}, nameOk generated p.name x = true →
            exprOk generated [] mode.selfTypes p.levelParams p.type y = true →
            List.Forall₂ (At arena ds) out [x, y] := by
        rw [first.1]
        exact .bind (name_node shared _) fun _ => .bind (term_node shared none first.2) fun _ =>
          .pure fun typed named _ _ x y => .cons (named x) (.cons (typed y) .nil)
      refine .bind one fun _ => .bind ih fun _ => .pure ?_
      intro more head ns ok
      rw [List.flatMap_cons] at ok
      cases ns with
      | nil => cases ok
      | cons x ns => cases ns with
        | nil => simp [allOk] at ok
        | cons y ns =>
          simp only [List.cons_append, List.nil_append, allOk, Bool.and_eq_true] at ok
          exact List.rel_append (head ok.1 ok.2.1) (more ok.2.2)
  unfold specHash
  dsimp only
  rw [same]
  refine .bind (name_node shared _) fun _ => .bind (term_node shared none names) fun _ =>
    .bind tails fun _ => (object_node shared _ _ _).mono fun _ h all typed named => ?_
  unfold specOk at ok
  split at ok
  · rename_i nodes found
    rw [each.length_eq] at h
    refine h found ?_
    cases nodes with
    | nil => cases ok
    | cons x ns => cases ns with
      | nil => simp [allOk] at ok
      | cons y ns =>
        simp only [List.flatMap_cons, List.cons_append, List.nil_append, allOk,
          Bool.and_eq_true] at ok
        exact .cons (named ok.1) (.cons (typed ok.2.1) (all ok.2.2))
  · cases ok

private theorem knows_of_forall {pairs rest : Addresses} (same : List.Forall₂
    (fun p q => p.1 = q.1 ∧ At arena ds p.2.digest q.2) pairs table) :
    Knows arena ds (pairs ++ rest) table := by
  intro c a n hit node
  induction same with
  | nil => cases node
  | @cons p q _ _ first _ ih =>
    obtain ⟨m, a'⟩ := p
    obtain ⟨m', k⟩ := q
    obtain ⟨rfl, at_⟩ := first
    rw [List.cons_append, List.lookup_cons] at hit
    rw [List.lookup_cons] at node
    split at hit
    · rename_i eq
      rw [eq] at node
      cases hit
      cases node
      exact at_
    · rename_i eq
      rw [eq] at node
      exact ih hit node

/-- The public addresses of a block are the setup nodes that bind the same
block node. `relative` has the nodes of the coordinates and `items` has the
nodes of the interface items. -/
theorem block_node (shared : Shared arena params log) {b : BlockShape} {prior : Addresses}
    {first : Member} (head : b.formers.head? = some first)
    {specs relative items : List Nat} {structureRoot interfaceRoot block : Nat}
    (specified : List.Forall₂ (fun p n => Yields log ds (specHash
      ⟨prior, b.formers.map fun m => (m.cv.name, m.i, first.cv.levelParams.length)⟩ p)
        fun i => At arena ds i n) (b.formers.zip b.constructors) specs)
    (located : List.Forall₂ (fun (m : Member) n => args generated 60 m.fields n = some [])
      (BlockShape.members b) relative)
    (exposed : List.Forall₂ (fun (m : Member) n => ∃ info,
      args generated 59 m.fields n = some [info] ∧ ∀ scope : Addresses,
        Yields log ds (memberInfo b scope m) fun i =>
          Knows arena ds scope (((BlockShape.members b).map fun m => m.cv.name).zip relative) →
            At arena ds i info)
      (BlockShape.members b) items)
    (structured : args generated 52 [first.cv.levelParams.length, b.params,
      (b.formers.zip b.constructors).length] structureRoot = some specs)
    (listed : args generated 61 [(BlockShape.members b).length] interfaceRoot = some items)
    (bound : args generated 58 [] block = some [structureRoot, interfaceRoot]) :
    Yields log ds (blockAddresses prior b) fun table =>
      List.Forall₂ (fun (m : Member) p => p.1 = m.cv.name ∧ ∀ {n},
        args generated 54 (addressFields ++ m.fields) n = some [block] → At arena ds p.2.digest n)
        (BlockShape.members b) table := by
  have places : List.Forall₂ (fun (m : Member) (q : ConLeche.Name × Nat) => Yields log ds (do
        let h ← object 60 m.fields
        return (m.cv.name, Member.address m h (BlockShape.projection b m)))
      fun p => p.1 = q.1 ∧ At arena ds p.2.digest q.2) (BlockShape.members b)
        (((BlockShape.members b).map fun m => m.cv.name).zip relative) := by
    clear exposed listed
    generalize BlockShape.members b = members at located ⊢
    induction located with
    | nil => exact .nil
    | cons one _ ih =>
      exact .cons (.bind (object_node shared _ _ _) fun _ => .pure fun h => ⟨rfl, h one .nil⟩) ih
  have interfaces (scope : Addresses) : Yields log ds ((BlockShape.members b).mapM fun m => do
        let info ← memberInfo b scope m
        object 59 m.fields [info]) fun out =>
      Knows arena ds scope (((BlockShape.members b).map fun m => m.cv.name).zip relative) →
        List.Forall₂ (At arena ds) out items := by
    refine (Yields.mapM (post := fun i n => Knows arena ds scope
      (((BlockShape.members b).map fun m => m.cv.name).zip relative) → At arena ds i n)
      (exposed.imp fun m n one => ?_)).mono fun out h knows => h.imp fun _ _ made => made knows
    obtain ⟨info, found, made⟩ := one
    exact .bind (made scope) fun _ => (object_node shared _ _ _).mono
      fun _ h first knows => h found (.cons (first knows) .nil)
  have finish (block' : Ref) : Yields log ds ((BlockShape.members b).mapM fun m => do
        let a ← object 54 (addressFields ++ m.fields) [block']
        return (m.cv.name, Member.address m a (BlockShape.projection b m))) fun out =>
      At arena ds block' block → List.Forall₂ (fun (m : Member) p => p.1 = m.cv.name ∧ ∀ {n},
        args generated 54 (addressFields ++ m.fields) n = some [block] → At arena ds p.2.digest n)
        (BlockShape.members b) out := by
    refine (Yields.mapM (ys := BlockShape.members b) (post := fun p (m : Member) =>
      At arena ds block' block → p.1 = m.cv.name ∧ ∀ {n},
        args generated 54 (addressFields ++ m.fields) n = some [block] → At arena ds p.2.digest n)
      (List.forall₂_same.mpr fun m _ => ?_)).mono
        fun out h at_ => (h.imp fun _ _ made => made at_).flip
    exact .bind (object_node shared _ _ _) fun _ => .pure fun h at_ =>
      ⟨rfl, fun found => h found (.cons at_ .nil)⟩
  unfold blockAddresses
  rw [head, show Encoder.liftOption (some first) = pure first from rfl, pure_bind]
  refine .bind (Yields.mapM (g := specHash _) specified) fun refs => ?_
  refine .bind (object_node shared _ _ _) fun root => ?_
  refine .bind (Yields.mapM places) fun inner => ?_
  refine .bind (interfaces _) fun outs => ?_
  refine .bind (object_node shared _ _ _) fun entry => ?_
  refine .bind (object_node shared _ _ _) fun top => ?_
  refine (finish top).mono fun out done atTop atEntry atItems atInner atRoot atSpecs => ?_
  rw [atSpecs.length_eq, ← specified.length_eq] at atRoot
  have made := atItems (knows_of_forall atInner)
  rw [made.length_eq, ← exposed.length_eq] at atEntry
  exact done (atTop bound (.cons (atRoot structured atSpecs) (.cons (atEntry listed made) .nil)))

end VLean.EndToEnd.Selection.Basis
