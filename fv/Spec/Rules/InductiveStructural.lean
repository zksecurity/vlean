/-
Structural judgments for inductive families and nested translation. These helpers
live in VLean.Core because they operate on decoded expressions and lists, like
the core substitution rules. Rust paths below are relative to crates/vlean-circuit/src/.
The judgments assume validated, ranged store records.
Lists run from prefix to last. Recursion follows array prefixes, expression
children or decreasing counts. ClosePi and CloseLam take an abstraction relation.
AdmissionTrace passes Inputs.abs, which defaults to the core Abs.

Slot numbers retain their identity. Distinct expression IDs can decode to the
same term. Consequently lam_prefix_step shares the decoded domain, contains_snoc
permits an identifier miss on equal terms, and annotation_step can witness the
order of its two terms with another pair of identifiers. The annotation count
matches both address and arity against crates/vlean-hash/src/reserved.rs
binder_annotations. AdmissionStore.lean defines that count and the earlier-ID
observation on a decoded store.

IndApp uses IndArgs. The direct constructor fold uses LamPrefix and BvarApp
through both raw lookups and decoded judgments in AdmissionDirect.lean. These
three helpers do not need their own Fact constructors.

No theorem covers this file as a whole. In Spec.AdmissionExamples.Challenge,
applyTwoArguments checks one application spine.
Store.Valid (in AdmissionStore.lean) states the store
invariants a future admission theorem would assume. Nothing uses it yet.
Link to Rust: mirror by inspection at 389aed5b5bdb9a10866cd2b34c4df5e8040c3b5c; no CI check of the correspondence.
-/
import Spec.Rules.Substitution

set_option autoImplicit false

namespace VLean.Core

inductive IndMember : Nat → List Expr → Bool → Prop where
  -- rule.rs Rule::inductive_member("member-nil")
  | ind_member_nil (slot : Nat) : IndMember slot [] false
  -- rule.rs Rule::inductive_member("member-snoc")
  | ind_member_snoc (slot entry : Nat) (us : List Level) (p : List Expr) (b : Bool)
      (prev : IndMember slot p b) : IndMember slot (p ++ [.const entry us]) (decide (slot = entry) || b)

def occurrenceLeaf : Expr → Bool
  | .bvar _ | .fvar .. | .sort _ | .natLit _ | .strLit _ => true
  | _ => false

inductive Occurs : Expr → List Expr → Bool → Prop where
  -- rule.rs Rule::occurs("leaf")
  | occurs_leaf (e : Expr) (block : List Expr) (leaf : occurrenceLeaf e = true) : Occurs e block false
  -- rule.rs Rule::occurs("const")
  | occurs_const (slot : Nat) (us : List Level) (block : List Expr) (b : Bool)
      (member : IndMember slot block b) : Occurs (.const slot us) block b
  -- rule.rs Rule::occurs("proj")
  | occurs_proj (slot i : Nat) (x : Expr) (block : List Expr) (b : Bool)
      (target : Occurs x block b) : Occurs (.proj slot i x) block b
  -- rule.rs Rule::occurs("app")
  | occurs_app (a b : Expr) (block : List Expr) (left right : Bool)
      (first : Occurs a block left) (second : Occurs b block right)
      : Occurs (.app a b) block (left || right)
  -- rule.rs Rule::occurs("lam")
  | occurs_lam (a b : Expr) (block : List Expr) (left right : Bool)
      (first : Occurs a block left) (second : Occurs b block right)
      : Occurs (.lam a b) block (left || right)
  -- rule.rs Rule::occurs("pi")
  | occurs_pi (a b : Expr) (block : List Expr) (left right : Bool)
      (first : Occurs a block left) (second : Occurs b block right)
      : Occurs (.pi a b) block (left || right)
  -- rule.rs Rule::occurs("let")
  | occurs_let (a b v : Expr) (block : List Expr) (left right value : Bool)
      (first : Occurs a block left) (second : Occurs b block right) (val : Occurs v block value)
      : Occurs (.letE a v b) block (left || right || value)

inductive IndArgs : List Expr → List Expr → List Expr → Prop where
  -- rule.rs Rule::inductive_application("args-base")
  | ind_args_base (params block : List Expr) : IndArgs params params block
  -- rule.rs Rule::inductive_application("args-snoc")
  | ind_args_snoc (p params block : List Expr) (x : Expr)
      (prev : IndArgs p params block) (absent : Occurs x block false)
      : IndArgs (p ++ [x]) params block

inductive IndApp : Expr → List Expr → Nat → List Level → List Expr → Nat → Prop where
  -- rule.rs Rule::inductive_application("app")
  | ind_app (e : Expr) (block params args : List Expr) (i slot nidx : Nat) (us vs : List Level)
      (spine : Spine e (.const slot us) args) (member : Get block i (.const slot vs))
      (arguments : IndArgs args params block) (length : args.length = params.length + nidx)
      : IndApp e block i us params nidx

inductive Concat : List Expr → List Expr → List Expr → Prop where
  -- rule.rs Rule::construction("concat", "nil")
  | concat_nil (a : List Expr) : Concat a [] a
  -- rule.rs Rule::construction("concat", "snoc")
  | concat_snoc (a p q : List Expr) (x : Expr) (prev : Concat a p q)
      : Concat a (p ++ [x]) (q ++ [x])

inductive Apps : Expr → List Expr → Expr → Prop where
  -- rule.rs Rule::construction("apps", "nil")
  | apps_nil (f : Expr) : Apps f [] f
  -- rule.rs Rule::construction("apps", "snoc")
  | apps_snoc (f x g : Expr) (p : List Expr) (prev : Apps f p g)
      : Apps f (p ++ [x]) (.app g x)

inductive ClosePi (abs : Expr → List Expr → Nat → Nat → Expr → Prop) : Expr → List Expr → Expr → Prop where
  -- rule.rs Rule::construction("close", "pi-nil")
  | close_pi_nil (e : Expr) (closed : e.lbr = 0) : ClosePi abs e [] e
  -- rule.rs Rule::construction("close", "pi-snoc")
  | close_pi_snoc (e ty body out : Expr) (d : Nat) (p : List Expr)
      (bound : body.fvb ≤ d) (abstracted : abs e [.fvar d ty] d 0 body)
      (prev : ClosePi abs (.pi ty body) p out) (src : e.lbr = 0) (dst : out.lbr = 0)
      : ClosePi abs e (p ++ [.fvar d ty]) out

inductive PiTail : Expr → Nat → Expr → Prop where
  -- rule/nested.rs Rule::binder_tail(PI, Bus::PiTail, false) for "pi-tail-nil"
  | pi_tail_nil (t : Expr) : PiTail t 0 t
  -- rule/nested.rs Rule::binder_tail(PI, Bus::PiTail, true) for "pi-tail-step"
  | pi_tail_step (a b tail : Expr) (n : Nat) (prev : PiTail b n tail)
      : PiTail (.pi a b) (n + 1) tail

inductive CloseLam (abs : Expr → List Expr → Nat → Nat → Expr → Prop) : Expr → List Expr → Expr → Prop where
  -- rule.rs Rule::construction("close", "lam-nil")
  | close_lam_nil (e : Expr) (closed : e.lbr = 0) : CloseLam abs e [] e
  -- rule.rs Rule::construction("close", "lam-snoc")
  | close_lam_snoc (e ty body out : Expr) (d : Nat) (p : List Expr)
      (bound : body.fvb ≤ d) (abstracted : abs e [.fvar d ty] d 0 body)
      (prev : CloseLam abs (.lam ty body) p out) (src : e.lbr = 0) (dst : out.lbr = 0)
      : CloseLam abs e (p ++ [.fvar d ty]) out

inductive LamTail : Expr → Nat → Expr → Prop where
  -- rule/nested.rs Rule::binder_tail(LAM, Bus::LamTail, false) for "lam-tail-nil"
  | lam_tail_nil (t : Expr) : LamTail t 0 t
  -- rule/nested.rs Rule::binder_tail(LAM, Bus::LamTail, true) for "lam-tail-step"
  | lam_tail_step (a b tail : Expr) (n : Nat) (prev : LamTail b n tail)
      : LamTail (.lam a b) (n + 1) tail

inductive LamPrefix : Expr → Expr → Nat → Expr → Prop where
  -- rule.rs Rule::structural("lam-prefix-nil")
  | lam_prefix_nil (t e : Expr) : LamPrefix t e 0 e
  -- rule.rs Rule::structural("lam-prefix-step")
  | lam_prefix_step (a b e tail : Expr) (n : Nat) (prev : LamPrefix b e n tail)
      : LamPrefix (.pi a b) (.lam a e) (n + 1) tail

inductive BvarApp : Expr → Expr → Nat → Nat → Prop where
  -- rule.rs Rule::structural("bvar-app-nil")
  | bvar_app_nil (h : Expr) (i : Nat) : BvarApp h h i 0
  -- rule.rs Rule::structural("bvar-app-snoc")
  | bvar_app_snoc (f h : Expr) (i n : Nat) (prev : BvarApp f h (i + 1) n)
      : BvarApp (.app f (.bvar i)) h i (n + 1)

inductive ArrayReverse : List Expr → List Expr → Prop where
  -- rule/nested.rs Rule::array_reverse(false) for "reverse-nil"
  | reverse_nil : ArrayReverse [] []
  -- rule/nested.rs Rule::array_reverse(true) for "reverse-snoc"
  | reverse_snoc (p prev out : List Expr) (x : Expr) (rev : ArrayReverse p prev)
      (joined : Concat [x] prev out) : ArrayReverse (p ++ [x]) out

-- store.rs array_air: expression array field 5.
def arrayFvb (xs : List Expr) : Nat := xs.foldr (fun x b => max x.fvb b) 0

inductive LocalsAfter : List Expr → Nat → Prop where
  -- rule/family.rs Rule::ordered_locals(true) for "locals-after-nil"
  | locals_after_nil (d : Nat) : LocalsAfter [] d
  -- rule/family.rs Rule::ordered_locals(false) for "locals-after-snoc"
  | locals_after_snoc (p : List Expr) (a : Expr) (d depth : Nat)
      (ordered : arrayFvb p ≤ depth) (lower : d ≤ depth) (prev : LocalsAfter p d)
      : LocalsAfter (p ++ [.fvar depth a]) d

inductive Contains : List Expr → Expr → Bool → Prop where
  -- rule/family.rs Rule::contains_expr(true) for "contains-nil"
  | contains_nil (x : Expr) : Contains [] x false
  -- rule/family.rs Rule::contains_expr(false) for "contains-snoc"
  | contains_snoc (p : List Expr) (x tail : Expr) (inner hit : Bool)
      (prev : Contains p x inner) (idHit : hit = true → x = tail)
      : Contains (p ++ [tail]) x (hit || inner)

inductive ArrayOccurs : List Expr → List Expr → Bool → Prop where
  -- rule/family.rs Rule::array_occurrences(true) for "array-occurs-nil"
  | array_occurs_nil (block : List Expr) : ArrayOccurs [] block false
  -- rule/family.rs Rule::array_occurrences(false) for "array-occurs-snoc"
  | array_occurs_snoc (p block : List Expr) (e : Expr) (head inner : Bool)
      (element : Occurs e block head) (prev : ArrayOccurs p block inner)
      : ArrayOccurs (p ++ [e]) block (head || inner)

inductive Uniform : Expr → List Expr → List Expr → List Level → Prop where
  -- rule/family.rs Rule::uniform_occurrences("plain")
  | uniform_plain (e : Expr) (block params : List Expr) (us : List Level)
      (absent : Occurs e block false) : Uniform e block params us
  -- rule/family.rs Rule::uniform_occurrences("target")
  | uniform_target (e : Expr) (block params : List Expr) (us : List Level) (i : Nat)
      (application : IndApp e block i us params 0) : Uniform e block params us
  -- rule/family.rs Rule::uniform_occurrences("app")
  | uniform_app (a b : Expr) (block params : List Expr) (us : List Level)
      (aChild : Uniform a block params us) (bChild : Uniform b block params us)
      : Uniform (.app a b) block params us
  -- rule/family.rs Rule::uniform_occurrences("lam")
  | uniform_lam (a b : Expr) (block params : List Expr) (us : List Level)
      (aChild : Uniform a block params us) (bChild : Uniform b block params us)
      : Uniform (.lam a b) block params us
  -- rule/family.rs Rule::uniform_occurrences("pi")
  | uniform_pi (a b : Expr) (block params : List Expr) (us : List Level)
      (aChild : Uniform a block params us) (bChild : Uniform b block params us)
      : Uniform (.pi a b) block params us
  -- rule/family.rs Rule::uniform_occurrences("let")
  | uniform_let (a v b : Expr) (block params : List Expr) (us : List Level)
      (aChild : Uniform a block params us) (vChild : Uniform v block params us) (bChild : Uniform b block params us)
      : Uniform (.letE a v b) block params us
  -- rule/family.rs Rule::uniform_occurrences("proj")
  | uniform_proj (x : Expr) (owner index : Nat) (block params : List Expr) (us : List Level)
      (xChild : Uniform x block params us)
      : Uniform (.proj owner index x) block params us

inductive Annotation (matchCount : Nat → Nat → Nat) (earlierInner : Expr → Expr → Prop) : Expr → Expr → Prop where
  -- rule/family.rs Rule::annotation("leaf")
  | annotation_leaf (e h : Expr) (args : List Expr) (spine : Spine e h args)
      (head : ∀ (c : Nat) (us : List Level), h ≠ .const c us) : Annotation matchCount earlierInner e e
  -- rule/family.rs Rule::annotation("const")
  | annotation_const (e : Expr) (c : Nat) (us : List Level) (args : List Expr)
      (spine : Spine e (.const c us) args) (matchesCount : matchCount c args.length = 0)
      : Annotation matchCount earlierInner e e
  -- rule/family.rs Rule::annotation("step")
  | annotation_step (e : Expr) (c : Nat) (us : List Level) (args : List Expr)
      (spine : Spine e (.const c us) args) (matchesCount : matchCount c args.length = 1)
      (inner out : Expr) (first : Get args 0 inner) (earlier : earlierInner inner e)
      (prev : Annotation matchCount earlierInner inner out)
      : Annotation matchCount earlierInner e out

end VLean.Core
