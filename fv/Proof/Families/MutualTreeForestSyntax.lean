import Proof.Families.ExampleTyping
import Proof.Families.ExampleLevels
import Spec.Rules.Families.Recursive

/-!
A concrete mutual block, Lean's

```
mutual
  inductive Tree (α : Type u) : Type u where
    | node : α → Forest α → Tree α
  inductive Forest (α : Type u) : Type u where
    | nil : Forest α
    | cons : Tree α → Forest α → Forest α
end
```

(fv/.lake/MutualDeclarations.lean, printed recursors in
fv/.lake/mutual-declarations.log), as raw syntax, with the typing facts a
mutual family certificate reads. Indices: formers 0 (Tree) and 1 (Forest),
constructors 2 (node), 3 (nil), 4 (cons), recursors 5 (Tree.rec) and
6 (Forest.rec). Declarations use their universe as `param 0`. Opened and
shifted terms use `v = param 0` for the motive sort and `u = param 1` for
the family universe, as in Lean's `Tree.rec.{u_1, u}`.

The shared recursor prefix is `[A, mT, mF, hn, hnil, hc]`: the parameter,
one motive per member, and the minors member by member in constructor order.
Constructor fields are fresh locals 6 and 7; induction hypotheses follow at 8
(and 9 for `cons`). Each recursor's major premise is local 6.

Nothing here depends on a mutual family relation. The terms and lemmas are
public so a certificate can be assembled from them.
-/

set_option autoImplicit false
namespace VLean.Core.Families.Example.TreeForest
open CoreSoundness
open Core.Recursive (baseFull)

/-! ## Universes and opened locals -/

/-- The motive universe of the recursors. -/
def v := Level.param 0
/-- The family universe after the recursor shift. -/
def u := Level.param 1
def l := Level.succ u
def T := Expr.sort l
def A := Expr.fvar 0 T

def treeAt (w : Level) (x : Expr) : Expr := .app (.const 0 [w]) x
def forestAt (w : Level) (x : Expr) : Expr := .app (.const 1 [w]) x
def TA := treeAt u A
def FA := forestAt u A
def nodeAt (x a f : Expr) : Expr := apps (.const 2 [u]) [x,a,f]
def nilAt (x : Expr) : Expr := .app (.const 3 [u]) x
def consAt (x t f : Expr) : Expr := apps (.const 4 [u]) [x,t,f]
def RT := Expr.const 5 [v,u]
def RF := Expr.const 6 [v,u]

def motTType := Expr.pi TA (.sort v)
def motFType := Expr.pi FA (.sort v)
def mT := Expr.fvar 1 motTType
def mF := Expr.fvar 2 motFType

/-- The `Forest` field shared by `node` and `cons`. -/
def forestField := Expr.fvar 7 FA
def nodeHead := Expr.fvar 6 A
def nodeIh := Expr.fvar 8 (.app mF forestField)
def nodeResult := Expr.app mT (nodeAt A nodeHead forestField)
def nodeType := close true [nodeIh,forestField,nodeHead] nodeResult
def hn := Expr.fvar 3 nodeType

def nilType := Expr.app mF (nilAt A)
def hnil := Expr.fvar 4 nilType

def consTree := Expr.fvar 6 TA
def consIhT := Expr.fvar 8 (.app mT consTree)
def consIhF := Expr.fvar 9 (.app mF forestField)
def consResult := Expr.app mF (consAt A consTree forestField)
def consType := close true [consIhF,consIhT,forestField,consTree] consResult
def hc := Expr.fvar 5 consType

def prefixVars := [A,mT,mF,hn,hnil,hc]
def motives := [mT,mF]
def minors := [hn,hnil,hc]

def treeMajor := Expr.fvar 6 TA
def forestMajor := Expr.fvar 6 FA
def treeRecType := close true [treeMajor,hc,hnil,hn,mF,mT,A] (.app mT treeMajor)
def forestRecType := close true [forestMajor,hc,hnil,hn,mF,mT,A] (.app mF forestMajor)

def treeCall (x : Expr) : Expr := .app (apps RT prefixVars) x
def forestCall (x : Expr) : Expr := .app (apps RF prefixVars) x
def openedNode := apps hn [nodeHead,forestField,forestCall forestField]
def openedCons := apps hc [consTree,forestField,treeCall consTree,forestCall forestField]
def nodeBody := close false [forestField,nodeHead,hc,hnil,hn,mF,mT,A] openedNode
def nilBody := close false [hc,hnil,hn,mF,mT,A] hnil
def consBody := close false [forestField,consTree,hc,hnil,hn,mF,mT,A] openedCons

/-! ## Declared types, at universe `w` -/

def sortAt (w : Level) := Expr.sort (.succ w)
def formerAt (w : Level) := Expr.pi (sortAt w) (sortAt w)
def nodeAtType (w : Level) := Expr.pi (sortAt w) (.pi (.bvar 0)
  (.pi (.app (.const 1 [w]) (.bvar 1)) (.app (.const 0 [w]) (.bvar 2))))
def nilAtType (w : Level) := Expr.pi (sortAt w) (.app (.const 1 [w]) (.bvar 0))
def consAtType (w : Level) := Expr.pi (sortAt w) (.pi (.app (.const 0 [w]) (.bvar 0))
  (.pi (.app (.const 1 [w]) (.bvar 1)) (.app (.const 1 [w]) (.bvar 2))))

/-- Declarations name their own universe `param 0`. -/
def w₀ := Level.param 0
def formerType := formerAt w₀
def nodeDeclType := nodeAtType w₀
def nilDeclType := nilAtType w₀
def consDeclType := consAtType w₀

/-! ## The block -/

def treeName := ConLeche.Name.str .anonymous "SampleTree"
def forestName := ConLeche.Name.str .anonymous "SampleForest"

def nodeCtor : Constructor := ⟨⟨2,treeName.str "node",nodeDeclType⟩,2,nodeBody⟩
def nilCtor : Constructor := ⟨⟨3,forestName.str "nil",nilDeclType⟩,0,nilBody⟩
def consCtor : Constructor := ⟨⟨4,forestName.str "cons",consDeclType⟩,2,consBody⟩
def treeMember : Member := ⟨⟨0,treeName,formerType⟩,0,[nodeCtor],⟨5,treeName.str "rec",treeRecType⟩,false⟩
def forestMember : Member :=
  ⟨⟨1,forestName,formerType⟩,0,[nilCtor,consCtor],⟨6,forestName.str "rec",forestRecType⟩,false⟩
def block : Block := ⟨1,1,[treeMember,forestMember],true,true⟩

def names : Names :=
  ⟨fun i => [treeName,forestName,nodeCtor.name,nilCtor.name,consCtor.name,
      treeMember.recursor.name,forestMember.recursor.name].getD i .anonymous,fun _ => .anonymous⟩

/-! ## Agreement with Lean's declarations -/

/-- The recursor types in de Bruijn form, binder by binder as Lean prints
`Tree.rec.{u_1, u}` and `Forest.rec.{u_1, u}`. -/
def recPrefixRaw (body : Expr) : Expr :=
  .pi T
  (.pi (.pi (.app (.const 0 [u]) (.bvar 0)) (.sort v))
  (.pi (.pi (.app (.const 1 [u]) (.bvar 1)) (.sort v))
  -- node : (a : α) → (a_1 : Forest α) → motive_2 a_1 → motive_1 (Tree.node a a_1)
  (.pi (.pi (.bvar 2) (.pi (.app (.const 1 [u]) (.bvar 3)) (.pi (.app (.bvar 2) (.bvar 0))
      (.app (.bvar 4) (apps (.const 2 [u]) [.bvar 5,.bvar 2,.bvar 1])))))
  -- nil : motive_2 Forest.nil
  (.pi (.app (.bvar 1) (.app (.const 3 [u]) (.bvar 3)))
  -- cons : (a : Tree α) → (a_1 : Forest α) → motive_1 a → motive_2 a_1 → motive_2 (Forest.cons a a_1)
  (.pi (.pi (.app (.const 0 [u]) (.bvar 4)) (.pi (.app (.const 1 [u]) (.bvar 5))
      (.pi (.app (.bvar 5) (.bvar 1)) (.pi (.app (.bvar 5) (.bvar 1))
        (.app (.bvar 6) (apps (.const 4 [u]) [.bvar 8,.bvar 3,.bvar 2]))))))
  body)))))

theorem treeRecRaw : treeRecType =
    recPrefixRaw (.pi (.app (.const 0 [u]) (.bvar 5)) (.app (.bvar 5) (.bvar 0))) := rfl

theorem forestRecRaw : forestRecType =
    recPrefixRaw (.pi (.app (.const 1 [u]) (.bvar 5)) (.app (.bvar 4) (.bvar 0))) := rfl

/-- Lean's rules: `Tree.rec … (node a f) ⟶ node a f (Forest.rec … f)`,
`Forest.rec … nil ⟶ nil`, `Forest.rec … (cons t f) ⟶ cons t f (Tree.rec … t) (Forest.rec … f)`.
Below the prefix and two field lambdas the prefix is `bvar 7 … bvar 2`. -/
def recApplied (head : Nat) (field : Nat) : Expr :=
  .app (apps (.const head [v,u]) [.bvar 7,.bvar 6,.bvar 5,.bvar 4,.bvar 3,.bvar 2]) (.bvar field)

theorem tailAt {a b : Expr} (h : a = b) : LamTail a 0 b := h ▸ .lam_tail_nil _

local macro "lamTails" : tactic => `(tactic|
  (repeat' apply LamTail.lam_tail_step) <;> exact tailAt rfl)

theorem nodeTail : LamTail nodeBody 8 (apps (.bvar 4) [.bvar 1,.bvar 0,recApplied 6 0]) := by
  lamTails

theorem nilTail : LamTail nilBody 6 (.bvar 1) := by
  lamTails

theorem consTail : LamTail consBody 8
    (apps (.bvar 2) [.bvar 1,.bvar 0,recApplied 5 1,recApplied 6 0]) := by
  lamTails

/-- The declared types have Lean's universe and parameter convention. -/
theorem declaredTypes :
    term (declarationNames names [ConLeche.uN]) id formerType =
      .forallE (.sort (.succ (.param ConLeche.uN))) (.sort (.succ (.param ConLeche.uN))) ∧
    term (declarationNames names [ConLeche.uN]) id nodeDeclType =
      .forallE (.sort (.succ (.param ConLeche.uN))) (.forallE (.bvar 0)
        (.forallE (.app (.const forestName [.param ConLeche.uN]) (.bvar 1))
          (.app (.const treeName [.param ConLeche.uN]) (.bvar 2)))) ∧
    term (declarationNames names [ConLeche.uN]) id nilDeclType =
      .forallE (.sort (.succ (.param ConLeche.uN))) (.app (.const forestName [.param ConLeche.uN]) (.bvar 0)) ∧
    term (declarationNames names [ConLeche.uN]) id consDeclType =
      .forallE (.sort (.succ (.param ConLeche.uN)))
        (.forallE (.app (.const treeName [.param ConLeche.uN]) (.bvar 0))
        (.forallE (.app (.const forestName [.param ConLeche.uN]) (.bvar 1))
          (.app (.const forestName [.param ConLeche.uN]) (.bvar 2)))) := ⟨rfl,rfl,rfl,rfl⟩

/-! ## Simple block checks -/

theorem entriesEq : block.entries =
    [⟨treeMember.former,.former 0,1⟩,⟨forestMember.former,.former 1,1⟩,
     ⟨nodeCtor.toConstant,.ctor 0 0,1⟩,⟨nilCtor.toConstant,.ctor 1 0,1⟩,⟨consCtor.toConstant,.ctor 1 1,1⟩,
     ⟨treeMember.recursor,.recursor 0,2⟩,⟨forestMember.recursor,.recursor 1,2⟩] := rfl

theorem formersEq : block.formers =
    [⟨treeMember.former,.former 0,1⟩,⟨forestMember.former,.former 1,1⟩] := rfl

theorem recPrefixEq : block.recPrefix = 6 := rfl

theorem prefixLayout : prefixVars = [A] ++ motives ++ minors := rfl

theorem indexNames : (block.entries.map (·.constant.index)).Nodup := by decide
theorem declNames : (block.entries.map (·.constant.name)).Nodup := by decide
theorem treeRecName : treeMember.recursor.name = .str treeMember.former.name "rec" := rfl
theorem forestRecName : forestMember.recursor.name = .str forestMember.former.name "rec" := rfl

theorem entryNames : ∀ e ∈ block.entries, names.constant e.constant.index = e.constant.name := by
  intro e he
  rw [entriesEq] at he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem typeBounds : ∀ e ∈ block.entries, Closed e.universes e.constant.type := by
  intro e he
  rw [entriesEq] at he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide,by decide,by decide⟩

theorem ruleBounds : ∀ m ∈ block.members, ∀ c ∈ m.ctors,
    Closed (block.numUniverses+block.large.toNat) c.rhs := by
  intro m hm c hc
  change m ∈ [treeMember,forestMember] at hm
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hm
  rcases hm with rfl | rfl
  · change c ∈ [nodeCtor] at hc
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hc
    subst hc; exact ⟨by decide,by decide,by decide⟩
  · change c ∈ [nilCtor,consCtor] at hc
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hc
    rcases hc with rfl | rfl <;> exact ⟨by decide,by decide,by decide⟩

/-! ## Staged contexts and stored types -/

/-- Formation context of constructor and former checks: both formers staged. -/
abbrev ΓF (Γ : Context) (roles : Roles) := withTypes Γ block roles block.formers
/-- Recursor and equation context: every entry staged. -/
abbrev ΓR (Γ : Context) (roles : Roles) := withTypes Γ block roles block.entries

variable {Γ : Context} {roles : Roles} {ann : Nat → Option Nat}

local macro "forestLevels" : tactic => `(tactic|
  repeat' first
  | exact .linst_skip _ _ rfl rfl
  | exact .linsts_skip _ _ rfl rfl
  | exact .linstl_skip _ _ rfl
  | exact .linstls_skip _ _ rfl
  | exact .linsta_nil _
  | exact .linstas_nil _
  | exact .lget_last [] _ _ rfl
  | exact .lget_last [_] _ _ rfl
  | exact .lget_prev [_] _ _ _ (by decide) (.lget_last [] _ _ rfl)
  | apply LInst.linst_pi <;> try rfl
  | apply LInst.linst_app <;> try rfl
  | apply LInst.linst_const <;> try rfl
  | apply LInst.linst_sort <;> try rfl
  | refine LInstA.linsta_snoc [] [] _ _ _ (.linsta_nil _) ?_
  | apply LInstL.linstl_succ
  | apply LInstL.linstl_param
  | apply LInstS.linsts_pi <;> try rfl
  | apply LInstS.linsts_lam <;> try rfl
  | apply LInstS.linsts_app <;> try rfl
  | apply LInstS.linsts_const <;> try rfl
  | apply LInstS.linsts_sort <;> try rfl
  | refine LInstAS.linstas_snoc [_] [_] _ _ _ ?_ ?_
  | refine LInstAS.linstas_snoc [] [] _ _ _ (.linstas_nil _) ?_
  | apply LInstLS.linstls_succ
  | apply LInstLS.linstls_param)

theorem substFormer (w : Level) : LInstS formerType [w] (formerAt w) := by forestLevels
theorem substNode (w : Level) : LInstS nodeDeclType [w] (nodeAtType w) := by forestLevels
theorem substNil (w : Level) : LInstS nilDeclType [w] (nilAtType w) := by forestLevels
theorem substCons (w : Level) : LInstS consDeclType [w] (consAtType w) := by forestLevels

/-- The recursor shift of the declared types, `universes 1 1 = [u]`. -/
theorem shiftFormer : LInst formerType (universes 1 1) (formerAt u) := by forestLevels
theorem shiftNode : LInst nodeDeclType (universes 1 1) (nodeAtType u) := by forestLevels
theorem shiftNil : LInst nilDeclType (universes 1 1) (nilAtType u) := by forestLevels
theorem shiftCons : LInst consDeclType (universes 1 1) (consAtType u) := by forestLevels

/-- Both formers are formed in any context. -/
theorem formedFormer (G : Context) : HasSort G formerType (.succ (.succ w₀)) :=
  ⟨_,piCheck (Γ := G) (A := .sort (.succ w₀)) (B := .sort (.succ w₀))
    (baseFull (.check_sort _ ⟨rfl,rfl⟩)) (baseFull (.check_sort _ ⟨rfl,rfl⟩)) (.limax_same _) rfl,.inl rfl⟩

theorem storedF (e : Entry) (mem : e ∈ block.formers) :
    (ΓF Γ roles).1.constType e.constant.index e.universes e.constant.type 0 :=
  .inr ⟨e,mem,rfl,rfl,rfl⟩

theorem storedR (e : Entry) (mem : e ∈ block.entries) :
    (ΓR Γ roles).1.constType e.constant.index e.universes e.constant.type 0 :=
  .inr ⟨e,mem,rfl,rfl,rfl⟩

theorem treeF : (ΓF Γ roles).1.constType 0 1 formerType 0 :=
  storedF ⟨treeMember.former,.former 0,1⟩ (by rw [formersEq]; exact .head _)
theorem forestF : (ΓF Γ roles).1.constType 1 1 formerType 0 :=
  storedF ⟨forestMember.former,.former 1,1⟩ (by rw [formersEq]; exact .tail _ (.head _))

theorem treeR : (ΓR Γ roles).1.constType 0 1 formerType 0 :=
  storedR ⟨treeMember.former,.former 0,1⟩ (by rw [entriesEq]; exact .head _)
theorem forestR : (ΓR Γ roles).1.constType 1 1 formerType 0 :=
  storedR ⟨forestMember.former,.former 1,1⟩ (by rw [entriesEq]; exact .tail _ (.head _))
theorem nodeR : (ΓR Γ roles).1.constType 2 1 nodeDeclType 0 :=
  storedR ⟨nodeCtor.toConstant,.ctor 0 0,1⟩ (by rw [entriesEq]; repeat' first | exact .head _ | apply List.Mem.tail)
theorem nilR : (ΓR Γ roles).1.constType 3 1 nilDeclType 0 :=
  storedR ⟨nilCtor.toConstant,.ctor 1 0,1⟩ (by rw [entriesEq]; iterate 3 apply List.Mem.tail
                                               exact .head _)
theorem consR : (ΓR Γ roles).1.constType 4 1 consDeclType 0 :=
  storedR ⟨consCtor.toConstant,.ctor 1 1,1⟩ (by rw [entriesEq]; iterate 4 apply List.Mem.tail
                                                exact .head _)
theorem treeRecR : (ΓR Γ roles).1.constType 5 2 treeRecType 0 :=
  storedR ⟨treeMember.recursor,.recursor 0,2⟩ (by rw [entriesEq]; iterate 5 apply List.Mem.tail
                                                  exact .head _)
theorem forestRecR : (ΓR Γ roles).1.constType 6 2 forestRecType 0 :=
  storedR ⟨forestMember.recursor,.recursor 1,2⟩ (by rw [entriesEq]; iterate 6 apply List.Mem.tail
                                                    exact .head _)

/-- A family former applied to a type of its universe. -/
theorem checkFamily {G : Context} {c : Nat} (stored : G.1.constType c 1 formerType 0) (w : Level)
    {X : Expr} (check : Core.Check G.1 G.2 X (.sort (.succ w))) (sc : X.lbr = 0) :
    Core.Check G.1 G.2 (.app (.const c [w]) X) (.sort (.succ w)) :=
  appCheck (Γ := G) (B := .sort (.succ w))
    (baseFull (.check_const _ _ 0 _ _ _ rfl stored (substFormer w) ⟨rfl,rfl⟩)) check sc (Nat.zero_le _)
    ⟨by simpa [Expr.lbr] using sc,rfl⟩

/-! ## Constructor types are formed -/

private theorem outerLevel : LIMaxS (.succ (.succ w₀)) (.succ w₀) (.succ (.succ w₀)) := by
  have off : LOffset w₀ w₀ 0 := .loffset_base _ (by intro a h; cases h)
  exact .limax_pos _ _ _ rfl (.lmax_offset _ _ w₀ 2 1
    (.loffset_succ _ _ _ (.loffset_succ _ _ _ off)) (.loffset_succ _ _ _ off))

private abbrev P₀ := Expr.fvar 0 (.sort (.succ w₀))

private theorem checkP : Core.Check (ΓF Γ roles).1 (ΓF Γ roles).2 P₀ (.sort (.succ w₀)) :=
  baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)

theorem formedNode : HasSort (ΓF Γ roles) nodeDeclType (.succ (.succ w₀)) := by
  let G := ΓF Γ roles
  have t := checkFamily treeF w₀ (checkP (Γ := Γ) (roles := roles)) rfl
  have f := checkFamily forestF w₀ (checkP (Γ := Γ) (roles := roles)) rfl
  have d1 : Core.Check G.1 G.2 (.pi (.app (.const 1 [w₀]) P₀) (.app (.const 0 [w₀]) P₀)) (.sort (.succ w₀)) :=
    piCheck (Γ := G) f t (.limax_same _) rfl
  have d2 : Core.Check G.1 G.2 (.pi P₀ (.pi (.app (.const 1 [w₀]) P₀) (.app (.const 0 [w₀]) P₀)))
      (.sort (.succ w₀)) := piCheck (Γ := G) checkP d1 (.limax_same _) rfl
  exact ⟨_,piCheck (Γ := G) (A := .sort (.succ w₀))
    (B := .pi (.bvar 0) (.pi (.app (.const 1 [w₀]) (.bvar 1)) (.app (.const 0 [w₀]) (.bvar 2))))
    (baseFull (.check_sort _ ⟨rfl,rfl⟩)) d2 outerLevel rfl,.inl rfl⟩

theorem formedNil : HasSort (ΓF Γ roles) nilDeclType (.succ (.succ w₀)) :=
  ⟨_,piCheck (Γ := ΓF Γ roles) (A := .sort (.succ w₀)) (B := .app (.const 1 [w₀]) (.bvar 0))
    (baseFull (.check_sort _ ⟨rfl,rfl⟩)) (checkFamily forestF w₀ checkP rfl) outerLevel rfl,.inl rfl⟩

theorem formedCons : HasSort (ΓF Γ roles) consDeclType (.succ (.succ w₀)) := by
  let G := ΓF Γ roles
  have t := checkFamily treeF w₀ (checkP (Γ := Γ) (roles := roles)) rfl
  have f := checkFamily forestF w₀ (checkP (Γ := Γ) (roles := roles)) rfl
  have d1 : Core.Check G.1 G.2 (.pi (.app (.const 1 [w₀]) P₀) (.app (.const 1 [w₀]) P₀)) (.sort (.succ w₀)) :=
    piCheck (Γ := G) f f (.limax_same _) rfl
  have d2 : Core.Check G.1 G.2 (.pi (.app (.const 0 [w₀]) P₀) (.pi (.app (.const 1 [w₀]) P₀)
      (.app (.const 1 [w₀]) P₀))) (.sort (.succ w₀)) := piCheck (Γ := G) t d1 (.limax_same _) rfl
  exact ⟨_,piCheck (Γ := G) (A := .sort (.succ w₀))
    (B := .pi (.app (.const 0 [w₀]) (.bvar 0)) (.pi (.app (.const 1 [w₀]) (.bvar 1))
      (.app (.const 1 [w₀]) (.bvar 2))))
    (baseFull (.check_sort _ ⟨rfl,rfl⟩)) d2 outerLevel rfl,.inl rfl⟩

/-! ## Terms in the recursor context -/

theorem checkedTA : Core.Check (ΓR Γ roles).1 (ΓR Γ roles).2 TA (.sort l) :=
  checkFamily treeR u (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) rfl
theorem checkedFA : Core.Check (ΓR Γ roles).1 (ΓR Γ roles).2 FA (.sort l) :=
  checkFamily forestR u (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) rfl
theorem checkedA : Core.Check (ΓR Γ roles).1 (ΓR Γ roles).2 A (.sort l) :=
  baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)

theorem checkedNode {a f : Expr}
    (ha : Core.Check (ΓR Γ roles).1 (ΓR Γ roles).2 a A)
    (hf : Core.Check (ΓR Γ roles).1 (ΓR Γ roles).2 f FA)
    (cla : a.lbr = 0) (clf : f.lbr = 0) :
    Core.Check (ΓR Γ roles).1 (ΓR Γ roles).2 (nodeAt A a f) TA := by
  let G := ΓR Γ roles
  have c : Core.Check G.1 G.2 (.const 2 [u]) (nodeAtType u) :=
    baseFull (.check_const _ _ 0 _ _ _ rfl nodeR (substNode u) ⟨rfl,rfl⟩)
  have z : Core.Check G.1 G.2 (.app (.const 2 [u]) A) (.pi A (.pi FA TA)) :=
    appCheck (Γ := G) (B := .pi (.bvar 0) (.pi (.app (.const 1 [u]) (.bvar 1)) (.app (.const 0 [u]) (.bvar 2))))
      c (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) rfl (by decide) ⟨rfl,rfl⟩
  have x : Core.Check G.1 G.2 (apps (.const 2 [u]) [A,a]) (.pi FA TA) :=
    appCheck (Γ := G) (B := .pi FA TA) z ha cla (by decide) ⟨by simp [Expr.lbr,A,cla],rfl⟩
  exact appCheck (Γ := G) (B := TA) x hf clf (by decide) ⟨by simp [Expr.lbr,A,cla,clf],rfl⟩

theorem checkedNil : Core.Check (ΓR Γ roles).1 (ΓR Γ roles).2 (nilAt A) FA :=
  appCheck (Γ := ΓR Γ roles) (B := .app (.const 1 [u]) (.bvar 0))
    (baseFull (.check_const _ _ 0 _ _ _ rfl nilR (substNil u) ⟨rfl,rfl⟩))
    (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) rfl (by decide) ⟨rfl,rfl⟩

theorem checkedCons {t f : Expr}
    (ht : Core.Check (ΓR Γ roles).1 (ΓR Γ roles).2 t TA)
    (hf : Core.Check (ΓR Γ roles).1 (ΓR Γ roles).2 f FA)
    (clt : t.lbr = 0) (clf : f.lbr = 0) :
    Core.Check (ΓR Γ roles).1 (ΓR Γ roles).2 (consAt A t f) FA := by
  let G := ΓR Γ roles
  have c : Core.Check G.1 G.2 (.const 4 [u]) (consAtType u) :=
    baseFull (.check_const _ _ 0 _ _ _ rfl consR (substCons u) ⟨rfl,rfl⟩)
  have z : Core.Check G.1 G.2 (.app (.const 4 [u]) A) (.pi TA (.pi FA FA)) :=
    appCheck (Γ := G) (B := .pi (.app (.const 0 [u]) (.bvar 0)) (.pi (.app (.const 1 [u]) (.bvar 1))
      (.app (.const 1 [u]) (.bvar 2)))) c (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) rfl (by decide) ⟨rfl,rfl⟩
  have x : Core.Check G.1 G.2 (apps (.const 4 [u]) [A,t]) (.pi FA FA) :=
    appCheck (Γ := G) (B := .pi FA FA) z ht clt (by decide) ⟨by simp [Expr.lbr,A,clt],rfl⟩
  exact appCheck (Γ := G) (B := FA) x hf clf (by decide) ⟨by simp [Expr.lbr,A,clt,clf],rfl⟩

theorem checkedMotT {x : Expr} (hx : Core.Check (ΓR Γ roles).1 (ΓR Γ roles).2 x TA) (clx : x.lbr = 0) :
    Core.Check (ΓR Γ roles).1 (ΓR Γ roles).2 (.app mT x) (.sort v) :=
  appCheck (Γ := ΓR Γ roles) (B := .sort v) (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) hx clx (by decide)
    ⟨by simp [Expr.lbr,mT,motTType,TA,treeAt,A,T,clx],rfl⟩

theorem checkedMotF {x : Expr} (hx : Core.Check (ΓR Γ roles).1 (ΓR Γ roles).2 x FA) (clx : x.lbr = 0) :
    Core.Check (ΓR Γ roles).1 (ΓR Γ roles).2 (.app mF x) (.sort v) :=
  appCheck (Γ := ΓR Γ roles) (B := .sort v) (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) hx clx (by decide)
    ⟨by simp [Expr.lbr,mF,motFType,FA,forestAt,A,T,clx],rfl⟩

theorem checkPiAt {G : Context} {d : Nat} {D B : Expr} {i j k : Level}
    (dom : Core.Check G.1 G.2 D (.sort i)) (cod : Core.Check G.1 G.2 B (.sort j))
    (imax : LIMaxS i j k) (fresh : (Expr.pi D (bind d 0 B)).fvb ≤ d)
    (bound : (bind d 0 B).lbr ≤ 1) (restore : plug [.fvar d D] 0 (bind d 0 B) = B)
    (cl : (Expr.pi D (bind d 0 B)).lbr = 0) : Core.Check G.1 G.2 (.pi D (bind d 0 B)) (.sort k) := by
  have opened := plugCorrect [.fvar d D] rfl (bind d 0 B) 0 bound
  rw [restore] at opened
  exact baseFull (.check_pi _ _ _ _ _ _ _ _ _ fresh opened dom (.inl rfl) cod (.inl rfl) imax ⟨cl,rfl⟩)

local macro "forestImax" : tactic => `(tactic|
  first | exact .limax_same _ |
    (apply LIMaxS.limax_plain <;> first | rfl | (intro h; simp_all [l,u,v]) | familyDistinctFact))

/-- `imax l v`: a function from a family value into a motive sort. -/
abbrev lv := Level.imax l v
abbrev llv := Level.imax l lv
abbrev motLevel := Level.max l (.succ v)

theorem sortNodeType : Core.Check (ΓR Γ roles).1 (ΓR Γ roles).2 nodeType (.sort llv) := by
  let G := ΓR Γ roles
  have a : Core.Check G.1 G.2 nodeHead A := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have f : Core.Check G.1 G.2 forestField FA := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have r : Core.Check G.1 G.2 nodeResult (.sort v) := checkedMotT (checkedNode a f rfl rfl) rfl
  have ih : Core.Check G.1 G.2 (.app mF forestField) (.sort v) := checkedMotF f rfl
  have s1 : Core.Check G.1 G.2 (close true [nodeIh] nodeResult) (.sort v) :=
    checkPiAt (G := G) (d := 8) ih r (.limax_same _) (by decide) (by decide) rfl rfl
  have s2 : Core.Check G.1 G.2 (close true [nodeIh,forestField] nodeResult) (.sort lv) :=
    checkPiAt (G := G) (d := 7) checkedFA s1 (by forestImax) (by decide) (by decide) rfl rfl
  exact checkPiAt (G := G) (d := 6) checkedA s2 (by forestImax) (by decide) (by decide) rfl rfl

theorem sortNilType : Core.Check (ΓR Γ roles).1 (ΓR Γ roles).2 nilType (.sort v) :=
  checkedMotF checkedNil rfl

theorem sortConsType : Core.Check (ΓR Γ roles).1 (ΓR Γ roles).2 consType (.sort llv) := by
  let G := ΓR Γ roles
  have t : Core.Check G.1 G.2 consTree TA := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have f : Core.Check G.1 G.2 forestField FA := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have r : Core.Check G.1 G.2 consResult (.sort v) := checkedMotF (checkedCons t f rfl rfl) rfl
  have s1 : Core.Check G.1 G.2 (close true [consIhF] consResult) (.sort v) :=
    checkPiAt (G := G) (d := 9) (checkedMotF f rfl) r (.limax_same _) (by decide) (by decide) rfl rfl
  have s2 : Core.Check G.1 G.2 (close true [consIhF,consIhT] consResult) (.sort v) :=
    checkPiAt (G := G) (d := 8) (checkedMotT t rfl) s1 (.limax_same _) (by decide) (by decide) rfl rfl
  have s3 : Core.Check G.1 G.2 (close true [consIhF,consIhT,forestField] consResult) (.sort lv) :=
    checkPiAt (G := G) (d := 7) checkedFA s2 (by forestImax) (by decide) (by decide) rfl rfl
  exact checkPiAt (G := G) (d := 6) checkedTA s3 (by forestImax) (by decide) (by decide) rfl rfl

theorem sortMotT : Core.Check (ΓR Γ roles).1 (ΓR Γ roles).2 motTType (.sort motLevel) :=
  piCheck (Γ := ΓR Γ roles) checkedTA (baseFull (.check_sort _ ⟨rfl,rfl⟩)) (by familyImaxFact) rfl
theorem sortMotF : Core.Check (ΓR Γ roles).1 (ΓR Γ roles).2 motFType (.sort motLevel) :=
  piCheck (Γ := ΓR Γ roles) checkedFA (baseFull (.check_sort _ ⟨rfl,rfl⟩)) (by familyImaxFact) rfl

theorem sortTreeRec : ∃ k, Core.Check (ΓR Γ roles).1 (ΓR Γ roles).2 treeRecType (.sort k) := by
  let G := ΓR Γ roles
  have m : Core.Check G.1 G.2 treeMajor TA := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have e1 : Core.Check G.1 G.2 (close true [treeMajor] (.app mT treeMajor)) (.sort lv) :=
    checkPiAt (G := G) (d := 6) checkedTA (checkedMotT m rfl) (by forestImax) (by decide) (by decide) rfl rfl
  have e2 : Core.Check G.1 G.2 (close true [treeMajor,hc] (.app mT treeMajor)) (.sort (.imax llv lv)) :=
    checkPiAt (G := G) (d := 5) sortConsType e1 (by forestImax) (by decide) (by decide) rfl rfl
  have e3 : Core.Check G.1 G.2 (close true [treeMajor,hc,hnil] (.app mT treeMajor))
      (.sort (.imax v (.imax llv lv))) :=
    checkPiAt (G := G) (d := 4) sortNilType e2 (by forestImax) (by decide) (by decide) rfl rfl
  have e4 : Core.Check G.1 G.2 (close true [treeMajor,hc,hnil,hn] (.app mT treeMajor))
      (.sort (.imax llv (.imax v (.imax llv lv)))) :=
    checkPiAt (G := G) (d := 3) sortNodeType e3 (by forestImax) (by decide) (by decide) rfl rfl
  have e5 : Core.Check G.1 G.2 (close true [treeMajor,hc,hnil,hn,mF] (.app mT treeMajor))
      (.sort (.imax motLevel (.imax llv (.imax v (.imax llv lv))))) :=
    checkPiAt (G := G) (d := 2) sortMotF e4 (by forestImax) (by decide) (by decide) rfl rfl
  have e6 : Core.Check G.1 G.2 (close true [treeMajor,hc,hnil,hn,mF,mT] (.app mT treeMajor))
      (.sort (.imax motLevel (.imax motLevel (.imax llv (.imax v (.imax llv lv)))))) :=
    checkPiAt (G := G) (d := 1) sortMotT e5 (by forestImax) (by decide) (by decide) rfl rfl
  exact ⟨_,checkPiAt (G := G) (d := 0) (baseFull (.check_sort _ ⟨rfl,rfl⟩)) e6
    (by forestImax) (by decide) (by decide) rfl rfl⟩

theorem sortForestRec : ∃ k, Core.Check (ΓR Γ roles).1 (ΓR Γ roles).2 forestRecType (.sort k) := by
  let G := ΓR Γ roles
  have m : Core.Check G.1 G.2 forestMajor FA := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have e1 : Core.Check G.1 G.2 (close true [forestMajor] (.app mF forestMajor)) (.sort lv) :=
    checkPiAt (G := G) (d := 6) checkedFA (checkedMotF m rfl) (by forestImax) (by decide) (by decide) rfl rfl
  have e2 : Core.Check G.1 G.2 (close true [forestMajor,hc] (.app mF forestMajor)) (.sort (.imax llv lv)) :=
    checkPiAt (G := G) (d := 5) sortConsType e1 (by forestImax) (by decide) (by decide) rfl rfl
  have e3 : Core.Check G.1 G.2 (close true [forestMajor,hc,hnil] (.app mF forestMajor))
      (.sort (.imax v (.imax llv lv))) :=
    checkPiAt (G := G) (d := 4) sortNilType e2 (by forestImax) (by decide) (by decide) rfl rfl
  have e4 : Core.Check G.1 G.2 (close true [forestMajor,hc,hnil,hn] (.app mF forestMajor))
      (.sort (.imax llv (.imax v (.imax llv lv)))) :=
    checkPiAt (G := G) (d := 3) sortNodeType e3 (by forestImax) (by decide) (by decide) rfl rfl
  have e5 : Core.Check G.1 G.2 (close true [forestMajor,hc,hnil,hn,mF] (.app mF forestMajor))
      (.sort (.imax motLevel (.imax llv (.imax v (.imax llv lv))))) :=
    checkPiAt (G := G) (d := 2) sortMotF e4 (by forestImax) (by decide) (by decide) rfl rfl
  have e6 : Core.Check G.1 G.2 (close true [forestMajor,hc,hnil,hn,mF,mT] (.app mF forestMajor))
      (.sort (.imax motLevel (.imax motLevel (.imax llv (.imax v (.imax llv lv)))))) :=
    checkPiAt (G := G) (d := 1) sortMotT e5 (by forestImax) (by decide) (by decide) rfl rfl
  exact ⟨_,checkPiAt (G := G) (d := 0) (baseFull (.check_sort _ ⟨rfl,rfl⟩)) e6
    (by forestImax) (by decide) (by decide) rfl rfl⟩

/-! ## Recursor equations -/

theorem inferTreeRec :
    Core.Infer (ΓR Γ roles).1 (ΓR Γ roles).2 (apps RT prefixVars) (.pi TA (.app mT (.bvar 0))) := by
  let G := ΓR Γ roles
  have r : Core.Infer G.1 G.2 RT treeRecType :=
    baseFull (.infer_const _ _ 0 _ _ _ rfl treeRecR (by forestLevels) ⟨rfl,rfl⟩)
  have a := appInfer (Γ := G) (x := A) r rfl (by decide) ⟨rfl,rfl⟩
  have b := appInfer (Γ := G) (x := mT) a rfl (by decide) ⟨rfl,rfl⟩
  have c := appInfer (Γ := G) (x := mF) b rfl (by decide) ⟨rfl,rfl⟩
  have d := appInfer (Γ := G) (x := hn) c rfl (by decide) ⟨rfl,rfl⟩
  have e := appInfer (Γ := G) (x := hnil) d rfl (by decide) ⟨rfl,rfl⟩
  exact appInfer (Γ := G) (x := hc) e rfl (by decide) ⟨rfl,rfl⟩

theorem inferForestRec :
    Core.Infer (ΓR Γ roles).1 (ΓR Γ roles).2 (apps RF prefixVars) (.pi FA (.app mF (.bvar 0))) := by
  let G := ΓR Γ roles
  have r : Core.Infer G.1 G.2 RF forestRecType :=
    baseFull (.infer_const _ _ 0 _ _ _ rfl forestRecR (by forestLevels) ⟨rfl,rfl⟩)
  have a := appInfer (Γ := G) (x := A) r rfl (by decide) ⟨rfl,rfl⟩
  have b := appInfer (Γ := G) (x := mT) a rfl (by decide) ⟨rfl,rfl⟩
  have c := appInfer (Γ := G) (x := mF) b rfl (by decide) ⟨rfl,rfl⟩
  have d := appInfer (Γ := G) (x := hn) c rfl (by decide) ⟨rfl,rfl⟩
  have e := appInfer (Γ := G) (x := hnil) d rfl (by decide) ⟨rfl,rfl⟩
  exact appInfer (Γ := G) (x := hc) e rfl (by decide) ⟨rfl,rfl⟩

theorem inferNode : Core.Infer (ΓR Γ roles).1 (ΓR Γ roles).2 openedNode nodeResult := by
  let G := ΓR Γ roles
  have r : Core.Infer G.1 G.2 hn nodeType := baseFull (.infer_fvar _ _ ⟨rfl,rfl⟩)
  have a := appInfer (Γ := G) (x := nodeHead) r rfl (by decide) ⟨rfl,rfl⟩
  have b := appInfer (Γ := G) (x := forestField) a rfl (by decide) ⟨rfl,rfl⟩
  exact appInfer (Γ := G) (x := forestCall forestField) b rfl (by decide) ⟨rfl,rfl⟩

theorem inferCons : Core.Infer (ΓR Γ roles).1 (ΓR Γ roles).2 openedCons consResult := by
  let G := ΓR Γ roles
  have r : Core.Infer G.1 G.2 hc consType := baseFull (.infer_fvar _ _ ⟨rfl,rfl⟩)
  have a := appInfer (Γ := G) (x := consTree) r rfl (by decide) ⟨rfl,rfl⟩
  have b := appInfer (Γ := G) (x := forestField) a rfl (by decide) ⟨rfl,rfl⟩
  have c := appInfer (Γ := G) (x := treeCall consTree) b rfl (by decide) ⟨rfl,rfl⟩
  exact appInfer (Γ := G) (x := forestCall forestField) c rfl (by decide) ⟨rfl,rfl⟩

theorem nodeEquation :
    IndexedEquation (ΓR Γ roles) 2 prefixVars [nodeHead,forestField] [] RT
      (nodeAt A nodeHead forestField) nodeBody := by
  constructor
  refine ⟨nodeBody,_,openedNode,nodeResult,nodeResult,?_,nodeTail,?_,?_,inferNode,.inl rfl⟩
  · forestLevels
  · exact plugCorrect _ rfl _ 0 (by decide)
  · exact appInfer (Γ := ΓR Γ roles) (A := TA) (B := .app mT (.bvar 0))
      inferTreeRec rfl (by decide) ⟨rfl,rfl⟩

theorem nilEquation :
    IndexedEquation (ΓR Γ roles) 2 prefixVars [] [] RF (nilAt A) nilBody := by
  constructor
  refine ⟨nilBody,_,hnil,nilType,nilType,?_,nilTail,?_,?_,baseFull (.infer_fvar _ _ ⟨rfl,rfl⟩),.inl rfl⟩
  · forestLevels
  · exact plugCorrect _ rfl _ 0 (by decide)
  · exact appInfer (Γ := ΓR Γ roles) (A := FA) (B := .app mF (.bvar 0))
      inferForestRec rfl (by decide) ⟨rfl,rfl⟩

theorem consEquation :
    IndexedEquation (ΓR Γ roles) 2 prefixVars [consTree,forestField] [] RF
      (consAt A consTree forestField) consBody := by
  constructor
  refine ⟨consBody,_,openedCons,consResult,consResult,?_,consTail,?_,?_,inferCons,.inl rfl⟩
  · forestLevels
  · exact plugCorrect _ rfl _ 0 (by decide)
  · exact appInfer (Γ := ΓR Γ roles) (A := FA) (B := .app mF (.bvar 0))
      inferForestRec rfl (by decide) ⟨rfl,rfl⟩

/-! ## Telescope openings in the formation context -/

theorem atomicStrip {e : Expr} (atom : occurrenceLeaf e = true) : Strips ann e e := by
  refine .keep (.spine_head e (fun f a eq => ?_)) (fun c us eq => ?_)
  · subst e; contradiction
  · subst e; contradiction

theorem familySpine (c : Nat) : Spine (.app (.const c [u]) A) (.const c [u]) [A] :=
  .spine_app _ _ _ _ (.spine_head _ (fun _ _ h => by cases h))

/-- A family domain is kept when its former is not a one-argument wrapper. -/
theorem familyStrip (c : Nat) (notWrapper : ann c ≠ some 1) :
    Strips ann (.app (.const c [u]) A) (.app (.const c [u]) A) := by
  refine .keep (familySpine c) ?_
  intro c' us eq
  obtain ⟨rfl,rfl⟩ := Expr.const.inj eq
  exact notWrapper

local macro "openForestBinder" : tactic => `(tactic|
  refine .pi (.inl rfl) ?_ (.inl rfl) (.inl rfl) ⟨by decide,by decide⟩
      (by simp [Core.TermScoped,A,T,TA,FA,treeAt,forestAt,Expr.fvb,Expr.lbr]) rfl
      (plugCorrect _ rfl _ 0 (by decide)) ?_)

/-- The first former opens its parameter fresh. -/
theorem openTreeFormer : Opens ann (ΓF Γ roles) false 0 (formerAt u) [A] [T] (.sort l) := by
  openForestBinder
  · intro _; exact atomicStrip rfl
  · exact .nil _ rfl

/-- The second former shares the parameter. -/
theorem openForestFormer : Opens ann (ΓF Γ roles) false 1 (formerAt u) [A] [T] (.sort l) := by
  openForestBinder
  · simp
  · exact .nil _ rfl

theorem openNode (forestKept : ann 1 ≠ some 1) :
    Opens ann (ΓF Γ roles) true 1 (nodeAtType u) [A,nodeHead,forestField] [T,A,FA] TA := by
  openForestBinder
  · simp
  · openForestBinder
    · intro _; exact atomicStrip rfl
    · openForestBinder
      · intro _; exact familyStrip 1 forestKept
      · exact .nil _ rfl

theorem openNil : Opens ann (ΓF Γ roles) true 1 (nilAtType u) [A] [T] FA := by
  openForestBinder
  · simp
  · exact .nil _ rfl

theorem openCons (treeKept : ann 0 ≠ some 1) (forestKept : ann 1 ≠ some 1) :
    Opens ann (ΓF Γ roles) true 1 (consAtType u) [A,consTree,forestField] [T,TA,FA] FA := by
  openForestBinder
  · simp
  · openForestBinder
    · intro _; exact familyStrip 0 treeKept
    · openForestBinder
      · intro _; exact familyStrip 1 forestKept
      · exact .nil _ rfl

/-! ## Field sorts -/

theorem normU : LNorm u u := .lnorm_atom _ _ 0 (.loffset_base _ (by intro a h; cases h)) (.inr ⟨1,rfl⟩)
theorem normL : LNorm l l := .lnorm_atom _ _ 1
  (.loffset_succ _ _ _ (.loffset_base _ (by intro a h; cases h))) (.inr ⟨1,rfl⟩)

theorem sortedA : HasSort (ΓF Γ roles) A l := ⟨_,baseFull (.check_fvar _ _ ⟨rfl,rfl⟩),.inl rfl⟩
theorem sortedTA : HasSort (ΓF Γ roles) TA l :=
  ⟨_,checkFamily treeF u (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) rfl,.inl rfl⟩
theorem sortedFA : HasSort (ΓF Γ roles) FA l :=
  ⟨_,checkFamily forestF u (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) rfl,.inl rfl⟩

private theorem twoFieldSorts {x y X Y : Expr} (hX : HasSort (ΓF Γ roles) X l)
    (hY : HasSort (ΓF Γ roles) Y l) :
    IndexedFieldSorts (ΓF Γ roles) [x,y] [X,Y] [] l [l,l] false := by
  refine ⟨rfl,?_,?_⟩
  · intro i a q ha hq
    match i, ha, hq with
    | 0, ha, hq =>
      obtain rfl := Option.some.inj ha; obtain rfl := Option.some.inj hq
      exact ⟨hX,.inr (.geq_eq _ _ _ normL normL)⟩
    | 1, ha, hq =>
      obtain rfl := Option.some.inj ha; obtain rfl := Option.some.inj hq
      exact ⟨hY,.inr (.geq_eq _ _ _ normL normL)⟩
  · simp only [Bool.false_eq_true,false_iff]
    intro all
    have no := all 0 x l rfl rfl
    simp [l,Level.isZero] at no

theorem nodeSorts : IndexedFieldSorts (ΓF Γ roles) [nodeHead,forestField] [A,FA] [] l [l,l] false :=
  twoFieldSorts sortedA sortedFA
theorem nilSorts : IndexedFieldSorts (ΓF Γ roles) [] [] [] l [] true :=
  ⟨rfl,by simp,by simp⟩
theorem consSorts : IndexedFieldSorts (ΓF Γ roles) [consTree,forestField] [TA,FA] [] l [l,l] false :=
  twoFieldSorts sortedTA sortedFA

/-! ## Binder closures -/

local macro "closeForest" : tactic => `(tactic|
  simp [closable,agrees,close,bind,apps,prefixVars,hc,hnil,hn,consType,nilType,nodeType,mT,mF,
    motTType,motFType,treeMajor,forestMajor,nodeHead,consTree,forestField,nodeIh,consIhT,consIhF,
    nodeResult,consResult,A,T,TA,FA,treeAt,forestAt,nodeAt,nilAt,consAt,RT,RF,treeCall,forestCall,
    openedNode,openedCons,Expr.fvb,Expr.lbr])

theorem nodeMinorShape : ClosePi Abs nodeResult [nodeHead,forestField,nodeIh] nodeType :=
  closePis [nodeIh,forestField,nodeHead] _ (by closeForest)
theorem nilMinorShape : ClosePi Abs nilType [] nilType := .close_pi_nil _ rfl
theorem consMinorShape :
    ClosePi Abs consResult [consTree,forestField,consIhT,consIhF] consType :=
  closePis [consIhF,consIhT,forestField,consTree] _ (by closeForest)

theorem nodeBodyShape : CloseLam Abs openedNode (prefixVars ++ [nodeHead,forestField]) nodeBody :=
  closeLams [forestField,nodeHead,hc,hnil,hn,mF,mT,A] _ (by closeForest)
theorem nilBodyShape : CloseLam Abs hnil (prefixVars ++ []) nilBody :=
  closeLams [hc,hnil,hn,mF,mT,A] _ (by closeForest)
theorem consBodyShape : CloseLam Abs openedCons (prefixVars ++ [consTree,forestField]) consBody :=
  closeLams [forestField,consTree,hc,hnil,hn,mF,mT,A] _ (by closeForest)

theorem treeRecShape : ClosePi Abs (.app mT treeMajor) (prefixVars ++ [] ++ [treeMajor]) treeRecType :=
  closePis [treeMajor,hc,hnil,hn,mF,mT,A] _ (by closeForest)
theorem forestRecShape :
    ClosePi Abs (.app mF forestMajor) (prefixVars ++ [] ++ [forestMajor]) forestRecType :=
  closePis [forestMajor,hc,hnil,hn,mF,mT,A] _ (by closeForest)

/-- With large elimination the motive returns `Sort (param 0)`. -/
theorem treeMotiveShape : ClosePi Abs (.pi TA (.sort (.param 0))) [] motTType := .close_pi_nil _ rfl
theorem forestMotiveShape : ClosePi Abs (.pi FA (.sort (.param 0))) [] motFType := .close_pi_nil _ rfl

/-! ## Local order -/

/-- Checks `LocalsAfter` on a list given last element first. -/
def orderedRev (d : Nat) : List Expr → Bool
  | [] => true
  | .fvar depth _ :: rest => decide (arrayFvb rest.reverse ≤ depth) && decide (d ≤ depth) && orderedRev d rest
  | _ :: _ => false

theorem orderedRevSound (d : Nat) : ∀ ys : List Expr, orderedRev d ys = true → LocalsAfter ys.reverse d
  | [], _ => .locals_after_nil _
  | .fvar depth a :: rest, h => by
    simp only [orderedRev,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [List.reverse_cons]
    exact .locals_after_snoc _ _ _ _ h.1.1 h.1.2 (orderedRevSound d rest h.2)
  | .bvar _ :: _, h | .sort _ :: _, h | .const .. :: _, h | .app .. :: _, h | .lam .. :: _, h
  | .pi .. :: _, h | .letE .. :: _, h | .proj .. :: _, h | .natLit _ :: _, h | .strLit _ :: _, h => by
    simp [orderedRev] at h

theorem localsAfter {xs : List Expr} {d : Nat} (h : orderedRev d xs.reverse = true) : LocalsAfter xs d := by
  simpa using orderedRevSound d xs.reverse h

theorem prefixOrder : LocalsAfter (prefixVars ++ [] ++ [treeMajor]) 0 := localsAfter (by decide)
theorem forestPrefixOrder : LocalsAfter (prefixVars ++ [] ++ [forestMajor]) 0 := localsAfter (by decide)
theorem nodeOrder : LocalsAfter ([A] ++ [nodeHead,forestField]) 0 := localsAfter (by decide)
theorem consOrder : LocalsAfter ([A] ++ [consTree,forestField]) 0 := localsAfter (by decide)
theorem nodeFieldOrder : LocalsAfter [nodeHead,forestField] (arrayFvb prefixVars) := localsAfter (by decide)
theorem consFieldOrder : LocalsAfter [consTree,forestField] (arrayFvb prefixVars) := localsAfter (by decide)
theorem nodeHypOrder :
    LocalsAfter [nodeIh] (max (arrayFvb [nodeHead,forestField]) (arrayFvb prefixVars)) := localsAfter (by decide)
theorem consHypOrder :
    LocalsAfter [consIhT,consIhF] (max (arrayFvb [consTree,forestField]) (arrayFvb prefixVars)) :=
  localsAfter (by decide)

/-! ## Block occurrences and recursive fields -/

/-- The block's member families at the shifted universe, in member order. -/
def heads : List Expr := [.const 0 [u],.const 1 [u]]

theorem headsEq : heads = block.members.map (recursiveFamily block) := rfl

theorem headsMember (slot : Nat) :
    IndMember slot heads (decide (slot = 1) || (decide (slot = 0) || false)) :=
  .ind_member_snoc slot 1 [u] [.const 0 [u]] _ (.ind_member_snoc slot 0 [u] [] _ (.ind_member_nil slot))

theorem leafAbsent {e : Expr} (leaf : occurrenceLeaf e = true) : Occurs e heads false :=
  .occurs_leaf _ _ leaf

theorem formerIndependent : Occurs formerType heads false :=
  .occurs_pi _ _ _ false false (.occurs_leaf _ _ rfl) (.occurs_leaf _ _ rfl)

theorem treeOccurs : Occurs TA heads true :=
  .occurs_app _ _ _ true false (.occurs_const _ _ _ _ (headsMember 0)) (.occurs_leaf _ _ rfl)
theorem forestOccurs : Occurs FA heads true :=
  .occurs_app _ _ _ true false (.occurs_const _ _ _ _ (headsMember 1)) (.occurs_leaf _ _ rfl)

theorem treeIndApp : IndApp TA heads 0 [u] [A] 0 :=
  .ind_app _ _ _ _ _ _ _ _ _ (familySpine 0) (atIndex rfl) (.ind_args_base _ _) rfl
theorem forestIndApp : IndApp FA heads 1 [u] [A] 0 :=
  .ind_app _ _ _ _ _ _ _ _ _ (familySpine 1) (atIndex rfl) (.ind_args_base _ _) rfl

theorem treeUniform : Uniform TA heads [A] [u] := .uniform_target _ _ _ _ 0 treeIndApp
theorem forestUniform : Uniform FA heads [A] [u] := .uniform_target _ _ _ _ 1 forestIndApp

theorem treeView : Opens ann (ΓF Γ roles) false 0 TA [] [] TA := .nil _ rfl
theorem forestView : Opens ann (ΓF Γ roles) false 0 FA [] [] FA := .nil _ rfl

theorem treeHypShape : ClosePi Abs (.app (apps mT []) (apps consTree [])) [] (.app mT consTree) :=
  .close_pi_nil _ rfl
theorem forestHypShape : ClosePi Abs (.app (apps mF []) (apps forestField [])) [] (.app mF forestField) :=
  .close_pi_nil _ rfl
theorem treeCallShape :
    CloseLam Abs (.app (apps (apps RT prefixVars) []) (apps consTree [])) [] (treeCall consTree) :=
  .close_lam_nil _ rfl
theorem forestCallShape :
    CloseLam Abs (.app (apps (apps RF prefixVars) []) (apps forestField [])) [] (forestCall forestField) :=
  .close_lam_nil _ rfl

theorem walkedNode : closeArguments [] [] FA = FA := rfl
theorem walkedCons : closeArguments [] [] TA = TA := rfl

/-- `node`: the plain field `a : α`, then the recursive `Forest` field. -/
theorem nodeSeparation : RecursiveSeparation [nodeHead,forestField] [A,FA] [forestField] [] := by
  refine ⟨?_,by simp⟩
  intro i j depth X D hi hr lt hj
  have : j < 2 := (List.getElem?_eq_some_iff.mp hj).1
  have : i < 2 := (List.getElem?_eq_some_iff.mp hi).1
  obtain ⟨rfl,rfl⟩ : i = 0 ∧ j = 1 := by omega
  obtain ⟨rfl,rfl⟩ := Expr.fvar.inj (Option.some.inj hi)
  simp [forestField] at hr

/-- `cons`: the recursive `Tree` field is unused by the later `Forest` domain. -/
theorem consSeparation :
    RecursiveSeparation [consTree,forestField] [TA,FA] [consTree,forestField] [] := by
  refine ⟨?_,by simp⟩
  intro i j depth X D hi hr lt hj
  have : j < 2 := (List.getElem?_eq_some_iff.mp hj).1
  have : i < 2 := (List.getElem?_eq_some_iff.mp hi).1
  obtain ⟨rfl,rfl⟩ : i = 0 ∧ j = 1 := by omega
  obtain ⟨rfl,rfl⟩ := Expr.fvar.inj (Option.some.inj hi)
  obtain rfl := Option.some.inj hj
  rfl

/-! ## Elimination flags -/

theorem largeFlag : block.large = positive l := rfl
theorem recursiveFlag : block.recursive = true := rfl
theorem notK : treeMember.isK = false ∧ forestMember.isK = false := ⟨rfl,rfl⟩
theorem blockLevelSame : BlockLevel l l := .inl rfl

end VLean.Core.Families.Example.TreeForest
