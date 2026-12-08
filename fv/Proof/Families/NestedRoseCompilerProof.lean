import Proof.Legacy.Nested
import Proof.Families.NestedRoseData
import Proof.TermAdmission.UserListElimination
import Proof.CoreSoundness.IotaWitness

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedRose
open Core Core.Families Core.Families.Nested CoreSoundness
open Core.Families.Example
open CoreSoundness.IotaWitness (spine)
open VLean.TermAdmission.UserListElimination (before)

def shadowRose : Expr := .const 8 []
def shadowChildren : Expr := .const 9 []
def shadowNode : Expr := .const 10 []
def shadowNil : Expr := .const 11 []
def shadowCons : Expr := .const 12 []

def shadowPrefix : List Expr :=
  let motiveLevel := Level.param 0
  [ .pi shadowRose (.sort motiveLevel),
    .pi shadowChildren (.sort motiveLevel),
    .pi shadowChildren (.pi (.app (.bvar 1) (.bvar 0))
      (.app (.bvar 3) (.app shadowNode (.bvar 1)))),
    .app (.bvar 1) shadowNil,
    .pi shadowRose (.pi shadowChildren (.pi (.app (.bvar 5) (.bvar 1))
      (.pi (.app (.bvar 5) (.bvar 1))
        (.app (.bvar 6) (apps shadowCons [.bvar 3,.bvar 2]))))) ]

def shadowRecType : Expr := shadowPrefix.foldr Expr.pi (.pi shadowRose (.app (.bvar 5) (.bvar 0)))
def shadowAuxType : Expr := shadowPrefix.foldr Expr.pi (.pi shadowChildren (.app (.bvar 4) (.bvar 0)))
def shadowNodeRhs : Expr :=
  shadowPrefix.foldr Expr.lam (.lam shadowChildren (apps (.bvar 3)
    [.bvar 0,call 14 [.bvar 5,.bvar 4,.bvar 3,.bvar 2,.bvar 1] (.bvar 0)]))
def shadowNilRhs : Expr := shadowPrefix.foldr Expr.lam (.bvar 1)
def shadowConsRhs : Expr :=
  let args : List Expr := [.bvar 6,.bvar 5,.bvar 4,.bvar 3,.bvar 2]
  shadowPrefix.foldr Expr.lam (.lam shadowRose (.lam shadowChildren
    (apps (.bvar 2) [.bvar 1,.bvar 0,call 13 args (.bvar 1),call 14 args (.bvar 0)])))

def sRoseName : ConLeche.Name := .str .anonymous "PrivateRose"
def sChildrenName : ConLeche.Name := .str .anonymous "PrivateChildren"

def sRose : Member :=
  ⟨⟨8,sRoseName,.sort one⟩,0,[⟨⟨10,sRoseName.str "node",.pi shadowChildren shadowRose⟩,1,shadowNodeRhs⟩],
    ⟨13,sRoseName.str "rec",shadowRecType⟩,false⟩

def sChildren : Member :=
  ⟨⟨9,sChildrenName,.sort one⟩,0,[
    ⟨⟨11,sChildrenName.str "nil",shadowChildren⟩,0,shadowNilRhs⟩,
    ⟨⟨12,sChildrenName.str "cons",.pi shadowRose (.pi shadowChildren shadowChildren)⟩,2,shadowConsRhs⟩],
    ⟨14,sChildrenName.str "rec",shadowAuxType⟩,false⟩

def shadow : Block := ⟨0,0,[sRose,sChildren],true,true⟩
def hidden : List Nat := [8,9,10,11,12,13,14]
def compiler : Compiler := ⟨before,[source],block.original,[sRose],hidden⟩
def listMember : SourceMember := source.members.headD ⟨⟨0,.anonymous,.sort .zero⟩,0,[]⟩
def copies : Auxiliary := ⟨listMember,sChildren,children,children,[children,.pi rose (.pi children children)]⟩

local macro "publicScope" : tactic => `(tactic|
  simp [PublicSyntax, ScopeClear, Compiler.privateSlot, compiler, hidden, children, rose, nodeHead,
    nilValue, consHead, one, Expr.lbr, Expr.fvb, exprLpb, VLean.TermAdmission.UserListElimination.before,
    VLean.TermAdmission.UserListElimination.block, published, withTypes, Entry.kind,
    VLean.TermAdmission.UserListElimination.roles, Core.Admission.empty,
    Example.ListFamily.blockAt, Example.ListFamily.memberAt, Example.ListFamily.nilCtorAt,
    Example.ListFamily.consCtorAt, Block.entries, Block.formers, Block.constructors, Block.recursors,
    source, listMember, Expr.lbr, Expr.fvb, exprLpb])

theorem sourceAvailable : SourceAvailable before source := by
  constructor
  · intro m h
    change m ∈ [listMember] at h
    obtain rfl := List.mem_singleton.mp h
    exact ⟨0,VLean.TermAdmission.UserListElimination.typedFormer⟩
  · intro m h
    change m ∈ [listMember] at h
    obtain rfl := List.mem_singleton.mp h
    exact .inr ⟨_,.head _,rfl,rfl,rfl,rfl,rfl⟩
  · intro m h
    change m ∈ [listMember] at h
    obtain rfl := List.mem_singleton.mp h
    rfl
  · intro m h j k hj
    change m ∈ [listMember] at h
    obtain rfl := List.mem_singleton.mp h
    match j with
    | 0 =>
      change some _ = some k at hj
      cases hj
      refine ⟨.inr ⟨"nil",rfl,?_⟩,.inr ⟨_,.head _,_,rfl,rfl,rfl⟩,rfl,0,VLean.TermAdmission.UserListElimination.typedNil⟩
      intro _ _ bad
      exact ((by decide : '_' ∉ ("nil" : String).toList) bad).elim
    | 1 =>
      change some _ = some k at hj
      cases hj
      refine ⟨.inr ⟨"cons",rfl,?_⟩,.inr ⟨_,.head _,_,rfl,rfl,rfl⟩,rfl,0,VLean.TermAdmission.UserListElimination.typedCons⟩
      intro _ _ bad
      exact ((by decide : '_' ∉ ("cons" : String).toList) bad).elim
    | j+2 =>
      simp [listMember,source] at hj

theorem leafRose : Occurs rose compiler.heads true :=
  .occurs_const 4 [] _ true (.ind_member_snoc 4 4 [] [] false (.ind_member_nil 4))

theorem leafList : Occurs (.const 0 [.zero]) compiler.heads false :=
  .occurs_const 0 [.zero] _ false (.ind_member_snoc 0 4 [] [] false (.ind_member_nil 0))

theorem listSite : Site compiler children 0 [.zero] [rose] [] := by
  apply Site.hit children 0 1 0 2 1 [.zero] [rose] []
  · trivial
  · exact spine 0 [.zero] [rose]
  · intro m h
    have eq := List.mem_singleton.mp h
    subst m
    decide
  · rfl
  · exact sourceAvailable.data listMember (.head _)
  · rfl
  · exact ⟨rose,.head _,leafRose⟩
  · rfl

theorem listUniform : Uniform children compiler.heads [] compiler.levels :=
  .uniform_app _ _ _ _ _ (.uniform_plain _ _ _ _ leafList)
    (.uniform_target _ _ _ _ 0 (.ind_app rose compiler.heads [] [] 0 4 0 [] []
      (spine 4 [] []) (.get_last [] _ _ rfl) (.ind_args_base _ _) rfl))

theorem roseUniform : Uniform rose compiler.heads [] compiler.levels :=
  .uniform_target _ _ _ _ 0 (.ind_app rose compiler.heads [] [] 0 4 0 [] []
    (spine 4 [] []) (.get_last [] _ _ rfl) (.ind_args_base _ _) rfl)

theorem oneCopy : CopyGroup compiler source [.zero] [rose] [] [copies] := by
  refine ⟨.head _,sourceAvailable,⟨rfl,rfl⟩,.locals_after_nil _,rfl,?_⟩
  intro i s a hs ha
  change [listMember][i]? = some s at hs
  have iz : i = 0 := by
    cases i with
    | zero => rfl
    | succ i => simp at hs
  subst i
  cases hs
  cases ha
  refine ⟨rfl,?_,.close_lam_nil _ rfl,.lam_tail_nil _,⟨rfl,rfl⟩,by trivial⟩
  · exact ⟨_,_,_,VLean.TermAdmission.UserListElimination.substFormer,.pi_tail_step _ _ _ _ (.pi_tail_nil _),
      .inst_skip _ _ _ rfl (by decide),.close_pi_nil _ rfl⟩
private theorem specializesList :
    ∃ levels args params,
      CloseLam Abs (apps (.const copies.source.former.index levels) args) params copies.recipe ∧
      LocalsAfter params 0 ∧
      ∀ (j : Nat) old raw, copies.source.ctors[j]? = some old → copies.rawCtors[j]? = some raw →
        Specialize old.type levels args params raw := by
  refine ⟨[.zero],[rose],[],.close_lam_nil _ rfl,.locals_after_nil _,?_⟩
  intro j old raw oldAt rawAt
  match j with
  | 0 =>
    change some _ = some old at oldAt
    have rawEq : raw = children := (Option.some.inj rawAt).symm
    cases oldAt; subst raw
    exact ⟨_,_,_,VLean.TermAdmission.UserListElimination.substNil,.pi_tail_step _ _ _ _ (.pi_tail_nil _),
      plugCorrect [rose] rfl _ 0 (by decide),.close_pi_nil _ rfl⟩
  | 1 =>
    change some _ = some old at oldAt
    have rawEq : raw = .pi rose (.pi children children) := (Option.some.inj rawAt).symm
    cases oldAt; subst raw
    exact ⟨_,_,_,VLean.TermAdmission.UserListElimination.substCons,.pi_tail_step _ _ _ _ (.pi_tail_nil _),
      plugCorrect [rose] rfl _ 0 (by decide),.close_pi_nil _ rfl⟩
  | j+2 => simp [copies,listMember,source] at oldAt

theorem discoversList : Expand compiler [] [] children shadowChildren [copies] := by
  exact Expand.discover _ _ _ children children 0 0 [.zero] [rose] [] source listMember copies
    listSite (.close_lam_nil _ rfl) (.lam_tail_nil _) (by simp) oneCopy rfl rfl rfl rfl

theorem reusesList : Expand compiler [] [copies] children shadowChildren [copies] :=
  .reuse _ _ _ 0 [.zero] [rose] [] copies listSite (.close_lam_nil _ rfl) (.head _) (.lam_tail_nil _)

theorem scanRose :
    ScanOriginals compiler block.original.members [sRose] [] [copies] := by
  refine .cons _ _ [] [] [] [copies] [copies] rfl ?_ (.nil _)
  refine .cons _ _ _ _ [] [] [] [] [copies] [copies] rfl (.locals_after_nil _)
    (.close_pi_nil _ rfl) ?_ (fun _ => .uniform_pi _ _ _ _ _ listUniform roseUniform)
    (.pi _ _ _ _ _ _ _ discoversList (.constant _ 4 [])) (.close_pi_nil _ rfl) (.nil _)
  exact ⟨by publicScope,by publicScope⟩

theorem scanList : ScanCopies compiler 0 [copies] [copies] := by
  refine .next 0 copies [copies] [copies] [copies] rfl specializesList ?_ (.done [copies])
  refine .cons _ _ _ _ _ _ [] _ _ _ rfl (.locals_after_nil _) (.close_pi_nil _ rfl)
    ⟨by publicScope,by publicScope⟩ (fun h => nomatch h) reusesList (.close_pi_nil _ rfl) ?_
  refine .cons _ _ _ _ [] [] [] _ _ _ rfl (.locals_after_nil _) (.close_pi_nil _ rfl)
    ⟨by publicScope,by publicScope⟩ (fun h => nomatch h)
    (.pi _ _ _ _ _ _ _ (.constant _ 4 []) (.pi _ _ _ _ _ _ _ reusesList reusesList))
    (.close_pi_nil _ rfl) (.nil _)

end VLean.FamilySoundness.NestedRose
