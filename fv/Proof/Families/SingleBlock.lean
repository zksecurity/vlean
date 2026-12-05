import Proof.Families.Former
import Proof.Families.Plain

set_option autoImplicit false
namespace VLean.Core.Families
open VLean.CoreSoundness
open ConLeche.Model ConLeche.Sem ConLeche.SetTheory

def Constant.translate (d : Constant) (n : Names) (ps : List ConLeche.Name) : ConLeche.ConstantVal :=
  ⟨n.constant d.index,ps,term (declarationNames n ps) id d.type⟩

def familyFormals (k : Nat) : List ConLeche.Name :=
  (List.range k).map (.num .anonymous ·)

def motiveFormal := ConLeche.Name.str .anonymous "motive"

def Block.recFormals (b : Block) : List ConLeche.Name :=
  if b.large then motiveFormal :: familyFormals b.numUniverses else familyFormals b.numUniverses

def blockRule (b : Block) (n : Names) (c : Constructor) : ConLeche.RecRule :=
  ⟨n.constant c.index,c.numFields,.plain,term (declarationNames n b.recFormals) id c.rhs⟩

-- The declared former keeps its original type. Only the interpretation's
-- telescope uses the head-normalized type supplied by the opening.
def singleBlock (b : Block) (m : Member) (n : Names)
    (normalized : ConLeche.Expr) (result : ConLeche.Level) : ConLeche.BlockShape :=
  let ps := familyFormals b.numUniverses
  let cv := m.former.translate n ps
  let ctors := m.ctors.map fun c => (c.toConstant.translate n ps,c.numFields)
  let r := m.recursor.translate n b.recFormals
  { members := [⟨{ cv with type := normalized },cv,m.numIndices,ctors⟩]
    recs := [⟨r,b.recPrefix,b.recPrefix+m.numIndices,0,m.ctors.map (blockRule b n),m.isK⟩]
    nP := b.numParams
    elim := if b.large then motiveFormal else .anonymous
    resSort := result
    large := b.large
    isProp := result.isAlwaysZero }

theorem singleBlock_eta (b : Block) (member : Member) (names : Names)
    (norm : ConLeche.Expr) (result : ConLeche.Level) :
    (ConLeche.blockCapsAt (singleBlock b member names norm result) 0 b.recursive).eta =
      member.eta b := by
  cases h : member.ctors with
  | nil => simp [singleBlock,ConLeche.blockCapsAt,Member.eta,h,List.getD]
  | cons c cs =>
    cases cs <;> simp [singleBlock,ConLeche.blockCapsAt,Member.eta,h,List.getD]

-- A former already written as its Pi telescope gives the fixed-point
-- interpretation directly. The block, its data and its caps are fixed by
-- the terms; there is no block-reader or semantic-equality premise here.
theorem installSyntacticFormer {b : Block} {member : Member} {roles : Roles} {Γ : Context}
    {annotations : Nat → Option Nat}
    (family : PlainMember roles annotations Γ b member) (closed : Closed b.numUniverses member.former.type)
    (names : Names) (domains : List ConLeche.Expr) (result : ConLeche.Level)
    (tele : (member.former.translate names (familyFormals b.numUniverses)).type.stripPis b.numParams =
      some (domains,.sort result))
    {V : Type _} [ConLeche.SetTheory V] {env : ConLeche.Env} (m : EnvModel V env)
    (ag : CoreSoundness.Recursive.Agreements Γ.1 Γ.2 (declarationNames names (familyFormals b.numUniverses)) env)
    (fresh : env.find? (names.constant member.former.index) = none)
    (ordinary : ConLeche.reservedBasisNames.contains (names.constant member.former.index) = false)
    (lit : ConLeche.litGuardNames.contains (names.constant member.former.index) = false)
    (op : names.constant member.former.index ∉ ConLeche.natOpNames)
    (divmod : names.constant member.former.index ∉ ConLeche.natDivModNames)
    (off : OffBase env m.M) (cover : LfpCover m []) :
    let cv := member.former.translate names (familyFormals b.numUniverses)
    let p := singleBlock b member names cv.type result
    let caps := ConLeche.blockCapsAt p 0 b.recursive
    let E := env.consC (.indInfo cv caps)
    ∃ m' : EnvModel V E, AgreeOn env m.M m'.M ∧ OffBase E m'.M ∧
      LfpCover m' [cv.name] ∧ m'.M cv.name = (BlockData.ofRun m.M p [[]]).formerLeaf 0 ∧
      E.find? cv.name = some (.indInfo cv caps) ∧ m'.lfpBlocks = m.lfpBlocks := by
  dsimp only
  let cv := member.former.translate names (familyFormals b.numUniverses)
  apply installFormer family.formed closed (singleBlock b member names cv.type result) [[]] (Nat.zero_lt_succ 0) names _ rfl
    (by change (familyFormals _).length = _; simp [familyFormals]) rfl domains result
    _ (fun _ => rfl) m (fun _ => rfl) ag fresh ordinary lit op divmod off cover
  change _root_.ConLeche.Expr.stripPis (b.numParams + member.numIndices) cv.type = _
  simpa only [family.indexFree,Nat.add_zero] using tele

end VLean.Core.Families
