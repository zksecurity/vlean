import Spec.Rules.Families

/-!
The universe formals a family's installer stores: the same fixed list for every
former and constructor, and one more (`motive`) for a large-eliminating recursor.
Their own module so the history interpretation can state the storage.
-/

set_option autoImplicit false
namespace VLean.Core.Families

def familyFormals (k : Nat) : List ConLeche.Name :=
  (List.range k).map (.num .anonymous ·)

def motiveFormal := ConLeche.Name.str .anonymous "motive"

def Block.recFormals (b : Block) : List ConLeche.Name :=
  if b.large then motiveFormal :: familyFormals b.numUniverses else familyFormals b.numUniverses

end VLean.Core.Families
