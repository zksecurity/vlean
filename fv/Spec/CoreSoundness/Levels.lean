import Spec.DefEqInclusion.Translation
import Spec.Rules.LevelOrder

set_option autoImplicit false

namespace VLean.CoreSoundness

-- Universe parameters in the circuit are positional. At a use site the assignment
-- at position i is the ambient assignment at the name chosen for that position.
def value (assignment : Nat → Nat) : Level → Nat
  | .zero => 0
  | .param i => assignment i
  | .succ u => value assignment u + 1
  | .max u v => max (value assignment u) (value assignment v)
  | .imax u v => if value assignment v = 0 then 0 else max (value assignment u) (value assignment v)

end VLean.CoreSoundness
