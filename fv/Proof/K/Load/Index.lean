import Proof.K.Load.Sites.Part1
import Proof.K.Load.Sites.Part2
import Proof.K.Load.Sites.Part3
import Proof.K.Load.Sites.Part4

/-! The bus index of the production key. `Loaded.index` lists every bus with
its sites, and `Loaded.indexed` proves that no interaction is missing. -/

set_option autoImplicit false
set_option maxRecDepth 100000

index_sites 255
