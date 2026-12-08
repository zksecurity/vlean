import Proof.Families.NestedSelectedBlock
import Proof.Families.NestedRoseBlockCert

/-!
# The Rose block's certificate at the selection gate

The finite all-match certificate of the Rose block is a certificate at the selection gate
(`blockCert_toSelect`), so the new gate is non-vacuous on the actual source block.
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedRoseSelectedCert
open VLean.FamilySoundness.NestedRoseBlockCert VLean.FamilySoundness.NestedSelectedBlock
  VLean.FamilySoundness.NestedRoseLiteralPass VLean.FamilySoundness.NestedRose

theorem roseBlockCertSel : BlockCertSel listEnv roseRecords 0 roseShape s1 [] holes1 rd1 Ms1 g1 Q1 :=
  blockCert_toSelect blockCert

end VLean.FamilySoundness.NestedRoseSelectedCert
