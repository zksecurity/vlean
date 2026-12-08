import Proof.Families.NestedTypedEmbedding
import Proof.Families.NestedRoseSelectedCert

/-!
# The Rose block's typed certificate

The Rose block's finite strict certificate at the selection gate (`roseBlockCertSel`) embeds into the
typed certificate at the term judgments (`TermInfer termCmp`, `HeadNormal`, `termCmp`), and the actual
declaration check accepts it through `checkDecl_of_typed_prefixWF`: nothing but the certificate, the
read, the pins and the prefix's well-formedness. This validates the assembled relaxed architecture on
the real source block; the strict certificate is the source and no accepted-block premise appears.
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedRoseTypedCert
open VLean.FamilySoundness.NestedRoseBlockCert VLean.FamilySoundness.NestedRoseSelectedCert
  VLean.FamilySoundness.NestedRoseLiteralPass VLean.FamilySoundness.NestedRose
  VLean.FamilySoundness.NestedTypedEmbedding VLean.FamilySoundness.NestedTypedBlock
  VLean.FamilySoundness.NestedTermComparison

/-- **The Rose block's complete typed certificate.** -/
theorem roseBlockCertTyped :
    BlockCertTyped termTy headNf termCmp listEnv roseRecords 0 roseShape s1 [] holes1 rd1 Ms1 g1 Q1 :=
  BlockCertSel.toTerm roseBlockCertSel

/-- **The Rose declaration check through the relaxed architecture**: the actual `checkDecl` at the
verified mode accepts the Rose block from its typed certificate. -/
theorem roseDeclTyped : ConLeche.checkDecl .verified (ConLeche.pureOps .verified) [] listEnv
    (.indDecl roseRecords 0) = .ok (listEnv.pushDelta (ConLeche.blockConstants roseShape) Q1) :=
  checkDecl_of_typed_prefixWF VLean.FamilySoundness.NestedTermComparison.termInfer_termCmp_run headNf_run
    termCmp_sound roseBlockCertTyped roseRead pins1 listWF

end VLean.FamilySoundness.NestedRoseTypedCert
