import Proof.K.Nested.Formation.SourceGroup.History
import Proof.K.Nested.Formation.SourceGroup.Witness
import Proof.K.Nested.Formation.SourceGroup.Check

/-! The source group behind a block type request.

A block type row of the View asks bus 250 for a completed block specification
prefix at a structural root, and publishes the bound root over it and an
interface root. `View.SourceGroupReads` states what that lookup has to mean for
`View.blockType_of_request`. This folder proves it.

* `Inventory` lists the prefix row of AIR 208, the only provider of bus 250,
  and `Check` matches it on a concrete key with mutation controls.
* `Prefix` opens a request at any index to the block header and that many
  digests in order (`prefix_of_request`).
* `Root` specializes to the completed prefix and shows that it agrees with
  every logged opening of its root, in particular with the root that a nested
  block publishes in the batch (`completed_agrees`, `completed_agrees_published`).
* `Row` states what the reader opens for one request (`blockType_opens`).
* `Groups` assigns a family to each bound root from logged evidence of the
  families (`Rooted`, `Families`, `Homed`, `groupAt`, `groupAt_member`).
* `Reads` derives `View.SourceGroupReads` and `View.BlockMembers`, and
  `History` derives `Batch.GroupsAt`.
* `Witness` shows that the hypotheses hold together at two families with one
  structural root, and that no table by structural root answers both. -/
