//! The `generator` rows (`docs/nested-public/generator.json`). Not emitted yet; see the how-to of
//! [`super`].

use super::cx::Cx;

/// Whether this module emits the family's rows (rather than stating its facts).
pub const EMITS: bool = false;

/// The family's roots among the certificate's judgments.
pub fn roots(_: &mut Cx) {}
