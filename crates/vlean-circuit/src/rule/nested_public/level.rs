//! The `level` rules of the nested public certificate (`docs/nested-public/level.md`).

use crate::rule::Rule;

pub(super) fn build(_r: &mut Rule<'_>, rule: &str) {
    unreachable!("{rule} has no level implementation")
}
