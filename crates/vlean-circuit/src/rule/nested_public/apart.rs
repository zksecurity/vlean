//! The `apart` rules of the nested public certificate (`docs/nested-public/apart.md`).

use crate::rule::Rule;

pub(super) fn build(_r: &mut Rule<'_>, rule: &str) {
    unreachable!("{rule} has no apart implementation")
}
