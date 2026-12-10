//! The `generator` rules of the nested public certificate (`docs/nested-public/generator.md`).

use crate::rule::Rule;

pub(super) fn build(_r: &mut Rule<'_>, rule: &str) {
    unreachable!("{rule} has no generator implementation")
}
