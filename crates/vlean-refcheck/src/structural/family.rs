use super::*;

pub(crate) fn target_key(row: &RuleInstance) -> [u64; 6] {
    [
        "block",
        "rec_entries",
        "params",
        "shifted",
        "prefix",
        "motives",
    ]
    .map(|key| number(&row.fields, key))
}
