//! A row's fields built by name, and the header fields that many rows carry (`NpHdr`, `NpHdrA`).

use super::cx::Cx;
use super::sink::Id;
use super::{header, pending};

/// The fields of a row, by name.
#[derive(Default)]
pub struct Row(Vec<(String, u64)>);

impl Row {
    pub fn new() -> Row {
        Row::default()
    }

    /// Add the field `k`.
    pub fn n(mut self, k: &str, v: u64) -> Row {
        self.0.push((k.to_string(), v));
        self
    }

    /// Add the fields `fs`.
    pub fn all(mut self, fs: Vec<(String, u64)>) -> Row {
        self.0.extend(fs);
        self
    }

    /// The fields.
    pub fn into_fields(self) -> Vec<(String, u64)> {
        self.0
    }

    /// Add the row, keyed (`block`, `first` first).
    pub fn keyed(self, cx: &mut Cx, rule: &str) {
        let fs: Vec<(&str, u64)> = self.0.iter().map(|(k, v)| (k.as_str(), *v)).collect();
        cx.keyed(rule, &fs);
    }

    /// Add the row, unkeyed.
    pub fn row(self, cx: &mut Cx, rule: &str) {
        let fs: Vec<(&str, u64)> = self.0.iter().map(|(k, v)| (k.as_str(), *v)).collect();
        cx.row(rule, &fs);
    }
}

/// The names of `NpHdr`'s fields after `K`, in order.
pub const HDR: [&str; 16] = [
    "q",
    "nu",
    "n_p",
    "large",
    "k",
    "n_recs",
    "n_aux",
    "n_slots",
    "n_cls",
    "n_minors",
    "n_rules_tot",
    "n_tbls",
    "rec_prefix",
    "sort",
    "is_prop",
    "recursive",
];

/// The names of `NpHdrA`'s fields after `K`, in order.
pub const HDRA: [&str; 12] = [
    "params",
    "holes",
    "t_holes",
    "phs",
    "chs",
    "id_lv",
    "sh_lv",
    "rec_lv",
    "elim",
    "names",
    "recs",
    "member_apps",
];

/// `NpHdr`'s fields as row fields named `{prefix}{name}`.
pub fn hdr(cx: &mut Cx, prefix: &str) -> Vec<(String, u64)> {
    let h = header::hdr(cx);
    named(prefix, &HDR, &h)
}

/// `NpHdrA`'s fields as row fields named `{prefix}{name}`.
pub fn hdra(cx: &mut Cx, prefix: &str) -> Vec<(String, u64)> {
    let a = pending::hdra(cx);
    named(prefix, &HDRA, &a)
}

fn named(prefix: &str, names: &[&str], values: &[Id]) -> Vec<(String, u64)> {
    names
        .iter()
        .zip(values)
        .map(|(n, v)| (format!("{prefix}{n}"), *v))
        .collect()
}
