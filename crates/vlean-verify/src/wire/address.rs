//! Text encoding for addresses in claims, JSON output and CLI arguments.
//! Internal digests and raw hash inputs keep the ordinary Hex encoding.
use super::{h, Hex};
use serde::{de::Error, Deserialize, Deserializer, Serializer};

impl Hex {
    /// Format a declaration digest with the protocol and toolchain it belongs to.
    pub fn to_address_string(self) -> String {
        format!("{}{self}", h::ADDRESS_PREFIX)
    }
}

pub fn parse(input: &str) -> Result<Hex, String> {
    input
        .strip_prefix(h::ADDRESS_PREFIX)
        .ok_or_else(|| format!("expected address prefix {}", h::ADDRESS_PREFIX))?
        .parse()
        .map_err(|e: eyre::Report| e.to_string())
}

pub(crate) fn serialize<S: Serializer>(value: &Hex, s: S) -> Result<S::Ok, S::Error> {
    s.serialize_str(&value.to_address_string())
}

pub(super) fn deserialize<'de, D: Deserializer<'de>>(d: D) -> Result<Hex, D::Error> {
    parse(&String::deserialize(d)?).map_err(D::Error::custom)
}

pub(super) fn serialize_list<S: Serializer>(values: &[Hex], s: S) -> Result<S::Ok, S::Error> {
    s.collect_seq(values.iter().map(|value| value.to_address_string()))
}

pub(crate) fn serialize_optional_list<S: Serializer>(
    values: &Option<Vec<Hex>>,
    s: S,
) -> Result<S::Ok, S::Error> {
    match values {
        None => s.serialize_none(),
        Some(values) => serialize_list(values, s),
    }
}

pub(super) fn deserialize_list<'de, D: Deserializer<'de>>(d: D) -> Result<Vec<Hex>, D::Error> {
    #[derive(Deserialize)]
    struct Address(#[serde(deserialize_with = "deserialize")] Hex);
    Ok(Vec::<Address>::deserialize(d)?
        .into_iter()
        .map(|a| a.0)
        .collect())
}
