//! Build export objects from their actual fields, before serde_json can interpret
//! a reserved key as a synthetic scalar.
use serde::de::{self, Deserializer, MapAccess, SeqAccess, Visitor};
use serde_json::{value::RawValue, Map, Value};
use std::fmt;

pub fn parse(text: &str) -> serde_json::Result<Value> {
    Node(0).parse(text.trim_start_matches([' ', '\t', '\r', '\n']))
}

struct Node(u8);

impl Node {
    fn parse(self, text: &str) -> serde_json::Result<Value> {
        let mut de = serde_json::Deserializer::from_str(text);
        let value = match text.as_bytes().first() {
            Some(b'{' | b'[') if self.0 >= 127 => {
                return Err(de::Error::custom("recursion limit exceeded"));
            }
            Some(b'{') => de.deserialize_map(self)?,
            Some(b'[') => de.deserialize_seq(self)?,
            _ => return serde_json::from_str(text),
        };
        de.end()?;
        Ok(value)
    }

    fn child(&self, raw: &RawValue) -> serde_json::Result<Value> {
        Node(self.0 + 1).parse(raw.get())
    }
}

impl<'de> Visitor<'de> for Node {
    type Value = Value;

    fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("an export object or array")
    }

    fn visit_seq<A: SeqAccess<'de>>(self, mut seq: A) -> Result<Value, A::Error> {
        let mut values = Vec::new();
        while let Some(raw) = seq.next_element::<&RawValue>()? {
            values.push(self.child(raw).map_err(de::Error::custom)?);
        }
        Ok(Value::Array(values))
    }

    fn visit_map<A: MapAccess<'de>>(self, mut map: A) -> Result<Value, A::Error> {
        let mut fields = Map::new();
        while let Some(key) = map.next_key::<String>()? {
            if matches!(
                key.as_str(),
                "$serde_json::private::Number" | "$serde_json::private::RawValue"
            ) {
                return Err(de::Error::custom("reserved export field"));
            }
            if fields.contains_key(&key) {
                return Err(de::Error::custom("duplicate export field"));
            }
            let raw = map.next_value::<&RawValue>()?;
            fields.insert(key, self.child(raw).map_err(de::Error::custom)?);
        }
        Ok(Value::Object(fields))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reserved_keys_are_rejected_even_in_nested_payloads() {
        for key in [
            r"\u0024serde_json::private::RawValue",
            "$serde_json::private::Number",
        ] {
            let row = format!(r#"{{"meta":[{{"other":0,"{key}":"0"}}]}}"#);
            assert!(parse(&row)
                .unwrap_err()
                .to_string()
                .contains("reserved export field"));
        }
        let row = r#"{"meta":["$serde_json::private::RawValue",184467440737095516170]}"#;
        assert_eq!(
            parse(row).unwrap()["meta"][1].to_string(),
            "184467440737095516170"
        );
    }
}
