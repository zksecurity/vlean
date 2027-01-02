//! Build export objects from their actual fields, before serde_json can interpret
//! a reserved key as a synthetic scalar.
use serde::de::{self, Deserializer, MapAccess, SeqAccess, Visitor};
use serde_json::{value::RawValue, Map, Value};
use std::fmt;

pub fn parse(text: &str) -> serde_json::Result<Value> {
    Node(0, Context::Schema).parse(text.trim_start_matches([' ', '\t', '\r', '\n']))
}

// Inspect raw number tokens before serde_json can round a large integer or
// turn -0 into 0. Only num.i is an unbounded JSON integer in the schema.
#[derive(Clone, Copy)]
enum Context {
    Schema,
    NumericName,
    Hints,
    MData,
    Ignored,
}

struct Node(u8, Context);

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

    fn child(&self, key: &str, raw: &RawValue) -> serde_json::Result<Value> {
        use Context::*;
        let text = raw.get();
        let number = matches!(text.as_bytes().first(), Some(b'0'..=b'9' | b'-'));
        let context = match (self.0, self.1, key) {
            (0, _, "meta") => Ignored,
            (0, _, "mdata") => MData,
            (0, _, "num") => NumericName,
            (1, MData, "expr") => Schema,
            (1, MData, _) | (_, Ignored, _) => Ignored,
            (1, NumericName, "i") => {
                if !number {
                    return Err(de::Error::custom("invalid numeric name"));
                }
                if !crate::canonical_nat(text) {
                    return Err(de::Error::custom("invalid natural number"));
                }
                return Ok(Value::String(text.to_owned()));
            }
            (1, _, "hints") | (_, Hints, _) => Hints,
            _ => Schema,
        };
        if number && !matches!(context, Ignored) && !crate::canonical_nat(text) {
            return Err(de::Error::custom(if matches!(context, Hints) {
                "invalid reducibility hint"
            } else {
                "invalid natural number"
            }));
        }
        Node(self.0 + 1, context).parse(text)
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
            values.push(self.child("", raw).map_err(de::Error::custom)?);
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
            let value = self.child(&key, raw).map_err(de::Error::custom)?;
            fields.insert(key, value);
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
        assert!(parse(row).is_ok());
    }

    #[test]
    fn inspect_numeric_names_before_json_conversion() {
        let row = |n: &str| format!(r#"{{"in":1,"num":{{"i":{n},"pre":0}}}}"#);
        let big = "184467440737095516170".repeat(40);
        assert_eq!(parse(&row(&big)).unwrap()["num"]["i"], big);
        for n in ["-0", "0e1", "1.0", "00", r#""0""#] {
            assert!(parse(&row(n)).is_err(), "{n}");
        }
    }
}
