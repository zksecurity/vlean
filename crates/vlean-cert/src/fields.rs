//! Named rule and import fields, stored flat in name order.
//!
//! Names from the built-in schemas point to one shared table, so a row allocates only its entry
//! buffer. Any other name comes from untrusted input and is owned by its map.
use crate::{
    schema::{catalog, premise_rank_index, premise_rank_key, NameMap, PREMISE_RANK_KEYS},
    Field,
};
use serde::{
    de::{MapAccess, Visitor},
    Deserialize, Deserializer, Serialize, Serializer,
};
use std::{cmp::Ordering, collections::BTreeSet, fmt, ops::Index, sync::OnceLock};

/// A schema name. Its position in the sorted table orders it among schema names.
#[derive(Debug)]
pub struct Name {
    text: String,
    order: u32,
    /// The premise index, for a premise rank field.
    pub(crate) premise: Option<u32>,
}

struct Names {
    /// Sorted by text.
    list: &'static [Name],
    premises: Vec<&'static Name>,
    index: NameMap<&'static Name>,
    single: [Option<&'static Name>; 256],
}

fn names() -> &'static Names {
    static LIST: OnceLock<Vec<Name>> = OnceLock::new();
    static NAMES: OnceLock<Names> = OnceLock::new();
    NAMES.get_or_init(|| {
        let list = LIST.get_or_init(|| {
            let rules = catalog().rules.iter().flat_map(|s| s.fields.keys());
            let imports = catalog().imports.iter().flat_map(|s| s.fields.keys());
            let texts: BTreeSet<&str> = rules
                .chain(imports)
                .map(String::as_str)
                .chain(PREMISE_RANK_KEYS)
                .collect();
            texts
                .into_iter()
                .zip(0..)
                .map(|(text, order)| Name {
                    text: text.into(),
                    order,
                    premise: premise_rank_index(text).map(|index| index as u32),
                })
                .collect()
        });
        let index: NameMap<_> = list.iter().map(|name| (name.text.as_str(), name)).collect();
        let mut single = [None; 256];
        for name in list {
            if let [byte] = name.text.as_bytes() {
                single[*byte as usize] = Some(name);
            }
        }
        Names {
            single,
            list,
            premises: PREMISE_RANK_KEYS.iter().map(|key| index[key]).collect(),
            index,
        }
    })
}

/// The shared entry of a schema name.
#[inline]
pub(crate) fn known(text: &str) -> Option<&'static Name> {
    // Expression operands (e, t, f, a, ...) dominate field lookups.
    match text.as_bytes() {
        [byte] => names().single[*byte as usize],
        _ => names().index.get(text).copied(),
    }
}

/// Every schema name is `Known`, so equal keys have the same variant.
#[derive(Clone)]
pub enum Key {
    Known(&'static Name),
    // Boxed to keep entries small; iteration lends the `String` itself.
    #[allow(clippy::box_collection)]
    Other(Box<String>),
}

impl Key {
    fn text(&self) -> &String {
        match self {
            Self::Known(name) => &name.text,
            Self::Other(text) => text,
        }
    }
    fn into_text(self) -> String {
        match self {
            Self::Known(name) => name.text.clone(),
            Self::Other(text) => *text,
        }
    }
}
impl From<&str> for Key {
    fn from(text: &str) -> Self {
        known(text).map_or_else(|| Self::Other(Box::new(text.into())), Self::Known)
    }
}
impl From<String> for Key {
    fn from(text: String) -> Self {
        known(&text).map_or_else(|| Self::Other(Box::new(text)), Self::Known)
    }
}
impl PartialEq for Key {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Known(a), Self::Known(b)) => std::ptr::eq(*a, *b),
            (Self::Other(a), Self::Other(b)) => a == b,
            _ => false,
        }
    }
}
impl Eq for Key {}
impl Ord for Key {
    fn cmp(&self, other: &Self) -> Ordering {
        match (self, other) {
            (Self::Known(a), Self::Known(b)) => a.order.cmp(&b.order),
            _ => self.text().cmp(other.text()),
        }
    }
}
impl PartialOrd for Key {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

/// The place of one name in a map, as returned by `Fields::entry`.
pub struct Place<'a> {
    fields: &'a mut Fields,
    key: Key,
}
impl<'a> Place<'a> {
    pub fn or_insert(self, value: Field) -> &'a mut Field {
        let Self { fields, key } = self;
        let at = match fields.entries.binary_search_by(|entry| entry.0.cmp(&key)) {
            Ok(at) => at,
            Err(at) => {
                fields.entries.insert(at, (key, value));
                at
            }
        };
        &mut fields.entries[at].1
    }
}

type Entry = (Key, Field);
type Lend<'a, T> = fn(&'a T) -> (&'a String, &'a Field);
type LendMut<'a, T> = fn(&'a mut T) -> (&'a String, &'a mut Field);
pub type Iter<'a> = std::iter::Map<std::slice::Iter<'a, Entry>, Lend<'a, Entry>>;
pub type IterMut<'a> = std::iter::Map<std::slice::IterMut<'a, Entry>, LendMut<'a, Entry>>;
pub type IntoIter = std::iter::Map<std::vec::IntoIter<Entry>, fn(Entry) -> (String, Field)>;

/// A map from field names to values with the interface, order, and serialized form of
/// `BTreeMap<String, Field>`.
#[derive(Clone, Default, PartialEq, Eq)]
pub struct Fields {
    /// Strictly increasing by name.
    entries: Vec<Entry>,
}

impl Fields {
    pub const fn new() -> Self {
        Self {
            entries: Vec::new(),
        }
    }
    /// Integer fields and the ranks of the premises at the given indices. As with successive
    /// insertions, the last value of a repeated name is kept.
    pub fn from_integers(fields: &[(&str, u64)], premises: &[(usize, u64)]) -> Self {
        if let Some(out) = Self::from_known_integers(fields, premises) {
            return out;
        }
        let mut out = Self::new();
        for &(name, value) in fields {
            out.put(name.into(), Field::Integer(value));
        }
        for &(index, rank) in premises {
            out.put((&*premise_rank_key(index)).into(), Field::Integer(rank));
        }
        out
    }
    /// Order small keys on the stack, then write each entry once. None if a name is foreign or
    /// repeated, or the row is long.
    fn from_known_integers(fields: &[(&str, u64)], premises: &[(usize, u64)]) -> Option<Self> {
        const SHORT: usize = 32;
        let len = fields.len() + premises.len();
        let mut keys = [(0u32, 0u32); SHORT];
        let keys = keys.get_mut(..len)?;
        let names = names();
        let given = fields.iter().map(|&(name, _)| known(name));
        let ranks = premises
            .iter()
            .map(|&(index, _)| names.premises.get(index).copied());
        for (at, name) in given.chain(ranks).enumerate() {
            let key = (name?.order, at as u32);
            let mut hole = at;
            while hole > 0 && keys[hole - 1].0 >= key.0 {
                if keys[hole - 1].0 == key.0 {
                    return None;
                }
                keys[hole] = keys[hole - 1];
                hole -= 1;
            }
            keys[hole] = key;
        }
        let entries = keys.iter().map(|&(order, at)| {
            let at = at as usize;
            let value = match fields.get(at) {
                Some(field) => field.1,
                None => premises[at - fields.len()].1,
            };
            let name = &names.list[order as usize];
            (Key::Known(name), Field::Integer(value))
        });
        Some(Self {
            entries: entries.collect(),
        })
    }
    /// Restore the order of entries collected in any order; later duplicates win.
    fn from_entries(mut entries: Vec<Entry>) -> Self {
        if !entries.is_sorted_by(|a, b| a.0 < b.0) {
            entries.sort_by(|a, b| a.0.cmp(&b.0));
            entries.dedup_by(|later, kept| {
                let repeated = later.0 == kept.0;
                if repeated {
                    std::mem::swap(later, kept);
                }
                repeated
            });
        }
        Self { entries }
    }
    fn put(&mut self, key: Key, value: Field) -> Option<Field> {
        if self.entries.last().is_none_or(|last| last.0 < key) {
            self.entries.push((key, value));
            return None;
        }
        match self.entries.binary_search_by(|entry| entry.0.cmp(&key)) {
            Ok(at) => Some(std::mem::replace(&mut self.entries[at].1, value)),
            Err(at) => {
                self.entries.insert(at, (key, value));
                None
            }
        }
    }
    fn position(&self, name: &str) -> Option<usize> {
        match known(name) {
            Some(name) => self.position_of(name),
            None => self
                .entries
                .iter()
                .position(|(key, _)| matches!(key, Key::Other(text) if **text == *name)),
        }
    }
    fn position_of(&self, name: &'static Name) -> Option<usize> {
        self.entries
            .iter()
            .position(|(key, _)| matches!(key, Key::Known(key) if std::ptr::eq(*key, name)))
    }
    pub fn len(&self) -> usize {
        self.entries.len()
    }
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }
    pub fn clear(&mut self) {
        self.entries.clear();
    }
    pub fn insert(&mut self, name: String, value: Field) -> Option<Field> {
        self.put(name.into(), value)
    }
    pub fn entry(&mut self, name: String) -> Place<'_> {
        let key = name.into();
        Place { fields: self, key }
    }
    pub fn remove<Q: AsRef<str> + ?Sized>(&mut self, name: &Q) -> Option<Field> {
        let at = self.position(name.as_ref())?;
        Some(self.entries.remove(at).1)
    }
    pub fn get<Q: AsRef<str> + ?Sized>(&self, name: &Q) -> Option<&Field> {
        self.position(name.as_ref()).map(|at| &self.entries[at].1)
    }
    pub fn get_mut<Q: AsRef<str> + ?Sized>(&mut self, name: &Q) -> Option<&mut Field> {
        self.position(name.as_ref())
            .map(|at| &mut self.entries[at].1)
    }
    pub fn contains_key<Q: AsRef<str> + ?Sized>(&self, name: &Q) -> bool {
        self.position(name.as_ref()).is_some()
    }
    pub fn retain(&mut self, mut keep: impl FnMut(&String, &mut Field) -> bool) {
        self.entries
            .retain_mut(|(key, value)| keep(key.text(), value));
    }
    pub fn iter(&self) -> Iter<'_> {
        self.entries.iter().map(|(key, value)| (key.text(), value))
    }
    pub fn iter_mut(&mut self) -> IterMut<'_> {
        self.entries
            .iter_mut()
            .map(|(key, value)| (key.text(), value))
    }
    pub fn keys(&self) -> impl DoubleEndedIterator<Item = &String> + ExactSizeIterator + Clone {
        self.entries.iter().map(|(key, _)| key.text())
    }
    pub fn values(&self) -> impl DoubleEndedIterator<Item = &Field> + ExactSizeIterator + Clone {
        self.entries.iter().map(|(_, value)| value)
    }
    pub fn values_mut(
        &mut self,
    ) -> impl DoubleEndedIterator<Item = &mut Field> + ExactSizeIterator {
        self.entries.iter_mut().map(|(_, value)| value)
    }

    /// Entries in name order, with the shared name of each schema field.
    pub(crate) fn names(&self) -> impl Iterator<Item = (Option<&'static Name>, &Field)> {
        self.entries.iter().map(|(key, value)| match key {
            Key::Known(name) => (Some(*name), value),
            Key::Other(_) => (None, value),
        })
    }
    pub(crate) fn known(&self, name: &'static Name) -> Option<&Field> {
        self.position_of(name).map(|at| &self.entries[at].1)
    }
}

impl fmt::Debug for Fields {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_map().entries(self).finish()
    }
}
impl<Q: AsRef<str> + ?Sized> Index<&Q> for Fields {
    type Output = Field;
    fn index(&self, name: &Q) -> &Field {
        self.get(name).expect("no entry found for key")
    }
}
impl FromIterator<(String, Field)> for Fields {
    fn from_iter<I: IntoIterator<Item = (String, Field)>>(fields: I) -> Self {
        Self::from_entries(
            fields
                .into_iter()
                .map(|(name, value)| (name.into(), value))
                .collect(),
        )
    }
}
impl<const N: usize> From<[(String, Field); N]> for Fields {
    fn from(fields: [(String, Field); N]) -> Self {
        fields.into_iter().collect()
    }
}
impl Extend<(String, Field)> for Fields {
    fn extend<I: IntoIterator<Item = (String, Field)>>(&mut self, fields: I) {
        for (name, value) in fields {
            self.insert(name, value);
        }
    }
}
impl<'a> IntoIterator for &'a Fields {
    type Item = (&'a String, &'a Field);
    type IntoIter = Iter<'a>;
    fn into_iter(self) -> Iter<'a> {
        self.iter()
    }
}
impl<'a> IntoIterator for &'a mut Fields {
    type Item = (&'a String, &'a mut Field);
    type IntoIter = IterMut<'a>;
    fn into_iter(self) -> IterMut<'a> {
        self.iter_mut()
    }
}
impl IntoIterator for Fields {
    type Item = (String, Field);
    type IntoIter = IntoIter;
    fn into_iter(self) -> IntoIter {
        self.entries
            .into_iter()
            .map(|(key, value)| (key.into_text(), value))
    }
}

impl Serialize for Fields {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serializer.collect_map(self)
    }
}
impl<'de> Deserialize<'de> for Key {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        struct KeyVisitor;
        impl Visitor<'_> for KeyVisitor {
            type Value = Key;
            fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                f.write_str("a string")
            }
            fn visit_str<E>(self, text: &str) -> Result<Key, E> {
                Ok(text.into())
            }
            fn visit_string<E>(self, text: String) -> Result<Key, E> {
                Ok(text.into())
            }
        }
        deserializer.deserialize_str(KeyVisitor)
    }
}
impl<'de> Deserialize<'de> for Fields {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        struct FieldsVisitor;
        impl<'de> Visitor<'de> for FieldsVisitor {
            type Value = Fields;
            fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                f.write_str("a map")
            }
            fn visit_map<A: MapAccess<'de>>(self, mut map: A) -> Result<Fields, A::Error> {
                // The announced length is untrusted; it may only reserve a small buffer.
                let mut entries = Vec::with_capacity(map.size_hint().unwrap_or(0).min(16));
                while let Some(entry) = map.next_entry()? {
                    entries.push(entry);
                }
                Ok(Fields::from_entries(entries))
            }
        }
        deserializer.deserialize_map(FieldsVisitor)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use bincode::Options;
    use std::collections::BTreeMap;

    type Model = BTreeMap<String, Field>;

    // Schema names, premise ranks inside and outside the shared table, and foreign names
    // that sort before, between and after them.
    const NAMES: [&str; 14] = [
        "e",
        "T",
        "a",
        "A_prime",
        "type",
        "premise_0_rank",
        "premise_2_rank",
        "premise_10_rank",
        "premise_40_rank",
        "",
        "Foreign",
        "e\u{301}",
        "premise_00_rank",
        "zzz",
    ];

    fn sequences() -> Vec<Vec<(String, Field)>> {
        let mut state = 7usize;
        let mut next = move |bound: usize| {
            state = state.wrapping_mul(0x5851_f42d_4c95_7f2d).wrapping_add(11);
            (state >> 33) % bound
        };
        (0..400)
            .map(|i| {
                (0..i % 40)
                    .map(|_| {
                        let value = match next(3) {
                            0 => Field::Integer(next(5) as u64),
                            1 => Field::Digest([next(5) as u32; 8]),
                            _ => Field::Digests(vec![[1; 8]; next(3)]),
                        };
                        (NAMES[next(NAMES.len())].into(), value)
                    })
                    .collect()
            })
            .collect()
    }

    fn same(fields: &Fields, model: &Model) {
        assert!(fields.iter().eq(model.iter()));
        assert!(fields.keys().rev().eq(model.keys().rev()));
        assert_eq!(fields.len(), model.len());
        assert_eq!(format!("{fields:?}"), format!("{model:?}"));
        for name in NAMES {
            assert_eq!(fields.get(name), model.get(name));
        }
        for (key, _) in &fields.entries {
            assert_eq!(matches!(key, Key::Known(_)), known(key.text()).is_some());
        }
    }

    #[test]
    fn entries_stay_compact() {
        assert_eq!(size_of::<Entry>(), size_of::<Field>() + 16);
        assert!(known("e").is_some() && known("Foreign").is_none());
    }

    #[test]
    fn operations_match_an_ordered_map() {
        for sequence in sequences() {
            let collected: Fields = sequence.iter().cloned().collect();
            let mut model = Model::new();
            let mut fields = Fields::new();
            for (name, value) in &sequence {
                assert_eq!(
                    fields.insert(name.clone(), value.clone()),
                    model.insert(name.clone(), value.clone())
                );
            }
            same(&fields, &model);
            assert_eq!(fields, collected);
            assert!(fields.clone().into_iter().eq(model.clone()));
            for value in fields.values_mut().chain(model.values_mut()) {
                if let Field::Integer(n) = value {
                    *n += 1;
                }
            }
            same(&fields, &model);
            for name in NAMES.iter().step_by(3) {
                assert_eq!(fields.remove(*name), model.remove(*name));
            }
            for name in NAMES.iter().step_by(2) {
                let value = || Field::Integer(77);
                assert_eq!(
                    fields.entry((*name).into()).or_insert(value()),
                    model.entry((*name).into()).or_insert(value())
                );
            }
            same(&fields, &model);
            fields.retain(|name, _| name.len() > 1);
            model.retain(|name, _| name.len() > 1);
            same(&fields, &model);
        }
    }

    #[test]
    fn integer_rows_match_successive_insertions() {
        let given = [("e", 1), ("Foreign", 2), ("T", 3), ("e", 4)];
        let premises = [(2, 5), (0, 6), (40, 7), (2, 8)];
        let mut model = Model::new();
        for (name, value) in given {
            model.insert(name.into(), Field::Integer(value));
        }
        for (index, rank) in premises {
            model.insert(format!("premise_{index}_rank"), Field::Integer(rank));
        }
        same(&Fields::from_integers(&given, &premises), &model);

        // Known distinct names in every order, a foreign one, and a row beyond the stack buffer.
        for schema in &catalog().rules {
            let mut given: Vec<_> = schema.fields.keys().map(String::as_str).zip(0..).collect();
            for turn in 0..3 {
                let premises: Vec<_> = (0..schema.premises.len()).rev().zip(100..).collect();
                let mut model: Model = given
                    .iter()
                    .map(|&(name, value)| (name.into(), Field::Integer(value)))
                    .collect();
                for &(index, rank) in &premises {
                    model.insert(format!("premise_{index}_rank"), Field::Integer(rank));
                }
                let fields = Fields::from_integers(&given, &premises);
                assert!(fields.iter().eq(model.iter()), "{}", schema.rule);
                assert_eq!(fields, model.into_iter().collect());
                match turn {
                    0 => given.reverse(),
                    _ => given.push(("Foreign", 9)),
                }
            }
        }
    }

    #[test]
    fn serialized_forms_match_an_ordered_map() {
        let binary = || bincode::DefaultOptions::new().with_fixint_encoding();
        for sequence in sequences() {
            let fields: Fields = sequence.iter().cloned().collect();
            let model: Model = sequence.iter().cloned().collect();
            let json = serde_json::to_string(&fields).unwrap();
            assert_eq!(json, serde_json::to_string(&model).unwrap());
            let bytes = binary().serialize(&fields).unwrap();
            assert_eq!(bytes, binary().serialize(&model).unwrap());
            same(&serde_json::from_str(&json).unwrap(), &model);
            same(&serde_json::from_reader(json.as_bytes()).unwrap(), &model);
            same(&binary().deserialize(&bytes).unwrap(), &model);

            // Input order and repetition are not canonical on the wire.
            let bytes = binary().serialize(&sequence).unwrap();
            let model: Model = binary().deserialize(&bytes).unwrap();
            same(&binary().deserialize(&bytes).unwrap(), &model);
            for length in 0..bytes.len().min(80) {
                let short = &bytes[..length];
                assert_eq!(
                    binary()
                        .deserialize::<Fields>(short)
                        .unwrap_err()
                        .to_string(),
                    binary()
                        .deserialize::<Model>(short)
                        .unwrap_err()
                        .to_string()
                );
            }
        }
        for invalid in [
            "[]",
            "1",
            r#"{"e":1}"#,
            r#"{"e":{"integer":-1}}"#,
            r#"{e:1}"#,
            r#"{"e":{"integer":1},}"#,
            r#"{"\ud800":{"integer":1}}"#,
        ] {
            assert_eq!(
                serde_json::from_str::<Fields>(invalid)
                    .unwrap_err()
                    .to_string(),
                serde_json::from_str::<Model>(invalid)
                    .unwrap_err()
                    .to_string()
            );
        }
        let escaped = r#"{"\u0065":{"integer":1},"e":{"integer":2}}"#;
        same(
            &serde_json::from_str(escaped).unwrap(),
            &serde_json::from_str(escaped).unwrap(),
        );
        // A huge announced length with no data fails without reserving for it.
        let mut huge = u64::MAX.to_le_bytes().to_vec();
        huge.extend([0; 4]);
        assert!(binary().deserialize::<Fields>(&huge).is_err());
        // Invalid UTF-8 names.
        let mut bytes = binary()
            .serialize(&Model::from([("e".into(), Field::Integer(1))]))
            .unwrap();
        bytes[16] = 0xff;
        assert_eq!(
            binary()
                .deserialize::<Fields>(&bytes)
                .unwrap_err()
                .to_string(),
            binary()
                .deserialize::<Model>(&bytes)
                .unwrap_err()
                .to_string()
        );
    }
}
