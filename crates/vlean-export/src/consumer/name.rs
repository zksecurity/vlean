//! The textual grammar for structural names.
use vlean_hash::NamePart;

/// Why a spelling is not a name.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum NameError {
    Unclosed,
    Component,
    LeadingZero(String),
    Separator,
}

impl std::fmt::Display for NameError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Unclosed => f.write_str("unclosed « in name"),
            Self::Component => f.write_str("invalid name component"),
            Self::LeadingZero(part) => {
                write!(f, "leading zero in numeric name component {part:?}")
            }
            Self::Separator => f.write_str("expected dot after name component"),
        }
    }
}
impl std::error::Error for NameError {}

/// Split a dotted spelling into components, outermost first. A component in `«»` is a
/// string and may hold dots. A bare run of digits is a number, any other bare component is
/// a string. The anonymous name and strings that contain `»` have no spelling.
pub fn parse_name(input: &str) -> Result<Vec<NamePart>, NameError> {
    let mut rest = input;
    let mut parts = Vec::new();
    loop {
        if let Some(quoted) = rest.strip_prefix('«') {
            let (part, tail) = quoted.split_once('»').ok_or(NameError::Unclosed)?;
            parts.push(NamePart::Str(part.to_owned()));
            rest = tail;
        } else {
            let end = rest.find('.').unwrap_or(rest.len());
            let part = &rest[..end];
            if part.is_empty() || part.contains(['«', '»']) {
                return Err(NameError::Component);
            }
            if part.bytes().all(|c| c.is_ascii_digit()) {
                if part != "0" && part.starts_with('0') {
                    return Err(NameError::LeadingZero(part.to_owned()));
                }
                parts.push(NamePart::Num(part.to_owned()));
            } else {
                parts.push(NamePart::Str(part.to_owned()));
            }
            rest = &rest[end..];
        }
        if rest.is_empty() {
            return Ok(parts);
        }
        rest = rest.strip_prefix('.').ok_or(NameError::Separator)?;
    }
}

/// Whether `parse_name` reads this string component back without quotes.
fn bare(part: &str) -> bool {
    !part.is_empty() && !part.contains(['.', '«', '»']) && !part.bytes().all(|c| c.is_ascii_digit())
}

/// The spelling that `parse_name` reads back, quoting only where the grammar needs it.
/// The anonymous name prints as `[anonymous]`, which is not a spelling.
pub fn spell(parts: &[NamePart]) -> String {
    if parts.is_empty() {
        return "[anonymous]".to_owned();
    }
    let mut out = String::new();
    for (i, part) in parts.iter().enumerate() {
        if i > 0 {
            out.push('.');
        }
        match part {
            NamePart::Num(n) => out.push_str(n),
            NamePart::Str(s) if bare(s) => out.push_str(s),
            NamePart::Str(s) => {
                out.push('«');
                out.push_str(s);
                out.push('»');
            }
        }
    }
    out
}

/// The components joined by dots, as publications print names. Distinct names can share
/// this hint. A prefix that spells the empty string gets no separator.
pub fn dotted(parts: &[NamePart]) -> String {
    let mut out = String::new();
    for part in parts {
        let (NamePart::Str(text) | NamePart::Num(text)) = part;
        if !out.is_empty() {
            out.push('.');
        }
        out.push_str(text);
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn spellings_read_back() {
        let s = |x: &str| NamePart::Str(x.into());
        let n = |x: &str| NamePart::Num(x.into());
        for (parts, text) in [
            (vec![s("Nat"), s("add")], "Nat.add"),
            (vec![s("A"), n("1")], "A.1"),
            (vec![s("A"), s("1")], "A.«1»"),
            (vec![s("A.1")], "«A.1»"),
            (vec![s(""), s("x«y")], "«».«x«y»"),
            (
                vec![n("0"), n("18446744073709551617")],
                "0.18446744073709551617",
            ),
        ] {
            assert_eq!(spell(&parts), text);
            assert_eq!(parse_name(text).unwrap(), parts);
        }
        assert_eq!(parse_name("«A».«b»").unwrap(), [s("A"), s("b")]);
        for (text, error) in [
            ("", NameError::Component),
            ("A.", NameError::Component),
            ("A..x", NameError::Component),
            ("«A", NameError::Unclosed),
            ("«a»b", NameError::Separator),
            ("x.00.y", NameError::LeadingZero("00".into())),
            ("a»b", NameError::Component),
        ] {
            assert_eq!(parse_name(text), Err(error), "{text:?}");
        }
        assert_eq!(dotted(&[s(""), s(""), s("x"), s(""), n("2")]), "x..2");
        assert_eq!(dotted(&[s("A"), n("1")]), dotted(&[s("A.1")]));
    }
}
