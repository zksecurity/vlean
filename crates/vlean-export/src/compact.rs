//! Rows in the exact spelling lean4export prints: sorted keys, no spaces, no escapes. A row
//! outside this grammar yields `None`, never an error, and the JSON reader decides it. A record
//! returned here must be the one the JSON reader returns for the same text.
use crate::{DeclRecord, DefDecl, ExprRecord, Hints, LevelRecord, NameNode, Record, ThmDecl};

struct Cursor<'a> {
    text: &'a str,
    at: usize,
}

pub(crate) fn parse(text: &str) -> Option<Record> {
    let mut c = Cursor { text, at: 0 };
    let record = c.record()?;
    c.eat("}")?;
    (c.at == text.len()).then_some(record)
}

impl<'a> Cursor<'a> {
    #[inline(always)]
    fn eat(&mut self, token: &str) -> Option<()> {
        self.try_eat(token).then_some(())
    }

    #[inline(always)]
    fn try_eat(&mut self, token: &str) -> bool {
        let end = self.at + token.len();
        let found = self.text.as_bytes().get(self.at..end) == Some(token.as_bytes());
        if found {
            self.at = end;
        }
        found
    }

    /// A canonical natural of at most 19 digits, which always fits.
    #[inline(always)]
    fn number(&mut self) -> Option<u64> {
        let bytes = self.text.as_bytes();
        let start = self.at;
        let mut value = 0u64;
        while let Some(digit) = bytes.get(self.at).map(|b| b.wrapping_sub(b'0')) {
            if digit > 9 {
                break;
            }
            value = value.wrapping_mul(10).wrapping_add(u64::from(digit));
            self.at += 1;
        }
        let len = self.at - start;
        (len == 1 || (2..=19).contains(&len) && bytes[start] != b'0').then_some(value)
    }

    #[inline(always)]
    fn id(&mut self) -> Option<u32> {
        u32::try_from(self.number()?).ok()
    }

    /// A key and the identifier after it.
    #[inline(always)]
    fn field(&mut self, key: &str) -> Option<u32> {
        self.eat(key)?;
        self.id()
    }

    /// A string without escapes, after its opening quote.
    fn string(&mut self) -> Option<&'a str> {
        let start = self.at;
        let rest = &self.text.as_bytes()[start..];
        let len = rest
            .iter()
            .position(|&b| b == b'"' || b == b'\\' || b < b' ')?;
        if rest[len] != b'"' {
            return None;
        }
        self.at = start + len + 1;
        self.text.get(start..start + len)
    }

    fn ids(&mut self) -> Option<Vec<u32>> {
        self.eat("[")?;
        let mut ids = Vec::new();
        if self.try_eat("]") {
            return Some(ids);
        }
        loop {
            ids.push(self.id()?);
            if !self.try_eat(",") {
                break;
            }
        }
        self.eat("]")?;
        Some(ids)
    }

    fn pair(&mut self) -> Option<(u32, u32)> {
        let a = self.field("[")?;
        let b = self.field(",")?;
        self.eat("]")?;
        Some((a, b))
    }

    /// The domain and body of a binder.
    #[inline(always)]
    fn binder(&mut self) -> Option<(u32, u32)> {
        self.eat("{\"binderInfo\":\"")?;
        self.string()?;
        let body = self.field(",\"body\":")?;
        self.field(",\"name\":")?;
        let ty = self.field(",\"type\":")?;
        self.eat("}")?;
        Some((ty, body))
    }

    /// The row without its closing brace.
    #[inline(always)]
    fn record(&mut self) -> Option<Record> {
        let expr = |c: &mut Self, node| Some(Record::Expr(c.field(",\"ie\":")?, node));
        if self.try_eat("{\"app\":{\"arg\":") {
            let a = self.id()?;
            let f = self.field(",\"fn\":")?;
            self.eat("}")?;
            expr(self, ExprRecord::App(f, a))
        } else if self.try_eat("{\"ie\":") {
            let id = self.id()?;
            Some(Record::Expr(id, self.expression()?))
        } else if self.try_eat("{\"forallE\":") {
            let (ty, body) = self.binder()?;
            expr(self, ExprRecord::Pi(ty, body))
        } else if self.try_eat("{\"const\":{\"name\":") {
            let name = self.id()?;
            self.eat(",\"us\":")?;
            let us = self.ids()?;
            self.eat("}")?;
            expr(self, ExprRecord::Const(name, us.into()))
        } else if self.try_eat("{\"bvar\":") {
            let index = self.number()?;
            expr(self, ExprRecord::BVar(index))
        } else if self.try_eat("{\"in\":") {
            let id = self.id()?;
            Some(Record::Name(id, self.name()?))
        } else if self.try_eat("{\"il\":") {
            let id = self.id()?;
            Some(Record::Level(id, self.level()?))
        } else {
            Some(Record::Decl(Box::new(self.declaration()?)))
        }
    }

    #[inline(always)]
    fn expression(&mut self) -> Option<ExprRecord> {
        if self.try_eat(",\"lam\":") {
            let (ty, body) = self.binder()?;
            return Some(ExprRecord::Lam(ty, body));
        }
        Some(if self.try_eat(",\"proj\":{\"idx\":") {
            let index = self.number()?;
            let term = self.field(",\"struct\":")?;
            let name = self.field(",\"typeName\":")?;
            self.eat("}")?;
            ExprRecord::Proj(name, index, term)
        } else if self.try_eat(",\"letE\":{\"body\":") {
            let body = self.id()?;
            self.field(",\"name\":")?;
            self.eat(",\"nondep\":")?;
            let nondep = self.try_eat("true");
            if !nondep {
                self.eat("false")?;
            }
            let ty = self.field(",\"type\":")?;
            let value = self.field(",\"value\":")?;
            self.eat("}")?;
            ExprRecord::Let {
                ty,
                value,
                body,
                nondep,
            }
        } else if self.try_eat(",\"sort\":") {
            ExprRecord::Sort(self.id()?)
        } else if self.try_eat(",\"natVal\":\"") {
            ExprRecord::Nat(self.string()?.into())
        } else {
            self.eat(",\"strVal\":\"")?;
            ExprRecord::Str(self.string()?.into())
        })
    }

    fn name(&mut self) -> Option<NameNode> {
        if self.try_eat(",\"str\":{\"pre\":") {
            let prefix = self.id()?;
            self.eat(",\"str\":\"")?;
            let part = self.string()?.to_owned();
            self.eat("}")?;
            Some(NameNode::Str(prefix, part))
        } else {
            self.eat(",\"num\":{\"i\":")?;
            let number = self.number()?;
            let prefix = self.field(",\"pre\":")?;
            self.eat("}")?;
            Some(NameNode::Num(prefix, number.to_string()))
        }
    }

    fn level(&mut self) -> Option<LevelRecord> {
        Some(if self.try_eat(",\"param\":") {
            LevelRecord::Param(self.id()?)
        } else if self.try_eat(",\"succ\":") {
            LevelRecord::Succ(self.id()?)
        } else if self.try_eat(",\"max\":") {
            let (a, b) = self.pair()?;
            LevelRecord::Max(a, b)
        } else {
            self.eat(",\"imax\":")?;
            let (a, b) = self.pair()?;
            LevelRecord::IMax(a, b)
        })
    }

    /// Theorems and definitions. The other declarations are rare.
    fn declaration(&mut self) -> Option<DeclRecord> {
        let theorem = self.try_eat("{\"thm\":{\"all\":");
        if !theorem {
            self.eat("{\"def\":{\"all\":")?;
        }
        self.ids()?;
        let hints = if theorem {
            Hints::Opaque
        } else if self.try_eat(",\"hints\":\"abbrev\"") {
            Hints::Abbrev
        } else if self.try_eat(",\"hints\":\"opaque\"") {
            Hints::Opaque
        } else {
            let height = self.field(",\"hints\":{\"regular\":")?;
            self.eat("}")?;
            Hints::Regular(height)
        };
        self.eat(",\"levelParams\":")?;
        let level_params = self.ids()?;
        let name = self.field(",\"name\":")?;
        let safety = if theorem {
            None
        } else {
            self.eat(",\"safety\":\"")?;
            Some(self.string()?.to_owned())
        };
        let ty = self.field(",\"type\":")?;
        let value = if theorem && self.try_eat("}") {
            None
        } else {
            let value = self.field(",\"value\":")?;
            self.eat("}")?;
            Some(value)
        };
        Some(match safety {
            None => DeclRecord::Thm(ThmDecl {
                name,
                level_params,
                ty,
                value,
                axioms: None,
            }),
            Some(safety) => DeclRecord::Def(DefDecl {
                name,
                level_params,
                ty,
                value: value?,
                safety,
                hints,
            }),
        })
    }
}

#[cfg(test)]
mod tests {
    use crate::{compact, parse_line_json};

    /// Rows of every shape: real ones, and values at the edges of the compact grammar.
    fn rows() -> Vec<String> {
        let mut rows: Vec<String> = [
            include_str!("../../../tests/lean/InitSelected.ndjson"),
            include_str!("../../../tests/lean/NestedAdmission.ndjson"),
            include_str!("../../../tests/lean/LiteralAdmission.ndjson"),
            include_str!("../../../tests/lean/MetadataPositions.ndjson"),
        ]
        .into_iter()
        .flat_map(str::lines)
        .map(str::to_owned)
        .collect();
        for n in [
            "0",
            "00",
            "01",
            "1",
            "4294967295",
            "4294967296",
            "9999999999999999999",
            "18446744073709551615",
            "18446744073709551616",
            "100000000000000000000",
            "1.0",
            "1e3",
            "-0",
            "",
        ] {
            rows.extend([
                format!(r#"{{"bvar":{n},"ie":1}}"#),
                format!(r#"{{"bvar":1,"ie":{n}}}"#),
                format!(r#"{{"app":{{"arg":{n},"fn":2}},"ie":3}}"#),
                format!(r#"{{"ie":3,"proj":{{"idx":{n},"struct":1,"typeName":2}}}}"#),
                format!(r#"{{"in":3,"num":{{"i":{n},"pre":2}}}}"#),
                format!(r#"{{"const":{{"name":1,"us":[{n}]}},"ie":3}}"#),
                format!(r#"{{"const":{{"name":1,"us":[1,{n}]}},"ie":3}}"#),
                format!(r#"{{"il":3,"imax":[1,{n}]}}"#),
                format!(r#"{{"ie":3,"natVal":"{n}"}}"#),
                format!(
                    r#"{{"def":{{"all":[1],"hints":{{"regular":{n}}},"levelParams":[],"name":1,"safety":"safe","type":2,"value":3}}}}"#
                ),
                format!(
                    r#"{{"thm":{{"all":[{n}],"levelParams":[2,3],"name":1,"type":2,"value":3}}}}"#
                ),
                format!(
                    r#"{{"ie":3,"lam":{{"binderInfo":"default","body":1,"name":{n},"type":2}}}}"#
                ),
            ]);
        }
        for s in [
            "",
            "a",
            "é",
            "\u{7f}",
            "\t",
            "\u{1}",
            r"\n",
            r"\u0000",
            r"\ud800",
            r#"\""#,
            "\\",
            "$serde_json::private::Number",
        ] {
            rows.extend([
                format!(r#"{{"ie":3,"strVal":"{s}"}}"#),
                format!(r#"{{"in":3,"str":{{"pre":2,"str":"{s}"}}}}"#),
                format!(
                    r#"{{"forallE":{{"binderInfo":"{s}","body":1,"name":0,"type":2}},"ie":3}}"#
                ),
            ]);
        }
        rows
    }

    #[test]
    fn compact_rows_mean_what_the_json_reader_says() {
        let rows = rows();
        let mut compact = 0;
        for row in &rows {
            if let Some(record) = compact::parse(row) {
                assert_eq!(record, parse_line_json(row).unwrap(), "{row}");
                compact += 1;
            }
        }
        // The common rows must not fall back silently.
        assert!(compact * 10 > rows.len() * 9, "{compact} of {}", rows.len());
    }

    #[test]
    fn a_damaged_row_is_never_accepted_by_the_compact_reader_alone() {
        // One damaged copy of each row shape per position and edit.
        let mut shapes = std::collections::HashSet::new();
        for row in rows() {
            let shape: String = row.chars().filter(|c| !c.is_ascii_digit()).collect();
            if row.len() > 400 || !shapes.insert(shape) || shapes.len() > 300 {
                continue;
            }
            for at in (0..row.len()).filter(|&i| row.is_char_boundary(i)) {
                let (head, tail) = row.split_at(at);
                let rest = tail.chars().next().map_or("", |c| &tail[c.len_utf8()..]);
                let mut damaged = vec![format!("{head}{rest}"), head.to_owned()];
                for edit in ["0", "9", "\"", ",", "}", "]", "{", " ", "\\", "a", "-", "."] {
                    damaged.push(format!("{head}{edit}{rest}"));
                    damaged.push(format!("{head}{edit}{tail}"));
                }
                for text in damaged {
                    if let Some(record) = compact::parse(&text) {
                        match parse_line_json(&text) {
                            Ok(expected) => assert_eq!(record, expected, "{text}"),
                            Err(e) => panic!("{text}: {e:#}"),
                        }
                    }
                }
            }
        }
    }
}
