//! Test-only construction of lean4export files with declarations the kernel rejects
//! (`DESIGN.md` section 11.14). A small term syntax is parsed into export records appended to an
//! honest fixture; recursors are those the port generates with the given checks skipped.
//!
//! Term syntax: `(x : A) → B` (also `{x : A}`, several names per binder, `->`), `A → B`,
//! `fun (x : A) => b`, application by juxtaposition, `Sort l`, `Type`, `Type l`, `Prop`, and
//! constants with an explicit universe instance `List.{u}`. A level is a number, a universe
//! parameter, `l+n`, `max l l`, `imax l l`, or a parenthesized level.

use std::collections::HashMap;

use vlean_import::{parse_line, NameNode};

use super::{generated, with, Check};
use crate::{
    certificate::{emit_selected, Boundary},
    env::{self, ConstInfo, ConstKind, Declaration, Env},
    expr::{ExprNode, E},
    inductive::add_inductive,
    level::{LevelNode, L},
    tc::Options,
};

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum Level {
    Zero,
    Succ(Box<Level>),
    Max(Box<Level>, Box<Level>),
    IMax(Box<Level>, Box<Level>),
    Param(String),
}

#[derive(Clone, Debug)]
enum Term {
    BVar(u32),
    Sort(Level),
    Const(String, Vec<Level>),
    App(Box<Term>, Box<Term>),
    Pi(Box<Term>, Box<Term>),
    Lam(Box<Term>, Box<Term>),
}

struct Parser<'a> {
    tokens: Vec<String>,
    at: usize,
    universes: &'a [&'a str],
    scope: Vec<String>,
}

fn tokenize(text: &str) -> Vec<String> {
    let mut tokens = Vec::new();
    let chars: Vec<char> = text.chars().collect();
    let mut i = 0;
    while i < chars.len() {
        let c = chars[i];
        if c.is_whitespace() {
            i += 1;
        } else if c == '-' && chars.get(i + 1) == Some(&'>') {
            tokens.push("→".into());
            i += 2;
        } else if c == '=' && chars.get(i + 1) == Some(&'>') {
            tokens.push("=>".into());
            i += 2;
        } else if c == '.' && chars.get(i + 1) == Some(&'{') {
            tokens.push(".{".into());
            i += 2;
        } else if c.is_alphanumeric() || c == '_' || c == '\'' {
            let start = i;
            while i < chars.len()
                && (chars[i].is_alphanumeric()
                    || chars[i] == '_'
                    || chars[i] == '\''
                    || (chars[i] == '.' && chars.get(i + 1).is_some_and(|c| *c != '{')))
            {
                i += 1;
            }
            tokens.push(chars[start..i].iter().collect());
        } else {
            tokens.push(c.to_string());
            i += 1;
        }
    }
    tokens
}

impl Parser<'_> {
    fn peek(&self) -> Option<&str> {
        self.tokens.get(self.at).map(String::as_str)
    }
    fn next(&mut self) -> String {
        let token = self
            .tokens
            .get(self.at)
            .cloned()
            .expect("unexpected end of term");
        self.at += 1;
        token
    }
    fn expect(&mut self, token: &str) {
        let next = self.next();
        assert_eq!(next, token, "in {:?}", self.tokens);
    }
    fn is_atom_start(&self) -> bool {
        match self.peek() {
            Some("(") => true,
            Some(t) => {
                t.chars()
                    .next()
                    .is_some_and(|c| c.is_alphanumeric() || c == '_')
                    && !matches!(t, "fun")
            }
            None => false,
        }
    }

    fn level_atom(&mut self) -> Level {
        let token = self.next();
        match token.as_str() {
            "(" => {
                let level = self.level();
                self.expect(")");
                level
            }
            "max" | "imax" => {
                let (a, b) = (self.level_atom(), self.level_atom());
                if token == "max" {
                    Level::Max(a.into(), b.into())
                } else {
                    Level::IMax(a.into(), b.into())
                }
            }
            t if t.chars().all(|c| c.is_ascii_digit()) => {
                (0..t.parse::<u32>().unwrap()).fold(Level::Zero, |l, _| Level::Succ(l.into()))
            }
            t => {
                assert!(self.universes.contains(&t), "unknown universe {t}");
                Level::Param(t.into())
            }
        }
    }
    fn level(&mut self) -> Level {
        let mut level = self.level_atom();
        while self.peek() == Some("+") {
            self.next();
            let n: u32 = self.next().parse().unwrap();
            for _ in 0..n {
                level = Level::Succ(level.into());
            }
        }
        level
    }
    fn level_follows(&self) -> bool {
        match self.peek() {
            Some("(") => true,
            Some(t) => t.chars().all(|c| c.is_ascii_digit()) || self.universes.contains(&t),
            None => false,
        }
    }

    fn binders(&mut self) -> Vec<Term> {
        // At `(` or `{`: names, `:`, a type, then the closing bracket.
        let close = if self.next() == "(" { ")" } else { "}" };
        let mut names = Vec::new();
        while self.peek() != Some(":") {
            names.push(self.next());
        }
        self.expect(":");
        let ty = self.term();
        self.expect(close);
        let mut domains = Vec::new();
        for (k, name) in names.into_iter().enumerate() {
            domains.push(shift(&ty, k as u32, 0));
            self.scope.push(name);
        }
        domains
    }
    fn is_binder(&self) -> bool {
        matches!(self.peek(), Some("(") | Some("{"))
            && self
                .tokens
                .get(self.at + 2)
                .is_some_and(|t| t == ":" || t != ")")
            && {
                // `(x y : A)`: names up to a colon at depth zero.
                let mut i = self.at + 1;
                while self.tokens.get(i).is_some_and(|t| {
                    t.chars()
                        .next()
                        .is_some_and(|c| c.is_alphanumeric() || c == '_')
                }) {
                    i += 1;
                }
                i > self.at + 1 && self.tokens.get(i).is_some_and(|t| t == ":")
            }
    }

    fn term(&mut self) -> Term {
        if self.peek() == Some("fun") {
            self.next();
            let domains = self.binders();
            self.expect("=>");
            let body = self.term();
            return self.close(domains, body, false);
        }
        if self.is_binder() {
            let domains = self.binders();
            self.expect("→");
            let body = self.term();
            return self.close(domains, body, true);
        }
        let lhs = self.application();
        if self.peek() == Some("→") {
            self.next();
            self.scope.push(String::new());
            let body = self.term();
            self.scope.pop();
            return Term::Pi(lhs.into(), body.into());
        }
        lhs
    }
    fn close(&mut self, domains: Vec<Term>, mut body: Term, pi: bool) -> Term {
        for domain in domains.into_iter().rev() {
            self.scope.pop();
            body = if pi {
                Term::Pi(domain.into(), body.into())
            } else {
                Term::Lam(domain.into(), body.into())
            };
        }
        body
    }
    fn application(&mut self) -> Term {
        let mut f = self.atom();
        while self.is_atom_start() {
            let a = self.atom();
            f = Term::App(f.into(), a.into());
        }
        f
    }
    fn atom(&mut self) -> Term {
        let token = self.next();
        match token.as_str() {
            "(" => {
                let t = self.term();
                self.expect(")");
                t
            }
            "Prop" => Term::Sort(Level::Zero),
            "Sort" => Term::Sort(self.level_atom()),
            "Type" => {
                let level = if self.level_follows() {
                    self.level_atom()
                } else {
                    Level::Zero
                };
                Term::Sort(Level::Succ(level.into()))
            }
            name => {
                if let Some(depth) = self.scope.iter().rev().position(|n| n == name) {
                    return Term::BVar(depth as u32);
                }
                let mut levels = Vec::new();
                if self.peek() == Some(".{") {
                    self.next();
                    loop {
                        levels.push(self.level());
                        if self.next() == "}" {
                            break;
                        }
                    }
                }
                Term::Const(name.into(), levels)
            }
        }
    }
}

/// Shift loose bound variables at or above `cutoff` by `by`.
fn shift(t: &Term, by: u32, cutoff: u32) -> Term {
    match t {
        Term::BVar(i) if *i >= cutoff => Term::BVar(i + by),
        Term::App(f, a) => Term::App(shift(f, by, cutoff).into(), shift(a, by, cutoff).into()),
        Term::Pi(d, b) => Term::Pi(shift(d, by, cutoff).into(), shift(b, by, cutoff + 1).into()),
        Term::Lam(d, b) => Term::Lam(shift(d, by, cutoff).into(), shift(b, by, cutoff + 1).into()),
        t => t.clone(),
    }
}

fn parse(text: &str, universes: &[&str]) -> Term {
    let mut parser = Parser {
        tokens: tokenize(text),
        at: 0,
        universes,
        scope: Vec::new(),
    };
    let term = parser.term();
    assert!(parser.peek().is_none(), "trailing tokens in {text:?}");
    term
}

/// A type of a block with its constructors: `(name, type, [(constructor, type)])`.
pub type Member<'a> = (&'a str, &'a str, Vec<(&'a str, &'a str)>);

/// An inductive block in the term syntax. Recursors are generated by the port.
pub struct Block<'a> {
    pub universes: &'a [&'a str],
    pub params: u64,
    pub types: Vec<Member<'a>>,
    /// The exported `numNested` (the number of auxiliary types of a nested block).
    pub nested: u64,
}

/// An export under construction: an honest fixture followed by appended records.
pub struct Export {
    lines: Vec<String>,
    names: HashMap<String, u32>,
    next_name: u32,
    next_level: u32,
    next_expr: u32,
    levels: HashMap<Level, u32>,
}

impl Export {
    pub fn new(base: &str) -> Self {
        let mut names = HashMap::new();
        let mut strings: HashMap<u32, String> = HashMap::from([(0, String::new())]);
        let (mut next_name, mut next_level, mut next_expr) = (1, 1, 0);
        let lines: Vec<String> = base.lines().map(str::to_owned).collect();
        for line in &lines {
            let l = parse_line(line).unwrap();
            if let Some(i) = l.in_ {
                let (pre, part) = match (&l.str, &l.num) {
                    (Some(s), _) => (s["pre"].as_u64().unwrap() as u32, s["str"].to_string()),
                    (_, Some(n)) => (n.pre, n.i.to_string()),
                    _ => unreachable!(),
                };
                let part = part.trim_matches('"').to_owned();
                let prefix = &strings[&pre];
                let full = if prefix.is_empty() {
                    part
                } else {
                    format!("{prefix}.{part}")
                };
                names.entry(full.clone()).or_insert(i);
                strings.insert(i, full);
                next_name = next_name.max(i + 1);
            } else if let Some(i) = l.il {
                next_level = next_level.max(i + 1);
            } else if let Some(i) = l.ie {
                next_expr = next_expr.max(i + 1);
            }
        }
        Self {
            lines,
            names,
            next_name,
            next_level,
            next_expr,
            levels: HashMap::new(),
        }
    }

    pub fn text(&self) -> String {
        let mut text = self.lines.join("\n");
        text.push('\n');
        text
    }

    /// The export index of a dotted name, appending its missing components.
    pub fn name(&mut self, name: &str) -> u32 {
        if let Some(&i) = self.names.get(name) {
            return i;
        }
        let (pre, part) = match name.rsplit_once('.') {
            Some((prefix, part)) => (self.name(prefix), part),
            None => (0, name),
        };
        let i = self.next_name;
        self.next_name += 1;
        self.lines
            .push(serde_json::json!({"in": i, "str": {"pre": pre, "str": part}}).to_string());
        self.names.insert(name.into(), i);
        i
    }

    fn push_level(&mut self, node: serde_json::Value) -> u32 {
        let i = self.next_level;
        self.next_level += 1;
        let mut record = node;
        record["il"] = i.into();
        self.lines.push(record.to_string());
        i
    }
    fn level(&mut self, l: &Level) -> u32 {
        if let Some(&i) = self.levels.get(l) {
            return i;
        }
        let i = match l {
            Level::Zero => return 0,
            Level::Succ(a) => {
                let a = self.level(a);
                self.push_level(serde_json::json!({ "succ": a }))
            }
            Level::Max(a, b) | Level::IMax(a, b) => {
                let (a, b) = (self.level(a), self.level(b));
                let key = if matches!(l, Level::Max(..)) {
                    "max"
                } else {
                    "imax"
                };
                self.push_level(serde_json::json!({ key: [a, b] }))
            }
            Level::Param(p) => {
                let p = self.name(p);
                self.push_level(serde_json::json!({ "param": p }))
            }
        };
        self.levels.insert(l.clone(), i);
        i
    }
    fn push_expr(&mut self, node: serde_json::Value) -> u32 {
        let i = self.next_expr;
        self.next_expr += 1;
        let mut record = node;
        record["ie"] = i.into();
        self.lines.push(record.to_string());
        i
    }
    fn binder(&mut self, key: &str, ty: u32, body: u32) -> u32 {
        self.push_expr(serde_json::json!({
            key: {"binderInfo": "default", "body": body, "name": 0, "type": ty}
        }))
    }
    fn term(&mut self, t: &Term) -> u32 {
        match t {
            Term::BVar(i) => self.push_expr(serde_json::json!({ "bvar": i })),
            Term::Sort(l) => {
                let l = self.level(l);
                self.push_expr(serde_json::json!({ "sort": l }))
            }
            Term::Const(name, levels) => {
                let name = self.name(name);
                let us: Vec<_> = levels.iter().map(|l| self.level(l)).collect();
                self.push_expr(serde_json::json!({"const": {"name": name, "us": us}}))
            }
            Term::App(f, a) => {
                let (f, a) = (self.term(f), self.term(a));
                self.push_expr(serde_json::json!({"app": {"fn": f, "arg": a}}))
            }
            Term::Pi(d, b) => {
                let (d, b) = (self.term(d), self.term(b));
                self.binder("forallE", d, b)
            }
            Term::Lam(d, b) => {
                let (d, b) = (self.term(d), self.term(b));
                self.binder("lam", d, b)
            }
        }
    }
    /// Append the expression record of a term in the syntax above.
    pub fn expr(&mut self, text: &str, universes: &[&str]) -> u32 {
        self.term(&parse(text, universes))
    }

    pub fn def(&mut self, name: &str, universes: &[&str], ty: &str, value: &str) -> &mut Self {
        let (ty, value) = (self.expr(ty, universes), self.expr(value, universes));
        let n = self.name(name);
        let us: Vec<_> = universes.iter().map(|u| self.name(u)).collect();
        self.lines.push(
            serde_json::json!({"def": {"all": [n], "hints": {"regular": 1}, "levelParams": us,
                "name": n, "safety": "safe", "type": ty, "value": value}})
            .to_string(),
        );
        self
    }
    pub fn axiom(&mut self, name: &str, universes: &[&str], ty: &str) -> &mut Self {
        let ty = self.expr(ty, universes);
        let n = self.name(name);
        let us: Vec<_> = universes.iter().map(|u| self.name(u)).collect();
        self.lines.push(
            serde_json::json!({"axiom": {"isUnsafe": false, "levelParams": us, "name": n,
                "type": ty}})
            .to_string(),
        );
        self
    }

    fn env_level(&mut self, env: &Env, l: L, cache: &mut HashMap<L, u32>) -> u32 {
        if let Some(&i) = cache.get(&l) {
            return i;
        }
        let i = match env.store.levels.node(l) {
            LevelNode::Zero => 0,
            LevelNode::Succ(a) => {
                let a = self.env_level(env, a, cache);
                self.push_level(serde_json::json!({ "succ": a }))
            }
            LevelNode::Max(a, b) => {
                let (a, b) = (self.env_level(env, a, cache), self.env_level(env, b, cache));
                self.push_level(serde_json::json!({ "max": [a, b] }))
            }
            LevelNode::IMax(a, b) => {
                let (a, b) = (self.env_level(env, a, cache), self.env_level(env, b, cache));
                self.push_level(serde_json::json!({ "imax": [a, b] }))
            }
            LevelNode::Param(p) => self.push_level(serde_json::json!({ "param": p })),
        };
        cache.insert(l, i);
        i
    }
    /// Append the records of an expression of `env`'s store (names are export names).
    fn env_expr(&mut self, env: &Env, e: E, cache: &mut EnvCache) -> Result<u32, String> {
        if let Some(&i) = cache.exprs.get(&e) {
            return Ok(i);
        }
        let i = match env.store.node(e) {
            ExprNode::BVar(i) => self.push_expr(serde_json::json!({ "bvar": i })),
            ExprNode::Sort(l) => {
                let l = self.env_level(env, l, &mut cache.levels);
                self.push_expr(serde_json::json!({ "sort": l }))
            }
            ExprNode::Const(name, levels) => {
                let us: Vec<_> = env
                    .store
                    .llist(levels)
                    .to_vec()
                    .into_iter()
                    .map(|l| self.env_level(env, l, &mut cache.levels))
                    .collect();
                self.push_expr(serde_json::json!({"const": {"name": name, "us": us}}))
            }
            ExprNode::App(f, a) => {
                let (f, a) = (self.env_expr(env, f, cache)?, self.env_expr(env, a, cache)?);
                self.push_expr(serde_json::json!({"app": {"fn": f, "arg": a}}))
            }
            ExprNode::Pi(d, b) | ExprNode::Lam(d, b) => {
                let key = if matches!(env.store.node(e), ExprNode::Pi(..)) {
                    "forallE"
                } else {
                    "lam"
                };
                let (d, b) = (self.env_expr(env, d, cache)?, self.env_expr(env, b, cache)?);
                self.binder(key, d, b)
            }
            ExprNode::Let(t, v, b) => {
                let t = self.env_expr(env, t, cache)?;
                let v = self.env_expr(env, v, cache)?;
                let b = self.env_expr(env, b, cache)?;
                self.push_expr(
                    serde_json::json!({"letE": {"body": b, "name": 0, "nonDep": false,
                    "type": t, "value": v}}),
                )
            }
            node => return Err(format!("cannot export generated node {node:?}")),
        };
        cache.exprs.insert(e, i);
        Ok(i)
    }

    /// Append an inductive block whose recursors are the ones the port generates with `skip`
    /// (and the comparison with the export) skipped, after `edit` of the generated recursors.
    /// Fails when even the lenient port cannot generate them.
    pub fn block(
        &mut self,
        block: &Block,
        skip: &[Check],
        edit: impl FnOnce(&mut Env, &mut Vec<ConstInfo>),
    ) -> Result<&mut Self, String> {
        self.append_block(block, Some((skip, edit)))
    }

    /// Append a block with placeholder recursors (a `Prop`-typed recursor without rules per
    /// type). Enough for the port's verdict on a block it rejects before reading recursors.
    pub fn draft(&mut self, block: &Block) -> &mut Self {
        self.append_block(block, None::<(&[Check], fn(&mut Env, &mut Vec<ConstInfo>))>)
            .expect("a draft needs no generation");
        self
    }

    fn append_block(
        &mut self,
        block: &Block,
        generate: Option<(&[Check], impl FnOnce(&mut Env, &mut Vec<ConstInfo>))>,
    ) -> Result<&mut Self, String> {
        let universes: Vec<u32> = block.universes.iter().map(|u| self.name(u)).collect();
        let elim = self.name("u_elim");
        let mut types = Vec::new();
        let mut ctors = Vec::new();
        for (name, ty, members) in &block.types {
            let ty = self.expr(ty, block.universes);
            let name = self.name(name);
            let mut list = Vec::new();
            for (ctor, cty) in members {
                let cty = self.expr(cty, block.universes);
                let ctor = self.name(ctor);
                list.push(ctor);
                ctors.push((ctor, cty, name, list.len() - 1));
            }
            types.push((name, ty, list));
        }
        let all: Vec<u32> = types.iter().map(|t| t.0).collect();
        let first = block.types[0].0;
        let mut rec_names: Vec<u32> = block
            .types
            .iter()
            .map(|(name, _, _)| self.name(&format!("{name}.rec")))
            .collect();
        for k in 1..=block.nested {
            rec_names.push(self.name(&format!("{first}.rec_{k}")));
        }
        let placeholder_type = self.expr("Prop", &[]);
        let mut rec_universes = vec![elim];
        rec_universes.extend(&universes);
        let record = |types: &[serde_json::Value],
                      ctors: &[serde_json::Value],
                      recs: &[serde_json::Value]| {
            serde_json::json!({"inductive": {"types": types, "ctors": ctors, "recs": recs}})
                .to_string()
        };
        let type_record = |(name, ty, list): &(u32, u32, Vec<u32>), indices: u64, rec: bool| {
            serde_json::json!({"all": all, "ctors": list, "isRec": rec, "isReflexive": false,
                "isUnsafe": false, "levelParams": universes, "name": name,
                "numIndices": indices, "numNested": block.nested, "numParams": block.params,
                "type": ty})
        };
        let ctor_record = |&(name, ty, induct, cidx): &(u32, u32, u32, usize), fields: u64| {
            serde_json::json!({"cidx": cidx, "induct": induct, "isUnsafe": false,
                "levelParams": universes, "name": name, "numFields": fields,
                "numParams": block.params, "type": ty})
        };
        let placeholder: Vec<_> = rec_names
            .iter()
            .map(|&name| {
                serde_json::json!({"all": all, "isUnsafe": false, "k": false,
                    "levelParams": rec_universes, "name": name, "numIndices": 0, "numMinors": 0,
                    "numMotives": 0, "numParams": block.params, "rules": [],
                    "type": placeholder_type})
            })
            .collect();
        let draft = record(
            &types
                .iter()
                .map(|t| type_record(t, 0, false))
                .collect::<Vec<_>>(),
            &ctors.iter().map(|c| ctor_record(c, 0)).collect::<Vec<_>>(),
            &placeholder,
        );
        self.lines.push(draft);
        let Some((skip, edit)) = generate else {
            return Ok(self);
        };
        let (mut env, decls) = env::load(std::io::Cursor::new(self.text()))?;
        let Some((
            Declaration::Inductive {
                types: t,
                ctors: c,
                recs: r,
            },
            earlier,
        )) = decls.split_last()
        else {
            return Err("expected the appended block last".into());
        };
        add_all(&mut env, earlier);
        let mut checks = skip.to_vec();
        checks.push(Check::ExportedMembers);
        let (result, members) = with(&checks, || {
            generated(|| {
                add_inductive(
                    &mut env,
                    Options {
                        unfold_theorems: false,
                    },
                    t.clone(),
                    c.clone(),
                    r.clone(),
                )
            })
        });
        self.lines.pop();
        result.map_err(|e| format!("the lenient port cannot generate the block: {}", e.0))?;
        let (gen_types, rest) = members.split_at(t.len());
        let (gen_ctors, gen_recs) = rest.split_at(c.len());
        let mut recs = gen_recs.to_vec();
        edit(&mut env, &mut recs);
        let mut cache = EnvCache::default();
        let mut rec_records = Vec::new();
        for rec in &recs {
            let ConstKind::Rec {
                num_params,
                num_indices,
                num_motives,
                num_minors,
                rules,
                k,
                ..
            } = &rec.kind
            else {
                return Err("generated recursor expected".into());
            };
            let ty = self.env_expr(&env, rec.ty, &mut cache)?;
            let mut rule_records = Vec::new();
            for rule in rules {
                let rhs = self.env_expr(&env, rule.rhs, &mut cache)?;
                rule_records.push(
                    serde_json::json!({"ctor": rule.ctor, "nfields": rule.nfields, "rhs": rhs}),
                );
            }
            rec_records.push(serde_json::json!({"all": all, "isUnsafe": false, "k": k,
                "levelParams": rec.lparams, "name": rec.name, "numIndices": num_indices,
                "numMinors": num_minors, "numMotives": num_motives, "numParams": num_params,
                "rules": rule_records, "type": ty}));
        }
        let type_records: Vec<_> = types
            .iter()
            .zip(gen_types)
            .map(|(t, g)| match g.kind {
                ConstKind::Induct {
                    num_indices,
                    is_rec,
                    ..
                } => type_record(t, num_indices as u64, is_rec),
                _ => unreachable!("generated type"),
            })
            .collect();
        let ctor_records: Vec<_> = ctors
            .iter()
            .zip(gen_ctors)
            .map(|(c, g)| match g.kind {
                ConstKind::Ctor { num_fields, .. } => ctor_record(c, num_fields as u64),
                _ => unreachable!("generated constructor"),
            })
            .collect();
        self.lines
            .push(record(&type_records, &ctor_records, &rec_records));
        Ok(self)
    }
}

#[derive(Default)]
struct EnvCache {
    exprs: HashMap<E, u32>,
    levels: HashMap<L, u32>,
}

fn add_all(env: &mut Env, decls: &[Declaration]) {
    for d in decls {
        match d {
            Declaration::Simple(c) => env.add(c.clone()),
            Declaration::Inductive { types, ctors, recs } => {
                for c in types.iter().chain(ctors).chain(recs) {
                    env.add(c.clone());
                }
            }
        }
    }
}

/// The ordinary port's verdict on the last declaration of an export (an inductive block), with
/// every earlier declaration trusted. `Err` carries the kernel's message.
pub fn port_verdict(text: &str) -> Result<(), String> {
    let (mut env, decls) = env::load(std::io::Cursor::new(text))?;
    let Some((Declaration::Inductive { types, ctors, recs }, earlier)) = decls.split_last() else {
        return Err("expected an inductive block last".into());
    };
    add_all(&mut env, earlier);
    add_inductive(
        &mut env,
        Options {
            unfold_theorems: false,
        },
        types.clone(),
        ctors.clone(),
        recs.clone(),
    )
    .map(drop)
    .map_err(|e| e.0)
}

/// Every member name of the last block of an export, in export order.
pub fn last_block_members(text: &str) -> Vec<String> {
    let (env, decls) = env::load(std::io::Cursor::new(text)).unwrap();
    let Some(Declaration::Inductive { types, ctors, recs }) = decls.last() else {
        panic!("expected an inductive block last")
    };
    let mut names: Vec<String> = Vec::new();
    for c in types.iter().chain(ctors).chain(recs) {
        let name = env.name_string(c.name);
        if !names.contains(&name) {
            names.push(name);
        }
    }
    names
}

/// Emit a certificate selecting `exports` with `skip` in force, as `vlean-certify` would.
pub fn certify(
    text: &str,
    exports: &[String],
    skip: &[Check],
) -> Result<vlean_cert::Certificate, String> {
    let mut source = vlean_import::Import::new();
    source
        .read(std::io::Cursor::new(text))
        .map_err(|e| format!("import: {e}"))?;
    let (env, decls) = env::load(std::io::Cursor::new(text))?;
    let boundary = Boundary::from_export(&env, &decls, &mut source).map_err(|e| e.0)?;
    with(skip, || {
        emit_selected(env, decls, boundary, exports, [0; 8])
    })
    .map_err(|e| e.0)
}

/// Emit a certificate outside any lenient scope (the default behaviour).
pub fn certify_default(text: &str, exports: &[String]) -> Result<vlean_cert::Certificate, String> {
    let mut source = vlean_import::Import::new();
    source
        .read(std::io::Cursor::new(text))
        .map_err(|e| format!("import: {e}"))?;
    let (env, decls) = env::load(std::io::Cursor::new(text))?;
    let boundary = Boundary::from_export(&env, &decls, &mut source).map_err(|e| e.0)?;
    emit_selected(env, decls, boundary, exports, [0; 8]).map_err(|e| e.0)
}

/// The name table of an export, for tests that look a name up.
pub fn name_nodes(text: &str) -> Vec<NameNode> {
    env::load(std::io::Cursor::new(text)).unwrap().0.names
}

/// The importer's core of each named member of an export (`vlean-import`, the provider's view).
pub fn importer_cores(text: &str, names: &[String]) -> Vec<(String, vlean_cert::Digest)> {
    let mut importer = vlean_import::Import::new();
    importer.read(std::io::Cursor::new(text)).unwrap();
    names
        .iter()
        .map(|name| {
            let index = importer
                .decls
                .iter()
                .position(|d| importer.name_string(d.name) == *name)
                .unwrap_or_else(|| panic!("{name} is not in the importer's declarations"));
            let core = importer.core(index as u32);
            (name.clone(), vlean_hash::to_u32s(&core))
        })
        .collect()
}
