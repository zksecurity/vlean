//! Redundancy census of vlean coverage certificates (measurement only).
//!
//! usage: certstat FILE.bin... [--group A.bin,B.bin,...]...
//!
//! For each certificate, every ranked rule row is keyed by its conclusion: the catalogue
//! conclusion notation (docs/rule-fields.json) with each field name replaced by a structural
//! hash of the field value (expressions, levels and arrays hashed by structure, slots by
//! kind and name digest, axiom sets by digest, naturals and digests by value). Ids and the
//! derived metadata (bounds, axiom-set ids) are ignored, so two rows have the same key
//! exactly when they state the same conclusion about the same terms.
//!
//! Reported per certificate:
//! - ranked rows, distinct conclusions, repeated rows (= ranked - distinct), by relation;
//! - unranked structural rows and their distinct conclusions (same keying);
//! - a consistency check of the keying: each premise_i_rank reference is resolved to the
//!   ranked row(s) carrying that rank, and the provider's key is compared with the premise
//!   notation instantiated from the consumer's fields.
//!
//! Reported per group (units a batch could share): conclusions derived in more than one
//! unit, and the rows of later units whose conclusion an earlier unit of the group already
//! derived, with the subset whose key involves no universe parameter.
use std::collections::hash_map::DefaultHasher;
use std::collections::{BTreeMap, HashMap, HashSet};
use std::hash::{Hash, Hasher};
use vlean_cert::{schema, ArrayNode, Certificate, ExprNode, Field, Format, LevelNode};

type H = (u64, u64);

fn h2<T: Hash>(x: &T) -> H {
    let mut a = DefaultHasher::new();
    0u8.hash(&mut a);
    x.hash(&mut a);
    let mut b = DefaultHasher::new();
    1u8.hash(&mut b);
    x.hash(&mut b);
    (a.finish(), b.finish())
}

/// Structural hash plus "mentions a universe parameter".
#[derive(Clone, Copy)]
struct C {
    h: H,
    param: bool,
}

struct Canon<'a> {
    cert: &'a Certificate,
    expr: HashMap<u64, usize>,
    level: HashMap<u64, usize>,
    earr: HashMap<u64, usize>,
    larr: HashMap<u64, usize>,
    slot: HashMap<u64, usize>,
    ax: HashMap<u64, usize>,
    memo: HashMap<(u8, u64), C>,
}

fn index<T>(s: &vlean_cert::Store<T>) -> HashMap<u64, usize> {
    s.rows
        .iter()
        .enumerate()
        .map(|(i, r)| (r.id(s.providers).expect("row id"), i))
        .collect()
}

impl<'a> Canon<'a> {
    fn new(cert: &'a Certificate) -> Self {
        Canon {
            cert,
            expr: index(&cert.stores.expressions),
            level: index(&cert.stores.levels),
            earr: index(&cert.stores.expression_arrays),
            larr: index(&cert.stores.level_arrays),
            slot: index(&cert.slots),
            ax: cert.stores.axiom_sets.iter().enumerate().map(|(i, a)| (a.id, i)).collect(),
            memo: HashMap::new(),
        }
    }
    fn get(&mut self, kind: u8, id: u64) -> C {
        if let Some(c) = self.memo.get(&(kind, id)) {
            return *c;
        }
        let c = match kind {
            0 => self.expr_c(id),
            1 => self.level_c(id),
            2 => self.earr_c(id),
            3 => self.larr_c(id),
            4 => {
                let s = &self.cert.slots.rows[self.slot[&id]].node;
                C { h: h2(&(4u8, format!("{:?}", s.kind), s.name)), param: false }
            }
            5 => C { h: h2(&(5u8, self.cert.stores.axiom_sets[self.ax[&id]].digest)), param: false },
            _ => unreachable!(),
        };
        self.memo.insert((kind, id), c);
        c
    }
    fn combine(&mut self, tag: &str, parts: &[(u8, u64)], scalars: &[u64]) -> C {
        let cs: Vec<C> = parts.iter().map(|&(k, i)| self.get(k, i)).collect();
        C {
            h: h2(&(tag, cs.iter().map(|c| c.h).collect::<Vec<_>>(), scalars)),
            param: cs.iter().any(|c| c.param),
        }
    }
    fn expr_c(&mut self, id: u64) -> C {
        let node = self.cert.stores.expressions.rows[self.expr[&id]].node.node.clone();
        match node {
            ExprNode::Bvar { index } => self.combine("bvar", &[], &[index]),
            ExprNode::Fvar { level, ty } => self.combine("fvar", &[(0, ty)], &[level]),
            ExprNode::Sort { level } => self.combine("sort", &[(1, level)], &[]),
            ExprNode::Const { slot, levels } => self.combine("const", &[(4, slot), (3, levels)], &[]),
            ExprNode::App { function, argument } => self.combine("app", &[(0, function), (0, argument)], &[]),
            ExprNode::Lam { domain, body } => self.combine("lam", &[(0, domain), (0, body)], &[]),
            ExprNode::Pi { domain, body } => self.combine("pi", &[(0, domain), (0, body)], &[]),
            ExprNode::Let { ty, value, body } => self.combine("let", &[(0, ty), (0, value), (0, body)], &[]),
            ExprNode::Proj { structure, index, target } => {
                self.combine("proj", &[(4, structure), (0, target)], &[index])
            }
            ExprNode::Nat { digits } => C { h: h2(&("nat", digits)), param: false },
            ExprNode::Str { value } => C { h: h2(&("str", value)), param: false },
        }
    }
    fn level_c(&mut self, id: u64) -> C {
        let node = self.cert.stores.levels.rows[self.level[&id]].node.node.clone();
        match node {
            LevelNode::Zero => self.combine("zero", &[], &[]),
            LevelNode::Succ { level } => self.combine("succ", &[(1, level)], &[]),
            LevelNode::Max { left, right } => self.combine("max", &[(1, left), (1, right)], &[]),
            LevelNode::Imax { left, right } => self.combine("imax", &[(1, left), (1, right)], &[]),
            LevelNode::Param { index } => C { h: h2(&("param", index)), param: true },
        }
    }
    fn earr_c(&mut self, id: u64) -> C {
        let node = self.cert.stores.expression_arrays.rows[self.earr[&id]].node.node.clone();
        match node {
            ArrayNode::Nil => self.combine("enil", &[], &[]),
            ArrayNode::Snoc { prefix, entry } => self.combine("esnoc", &[(2, prefix), (0, entry)], &[]),
        }
    }
    fn larr_c(&mut self, id: u64) -> C {
        let node = self.cert.stores.level_arrays.rows[self.larr[&id]].node.node.clone();
        match node {
            ArrayNode::Nil => self.combine("lnil", &[], &[]),
            ArrayNode::Snoc { prefix, entry } => self.combine("lsnoc", &[(3, prefix), (1, entry)], &[]),
        }
    }
    fn field(&mut self, ty: schema::FieldType, f: &Field, plus: bool) -> C {
        use schema::FieldType as T;
        match (ty, f) {
            (T::Natural, Field::Integer(n)) => C { h: h2(&("n", n + u64::from(plus))), param: false },
            (T::Expression, Field::Integer(i)) => self.get(0, *i),
            (T::Level, Field::Integer(i)) => self.get(1, *i),
            (T::ExpressionArray, Field::Integer(i)) => self.get(2, *i),
            (T::LevelArray, Field::Integer(i)) => self.get(3, *i),
            (T::Slot, Field::Integer(i)) => self.get(4, *i),
            (T::AxiomSet, Field::Integer(i)) => self.get(5, *i),
            (_, other) => C { h: h2(&format!("{other:?}")), param: false },
        }
    }
}

/// Split notation into identifier-like tokens and punctuation.
fn tokens(s: &str) -> Vec<String> {
    let mut out = vec![];
    let mut cur = String::new();
    for ch in s.chars() {
        if ch.is_alphanumeric() || ch == '_' || ch == '\'' {
            cur.push(ch);
        } else {
            if !cur.is_empty() {
                out.push(std::mem::take(&mut cur));
            }
            out.push(ch.to_string());
        }
    }
    if !cur.is_empty() {
        out.push(cur);
    }
    out
}

/// Instantiate notation with the row's field values. Returns None if a mentioned field is absent.
fn key(
    canon: &mut Canon,
    notation: &[String],
    types: &BTreeMap<String, schema::FieldType>,
    fields: &vlean_cert::Fields,
) -> Option<C> {
    let mut parts: Vec<H> = vec![];
    let mut param = false;
    let mut i = 0;
    while i < notation.len() {
        let t = &notation[i];
        if let Some(ty) = types.get(t) {
            let plus = notation.get(i + 1).map(String::as_str) == Some("+")
                && notation.get(i + 2).map(String::as_str) == Some("1");
            let c = canon.field(*ty, fields.get(t)?, plus);
            param |= c.param;
            parts.push(c.h);
            if plus {
                i += 2;
            }
        } else {
            parts.push(h2(t));
        }
        i += 1;
    }
    Some(C { h: h2(&parts), param })
}

fn relation(notation: &str) -> String {
    notation.split(|c: char| !c.is_alphanumeric()).next().unwrap_or("").to_string()
}

struct Unit {
    file: String,
    keys: Vec<(H, bool, String, bool)>, // per row in order: key, mentions param, rule, ranked
}

fn analyse(file: &str) -> (serde_json::Value, Unit) {
    let cert = Certificate::read(std::fs::File::open(file).expect("open"), Format::Bincode, 4 << 30).expect("read");
    let cat = schema::catalog();
    let rules: HashMap<&str, &schema::RuleSchema> = cat.rules.iter().map(|r| (r.rule.as_str(), r)).collect();
    let concl_tok: HashMap<&str, Vec<String>> = cat.rules.iter().map(|r| (r.rule.as_str(), tokens(&r.conclusion))).collect();
    let prem_tok: HashMap<&str, Vec<Vec<String>>> = cat
        .rules
        .iter()
        .map(|r| (r.rule.as_str(), r.premises.iter().map(|p| tokens(&p.fact)).collect()))
        .collect();
    let mut canon = Canon::new(&cert);
    let mut ranked = vec![]; // (row index, key, rank)
    let mut unranked = 0u64;
    let mut unranked_keys = HashSet::new();
    let mut by_rel: BTreeMap<String, (u64, HashSet<H>)> = BTreeMap::new();
    let mut unit = Unit { file: file.to_string(), keys: vec![] };
    let mut rank_order_violations = 0u64;
    let mut last_rank = 0u64;
    for (i, row) in cert.rules.iter().enumerate() {
        let s = rules[row.rule.as_str()];
        let k = key(&mut canon, &concl_tok[row.rule.as_str()], &s.fields, &row.fields).expect("conclusion field");
        match row.rank {
            Some(r) => {
                if r < last_rank {
                    rank_order_violations += 1;
                }
                last_rank = last_rank.max(r);
                let rel = relation(&s.conclusion);
                let e = by_rel.entry(rel.clone()).or_default();
                e.0 += 1;
                e.1.insert(k.h);
                ranked.push((i, k.h, r));
            }
            None => {
                unranked += 1;
                unranked_keys.insert(k.h);
            }
        }
        unit.keys.push((k.h, k.param, row.rule.clone(), row.rank.is_some()));
    }
    // Keying check: a premise names the rank of its provider; compare the provider's key
    // with the instantiated premise notation.
    let mut by_rank: HashMap<u64, Vec<usize>> = HashMap::new();
    for (n, &(_, _, r)) in ranked.iter().enumerate() {
        by_rank.entry(r).or_default().push(n);
    }
    let shared_ranks = by_rank.values().filter(|v| v.len() > 1).count();
    let (mut premise_refs, mut external, mut ambiguous, mut notation_match, mut notation_differs) = (0u64, 0u64, 0u64, 0u64, 0u64);
    for &(i, _, _) in ranked.iter() {
        let row = &cert.rules[i];
        let s = rules[row.rule.as_str()];
        for (pi, pt) in prem_tok[row.rule.as_str()].iter().enumerate() {
            let Some(Field::Integer(pr)) = row.fields.get(&format!("premise_{pi}_rank")) else { continue };
            premise_refs += 1;
            let pk = key(&mut canon, pt, &s.fields, &row.fields);
            let candidates = by_rank.get(pr).cloned().unwrap_or_default();
            let m = match candidates.len() {
                0 => {
                    external += 1;
                    continue;
                }
                1 => candidates[0],
                _ => match candidates.iter().find(|&&m| pk.is_some_and(|pk| ranked[m].1 == pk.h)) {
                    Some(&m) => m,
                    None => {
                        ambiguous += 1;
                        continue;
                    }
                },
            };
            if pk.is_some_and(|pk| ranked[m].1 == pk.h) {
                notation_match += 1;
            } else {
                notation_differs += 1;
            }
        }
    }
    let distinct: HashSet<H> = ranked.iter().map(|x| x.1).collect();
    // Per rule kind: rows, distinct conclusions, and rows whose conclusion an earlier row
    // (in certificate order, any rule) already derived.
    let mut seen_any: HashSet<H> = HashSet::new();
    let mut by_rule: BTreeMap<String, (bool, u64, HashSet<H>, u64)> = BTreeMap::new();
    for (k, _, rule, is_ranked) in &unit.keys {
        let e = by_rule.entry(rule.clone()).or_insert((*is_ranked, 0, HashSet::new(), 0));
        e.1 += 1;
        e.2.insert(*k);
        if !seen_any.insert(*k) {
            e.3 += 1;
        }
    }
    let by_rule: BTreeMap<String, serde_json::Value> = by_rule
        .into_iter()
        .map(|(k, (rk, n, d, re))| (k, serde_json::json!({"ranked": rk, "rows": n, "distinct": d.len(), "rederived": re})))
        .collect();
    let rels: BTreeMap<String, serde_json::Value> = by_rel
        .into_iter()
        .map(|(k, (n, s))| (k, serde_json::json!({"rows": n, "distinct": s.len()})))
        .collect();
    let v = serde_json::json!({
        "file": file,
        "rule_rows": cert.rules.len(),
        "ranked_rows": ranked.len(),
        "distinct_ranked_conclusions": distinct.len(),
        "repeated_ranked_rows": ranked.len() - distinct.len(),
        "unranked_rows": unranked,
        "distinct_unranked_conclusions": unranked_keys.len(),
        "by_relation": rels,
        "by_rule": by_rule,
        "ranks_shared_by_several_rows": shared_ranks,
        "premise_references": premise_refs,
        "premise_references_outside_ranked_rows": external,
        "premise_references_ambiguous": ambiguous,
        "premise_provider_matches_notation": notation_match,
        "premise_provider_notation_not_comparable": notation_differs,
        "rank_order_violations": rank_order_violations,
    });
    (v, unit)
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let mut files = vec![];
    let mut groups: Vec<Vec<String>> = vec![];
    let mut it = args.into_iter();
    while let Some(a) = it.next() {
        if a == "--group" {
            groups.push(it.next().expect("group").split(',').map(String::from).collect());
        } else {
            files.push(a);
        }
    }
    let mut units: HashMap<String, Unit> = HashMap::new();
    for f in files.iter().chain(groups.iter().flatten()) {
        if units.contains_key(f) {
            continue;
        }
        let (v, u) = analyse(f);
        if files.contains(f) {
            println!("{}", serde_json::json!({"unit": v}));
        }
        units.insert(f.clone(), u);
    }
    for g in &groups {
        // Rows of a later unit whose conclusion an earlier unit of the group derived.
        let mut first_unit: HashMap<H, usize> = HashMap::new();
        let mut in_units: HashMap<H, HashSet<usize>> = HashMap::new();
        let mut by_rule: BTreeMap<String, [u64; 4]> = BTreeMap::new(); // rows, cross, cross_closed, within
        let mut ranked_flag: HashMap<String, bool> = HashMap::new();
        for (p, f) in g.iter().enumerate() {
            let u = &units[f];
            let mut local = HashSet::new();
            for (k, param, rule, rk) in &u.keys {
                ranked_flag.insert(rule.clone(), *rk);
                let e = by_rule.entry(rule.clone()).or_default();
                e[0] += 1;
                in_units.entry(*k).or_default().insert(p);
                match first_unit.get(k) {
                    Some(&q) if q < p => {
                        e[1] += 1;
                        e[2] += u64::from(!param);
                    }
                    _ => {
                        if !local.insert(*k) {
                            e[3] += 1;
                        }
                    }
                }
                first_unit.entry(*k).or_insert(p);
                let _ = &u.file;
            }
        }
        let mut tot = [[0u64; 4]; 2];
        for (r, e) in &by_rule {
            let t = &mut tot[usize::from(ranked_flag[r])];
            for i in 0..4 {
                t[i] += e[i];
            }
        }
        let shared = in_units.values().filter(|s| s.len() > 1).count();
        let by_rule: BTreeMap<String, serde_json::Value> = by_rule
            .into_iter()
            .map(|(r, e)| (r.clone(), serde_json::json!({"ranked": ranked_flag[&r], "rows": e[0], "rederived_from_earlier_unit": e[1], "of_which_without_universe_parameters": e[2], "rederived_within_own_unit": e[3]})))
            .collect();
        let t = |x: [u64; 4]| serde_json::json!({"rows": x[0], "rederived_from_earlier_unit": x[1], "of_which_without_universe_parameters": x[2], "rederived_within_own_unit": x[3]});
        println!(
            "{}",
            serde_json::json!({"group": {"files": g, "units": g.len(), "distinct_conclusions": in_units.len(),
                "conclusions_in_more_than_one_unit": shared, "ranked": t(tot[1]), "unranked": t(tot[0]), "by_rule": by_rule}})
        );
    }
}
