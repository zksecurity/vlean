//! Diagnostic (row-anomaly report): streaming rule histogram and attribution of one saved
//! bincode certificate. Usage: row-anomaly CERT.bin EXPORT.ndjson OUT.json [TOP]
//! Memory: stores plus a compact copy of the rule rows (integer fields only).
use serde::de::{DeserializeSeed, SeqAccess, Visitor};
use serde::Deserializer;
use serde_json::json;
use std::collections::{BTreeMap, HashMap};
use std::io::{BufRead, BufReader};
use vlean_cert::{schema::catalog, ExprNode, Field, Id, RuleInstance, Slot, Store, Stores};

struct Row {
    rule: u16,
    rank: Option<u64>,
    ints: Vec<u64>, // in schema field order (BTreeMap key order); u64::MAX for digest fields
}
struct Rules {
    names: Vec<String>,
    index: HashMap<String, u16>,
    fields: Vec<Vec<String>>,
    rows: Vec<Row>,
}
struct Sink<'a>(&'a mut Rules);
impl<'de> DeserializeSeed<'de> for Sink<'_> {
    type Value = ();
    fn deserialize<D: Deserializer<'de>>(self, d: D) -> Result<(), D::Error> {
        d.deserialize_seq(self)
    }
}
impl<'de> Visitor<'de> for Sink<'_> {
    type Value = ();
    fn expecting(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        f.write_str("rules")
    }
    fn visit_seq<A: SeqAccess<'de>>(self, mut s: A) -> Result<(), A::Error> {
        let r = self.0;
        while let Some(row) = s.next_element::<RuleInstance>()? {
            let id = match r.index.get(&row.rule) {
                Some(i) => *i,
                None => {
                    let i = r.names.len() as u16;
                    r.names.push(row.rule.clone());
                    r.index.insert(row.rule.clone(), i);
                    let schema = catalog().rule(&row.rule).expect("rule");
                    let mut f: Vec<String> = schema.fields.keys().cloned().collect();
                    // premise ranks are extra integer fields
                    for k in row.fields.keys() {
                        if !f.contains(k) {
                            f.push(k.clone());
                        }
                    }
                    r.fields.push(f);
                    i
                }
            };
            let names = &mut r.fields[id as usize];
            for k in row.fields.keys() {
                if !names.contains(k) {
                    names.push(k.clone());
                }
            }
            let ints = names
                .iter()
                .map(|k| match row.fields.get(k) {
                    Some(Field::Integer(x)) => *x,
                    Some(_) => u64::MAX - 1,
                    None => u64::MAX,
                })
                .collect();
            r.rows.push(Row {
                rule: id,
                rank: row.rank,
                ints,
            });
        }
        Ok(())
    }
}
struct Whole<'a>(&'a mut Rules);
impl<'de> DeserializeSeed<'de> for Whole<'_> {
    type Value = (Stores, Store<Slot>, Vec<vlean_cert::Import>, Vec<Id>);
    fn deserialize<D: Deserializer<'de>>(self, d: D) -> Result<Self::Value, D::Error> {
        d.deserialize_tuple(5, self)
    }
}
impl<'de> Visitor<'de> for Whole<'_> {
    type Value = (Stores, Store<Slot>, Vec<vlean_cert::Import>, Vec<Id>);
    fn expecting(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        f.write_str("certificate")
    }
    fn visit_seq<A: SeqAccess<'de>>(self, mut s: A) -> Result<Self::Value, A::Error> {
        let stores = s.next_element()?.unwrap();
        let slots = s.next_element()?.unwrap();
        let imports = s.next_element()?.unwrap();
        let exports = s.next_element()?.unwrap();
        s.next_element_seed(Sink(self.0))?.unwrap();
        Ok((stores, slots, imports, exports))
    }
}

fn group(rule: &str) -> &'static str {
    let r = rule;
    if r.starts_with("get-") || r.starts_with("lget-") {
        "structural:array-lookup"
    } else if r.starts_with("inst-") {
        "substitution:inst"
    } else if r.starts_with("abs-") {
        "substitution:abs"
    } else if r.starts_with("linst") || r.starts_with("lsub") {
        "substitution:level-inst"
    } else if r.starts_with("spine-") {
        "structural:spine"
    } else if r == "digest" || r == "ldigest" || r == "ladigest" || r == "bldigest" {
        "structural:digest"
    } else if r.starts_with("nat-") || r.starts_with("red-nat-") {
        "literal-arithmetic"
    } else if r.starts_with("string-") || r.ends_with("-string") {
        "literal-string"
    } else if r.starts_with("leq-")
        || r.starts_with("lvleqa")
        || r.starts_with("lmax")
        || r.starts_with("limax")
        || r.starts_with("loffset")
        || r.starts_with("lz-")
        || r.starts_with("lp-")
    {
        "level-arithmetic"
    } else if r.starts_with("check-") || r.starts_with("infer-") || r.starts_with("proj-") {
        "typing"
    } else if r.starts_with("red-") {
        "reduction"
    } else if r.starts_with("defeq-") || r.starts_with("eta-") {
        "definitional-equality"
    } else if r.starts_with("adm") {
        "admission"
    } else {
        "other-structural"
    }
}

// Parse a conclusion/premise fact such as `Red(e,e_prime)` or `NatAdd(a,b,sum,i+1,next)`.
fn fact(text: &str, names: &[String], ints: &[u64]) -> Option<(String, Vec<u64>)> {
    let relation = text.split('(').next()?.trim().to_string();
    let mut args = vec![];
    for s in text[relation.len()..]
        .split(|c: char| !c.is_ascii_alphanumeric() && c != '_' && c != '+')
        .filter(|s| !s.is_empty())
    {
        let mut p = s.split('+');
        let x = p.next()?;
        let base = match x.parse::<u64>() {
            Ok(v) => v,
            Err(_) => {
                let i = names.iter().position(|n| n == x)?;
                let v = ints[i];
                if v >= u64::MAX - 1 {
                    return None;
                }
                v
            }
        };
        args.push(base + p.next().map(|x| x.parse::<u64>().unwrap_or(0)).unwrap_or(0));
    }
    Some((relation, args))
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let a: Vec<String> = std::env::args().collect();
    let top: usize = a.get(4).map(|s| s.parse().unwrap()).unwrap_or(40);
    let mut rules = Rules {
        names: vec![],
        index: HashMap::new(),
        fields: vec![],
        rows: vec![],
    };
    let opts = {
        use bincode::Options;
        bincode::DefaultOptions::new()
            .with_fixint_encoding()
            .with_little_endian()
            .with_limit(1 << 34)
    };
    let (stores, slots, imports, _exports) = {
        use bincode::Options;
        let r = BufReader::with_capacity(1 << 20, std::fs::File::open(&a[1])?);
        let mut de = bincode::Deserializer::with_reader(r, opts);
        let _ = opts;
        Whole(&mut rules).deserialize(&mut de)?
    };
    eprintln!("read {} rules", rules.rows.len());
    // names
    let mut imp = vlean_import::Import::new();
    for line in BufReader::new(std::fs::File::open(&a[2])?).lines() {
        let line = line?;
        if line.starts_with("{\"in\":") {
            imp.line(&line)?;
        }
    }
    let mut want: HashMap<[u32; 8], usize> = HashMap::new();
    for (i, s) in slots.rows.iter().enumerate() {
        want.insert(s.node.name, i);
    }
    let mut slot_name = vec![String::from("?"); slots.rows.len()];
    let mut n = 1u32;
    let mut found = 0;
    while found < want.len() {
        let d = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| imp.name_digest(n)));
        let Ok(d) = d else { break };
        let d = vlean_hash::to_u32s(&d);
        if let Some(i) = want.get(&d) {
            slot_name[*i] = imp.name_string(n);
            found += 1;
        }
        n += 1;
    }
    let slot_by_id: HashMap<u64, usize> = slots
        .rows
        .iter()
        .enumerate()
        .map(|(i, r)| (r.id(slots.providers).unwrap(), i))
        .collect();
    let sname = |id: u64| -> String {
        slot_by_id
            .get(&id)
            .map(|i| slot_name[*i].clone())
            .unwrap_or_else(|| format!("slot#{id}"))
    };
    let ex = &stores.expressions;
    let expr_by_id: HashMap<u64, usize> = ex
        .rows
        .iter()
        .enumerate()
        .map(|(i, r)| (r.id(ex.providers).unwrap(), i))
        .collect();
    let node = |id: u64| -> Option<&ExprNode> { expr_by_id.get(&id).map(|i| &ex.rows[*i].node.node) };
    // expression printer, depth limited
    fn show<'a>(
        id: u64,
        node: &dyn Fn(u64) -> Option<&'a ExprNode>,
        sname: &dyn Fn(u64) -> String,
        depth: usize,
        out: &mut String,
    ) {
        if out.len() > 1500 {
            return;
        }
        let Some(n) = node(id) else {
            out.push_str(&format!("#{id}"));
            return;
        };
        if depth == 0 {
            out.push('…');
            return;
        }
        match n {
            ExprNode::Bvar { index } => out.push_str(&format!("#{index}")),
            ExprNode::Fvar { level, .. } => out.push_str(&format!("x{level}")),
            ExprNode::Sort { .. } => out.push_str("Sort"),
            ExprNode::Const { slot, .. } => out.push_str(&sname(*slot)),
            ExprNode::App { .. } => {
                let mut args = vec![];
                let mut h = id;
                while let Some(ExprNode::App { function, argument }) = node(h) {
                    args.push(*argument);
                    h = *function;
                }
                out.push('(');
                show(h, node, sname, depth - 1, out);
                for a in args.iter().rev() {
                    out.push(' ');
                    show(*a, node, sname, depth - 1, out);
                }
                out.push(')');
            }
            ExprNode::Lam { domain, body } => {
                out.push_str("(fun _:");
                show(*domain, node, sname, depth - 1, out);
                out.push_str(" => ");
                show(*body, node, sname, depth - 1, out);
                out.push(')');
            }
            ExprNode::Pi { domain, body } => {
                out.push_str("((_:");
                show(*domain, node, sname, depth - 1, out);
                out.push_str(") -> ");
                show(*body, node, sname, depth - 1, out);
                out.push(')');
            }
            ExprNode::Let { value, body, .. } => {
                out.push_str("(let := ");
                show(*value, node, sname, depth - 1, out);
                out.push_str("; ");
                show(*body, node, sname, depth - 1, out);
                out.push(')');
            }
            ExprNode::Proj {
                index, target, structure,
            } => {
                show(*target, node, sname, depth - 1, out);
                out.push_str(&format!(".{}{}", sname(*structure).rsplit('.').next().unwrap_or(""), index));
            }
            ExprNode::Nat { digits } => {
                let mut v = num_bigint::BigUint::default();
                for d in digits.iter().rev() {
                    v = (v << 24u32) + num_bigint::BigUint::from(*d);
                }
                out.push_str(&v.to_string());
            }
            ExprNode::Str { value } => out.push_str(&format!("{value:?}")),
        }
    }
    let pretty = |id: u64, depth: usize| {
        let mut s = String::new();
        show(id, &node, &sname, depth, &mut s);
        s
    };
    let fidx = |rule: u16, f: &str| rules.fields[rule as usize].iter().position(|k| k == f);
    let get = |row: &Row, f: &str| -> Option<u64> {
        let i = fidx(row.rule, f)?;
        let v = *row.ints.get(i)?;
        (v < u64::MAX - 1).then_some(v)
    };

    // A. histogram
    let mut by_rule: BTreeMap<String, u64> = BTreeMap::new();
    let mut by_group: BTreeMap<&str, u64> = BTreeMap::new();
    let mut ranked = 0u64;
    for r in &rules.rows {
        let nm = &rules.names[r.rule as usize];
        *by_rule.entry(nm.clone()).or_default() += 1;
        *by_group.entry(group(nm)).or_default() += 1;
        ranked += r.rank.is_some() as u64;
    }
    let mut hist: Vec<_> = by_rule.iter().collect();
    hist.sort_by(|a, b| b.1.cmp(a.1));
    // B. literal widths
    let digits = |id: u64| -> Option<usize> {
        match node(id)? {
            ExprNode::Nat { digits } => Some(digits.len()),
            _ => None,
        }
    };
    let mut nat: BTreeMap<String, (u64, usize, usize, BTreeMap<usize, u64>)> = BTreeMap::new();
    for r in &rules.rows {
        let nm = &rules.names[r.rule as usize];
        if nm.starts_with("red-nat-") {
            let w = ["A", "B", "e_prime", "e"]
                .iter()
                .filter_map(|f| get(r, f).and_then(digits))
                .max()
                .unwrap_or(0);
            let e = nat.entry(nm.clone()).or_default();
            e.0 += 1;
            e.1 = e.1.max(w);
            e.2 += w;
            *e.3.entry(w).or_default() += 1;
        }
    }
    // C. delta / iota per constant
    let mut delta: HashMap<String, u64> = HashMap::new();
    let mut iota: HashMap<String, u64> = HashMap::new();
    for r in &rules.rows {
        let nm = rules.names[r.rule as usize].as_str();
        if nm == "red-delta" {
            *delta.entry(sname(get(r, "c").unwrap())).or_default() += 1;
        } else if nm.starts_with("red-iota") {
            if let Some(c) = get(r, "r") {
                *iota.entry(sname(c)).or_default() += 1;
            } else {
                *iota.entry(nm.to_string()).or_default() += 1;
            }
        }
    }
    let sorted = |m: HashMap<String, u64>| {
        let mut v: Vec<_> = m.into_iter().collect();
        v.sort_by(|a, b| b.1.cmp(&a.1));
        v.truncate(top);
        v
    };
    // D. ranked DAG and spanning-tree attribution
    let cat = catalog();
    let rel_conclusion: Vec<String> = rules
        .names
        .iter()
        .map(|n| cat.rule(n).unwrap().conclusion.clone())
        .collect();
    let mut producer: HashMap<(String, Vec<u64>, u64), u32> = HashMap::new();
    for (i, r) in rules.rows.iter().enumerate() {
        if let Some(rank) = r.rank {
            if let Some(f) = fact(&rel_conclusion[r.rule as usize], &rules.fields[r.rule as usize], &r.ints) {
                producer.insert((f.0, f.1, rank), i as u32);
            }
        }
    }
    let mut premises: Vec<Vec<u32>> = vec![vec![]; rules.rows.len()];
    let mut used = vec![false; rules.rows.len()];
    let mut unresolved = 0u64;
    let mut unresolved_by: HashMap<String, u64> = HashMap::new();
    for (i, r) in rules.rows.iter().enumerate() {
        if r.rank.is_none() {
            continue;
        }
        let schema = cat.rule(&rules.names[r.rule as usize]).unwrap();
        for (k, p) in schema.premises.iter().enumerate() {
            let Some(q) = get(r, &format!("premise_{k}_rank")) else { continue };
            match fact(&p.fact, &rules.fields[r.rule as usize], &r.ints) {
                Some(f) => {
                    if let Some(j) = producer.get(&(f.0, f.1, q)) {
                        premises[i].push(*j);
                        used[*j as usize] = true;
                    } else if !p.fact.starts_with("Const") && !p.fact.starts_with("RecData") && !p.fact.starts_with("CtorData") {
                        unresolved += 1;
                        *unresolved_by.entry(format!("{} <- {}", rules.names[r.rule as usize], p.fact)).or_default() += 1;
                    }
                }
                None => {
                    unresolved += 1;
                    *unresolved_by.entry(format!("{} <- {} (unparsed)", rules.names[r.rule as usize], p.fact)).or_default() += 1;
                }
            }
        }
    }
    // (e) duplicate conclusions: ranked facts proven more than once (any rank), and unranked
    // rows repeated exactly (same rule and integer fields).
    let mut distinct_facts: std::collections::HashSet<(String, Vec<u64>)> = Default::default();
    let mut dup_by_rel: HashMap<String, u64> = HashMap::new();
    for (rel, args, _) in producer.keys() {
        if !distinct_facts.insert((rel.clone(), args.clone())) {
            *dup_by_rel.entry(rel.clone()).or_default() += 1;
        }
    }
    let ranked_distinct = distinct_facts.len();
    drop(distinct_facts);
    let mut seen_unranked: std::collections::HashSet<(u16, &[u64])> = Default::default();
    let mut unranked_dups = 0u64;
    for r in &rules.rows {
        if r.rank.is_none() && !seen_unranked.insert((r.rule, &r.ints)) {
            unranked_dups += 1;
        }
    }
    drop(seen_unranked);
    drop(producer);
    // spanning tree by DFS from roots (unused ranked rows), in emission order
    let nrows = rules.rows.len();
    let mut parent = vec![u32::MAX; nrows];
    let mut seen = vec![false; nrows];
    let mut order = Vec::with_capacity(nrows);
    let mut roots = vec![];
    for i in 0..nrows {
        if rules.rows[i].rank.is_some() && !used[i] {
            roots.push(i as u32);
        }
    }
    for &root in roots.iter().rev() {
        let mut stack = vec![root];
        seen[root as usize] = true;
        while let Some(x) = stack.pop() {
            order.push(x);
            for &p in &premises[x as usize] {
                if !seen[p as usize] {
                    seen[p as usize] = true;
                    parent[p as usize] = x;
                    stack.push(p);
                }
            }
        }
    }
    // inclusive spanning-subtree sizes (ranked rows only)
    let mut size = vec![1u64; nrows];
    for &x in order.iter().rev() {
        let p = parent[x as usize];
        if p != u32::MAX {
            size[p as usize] += size[x as usize];
        }
    }
    let is = |i: usize, n: &str| rules.names[rules.rows[i].rule as usize] == n;
    // nearest delta ancestor attribution: "own" rows of each delta label
    let mut label = vec![u32::MAX; nrows]; // index of nearest red-delta row (inclusive)
    for &x in &order {
        let x = x as usize;
        label[x] = if is(x, "red-delta") {
            x as u32
        } else if parent[x] != u32::MAX {
            label[parent[x] as usize]
        } else {
            u32::MAX
        };
    }
    let mut own_by_const: HashMap<String, u64> = HashMap::new();
    let mut incl_by_const: HashMap<String, u64> = HashMap::new();
    for x in 0..nrows {
        if !seen[x] {
            continue;
        }
        let l = label[x];
        let k = if l == u32::MAX {
            "<no delta ancestor>".to_string()
        } else {
            sname(get(&rules.rows[l as usize], "c").unwrap())
        };
        *own_by_const.entry(k).or_default() += 1;
        if is(x, "red-delta") {
            // inclusive, counted only at the outermost delta for that constant would need a walk
            *incl_by_const.entry(sname(get(&rules.rows[x], "c").unwrap())).or_default() += 0;
        }
    }
    // inclusive by constant: sum of sizes over delta rows that have no delta ancestor with same constant
    for x in 0..nrows {
        if !seen[x] || !is(x, "red-delta") {
            continue;
        }
        let c = get(&rules.rows[x], "c").unwrap();
        let mut p = parent[x];
        let mut nested = false;
        while p != u32::MAX {
            if is(p as usize, "red-delta") && get(&rules.rows[p as usize], "c") == Some(c) {
                nested = true;
                break;
            }
            p = parent[p as usize];
        }
        if !nested {
            *incl_by_const.entry(sname(c)).or_default() += size[x];
        }
    }
    // biggest single subtrees of judgments of interest
    let mut big: Vec<(u64, usize)> = (0..nrows)
        .filter(|&i| seen[i])
        .filter(|&i| {
            let n = &rules.names[rules.rows[i].rule as usize];
            n == "red-delta" || n.starts_with("red-iota") || n == "defeq-red" || n == "red-trans" || n.starts_with("defeq-")
        })
        .map(|i| (size[i], i))
        .collect();
    big.sort_by(|a, b| b.cmp(a));
    let mut big_rows = vec![];
    let mut shown = 0;
    for (s, i) in &big {
        if shown >= top {
            break;
        }
        // skip a row whose parent has nearly the same size (chain)
        let p = parent[*i];
        if p != u32::MAX && size[p as usize] < s + s / 50 + 3 && shown > 0 {
            continue;
        }
        shown += 1;
        let r = &rules.rows[*i];
        let nm = &rules.names[r.rule as usize];
        let (l, rr) = match nm.as_str() {
            n if n.starts_with("red-") => (get(r, "e"), get(r, "e_prime").or(get(r, "e2"))),
            _ => (get(r, "a"), get(r, "b")),
        };
        big_rows.push(json!({
            "row": i, "rule": nm, "subtree_ranked_rows": s,
            "const": get(r, "c").map(sname),
            "lhs": l.map(|x| pretty(x, 6)), "rhs": rr.map(|x| pretty(x, 6)),
        }));
    }
    // red-nat rows: which literal expressions, top by occurrences
    let mut nat_exprs: HashMap<String, u64> = HashMap::new();
    for r in &rules.rows {
        let nm = rules.names[r.rule as usize].as_str();
        if nm.starts_with("red-nat-") {
            if let Some(e) = get(r, "e") {
                *nat_exprs.entry(format!("{nm}: {}", pretty(e, 4))).or_default() += 1;
            }
        }
    }
    let describe = |i: usize| -> serde_json::Value {
        let r = &rules.rows[i];
        let nm = &rules.names[r.rule as usize];
        let (l, rr) = match nm.as_str() {
            n if n.starts_with("red-") => (get(r, "e"), get(r, "e_prime").or(get(r, "e2"))),
            n if n.starts_with("infer-") || n.starts_with("check-") => (get(r, "e"), get(r, "R").or(get(r, "T"))),
            _ => (get(r, "a"), get(r, "b")),
        };
        json!({"row": i, "rule": nm, "rank": r.rank, "size": size[i], "const": get(r, "c").or(get(r, "r")).map(sname),
               "lhs": l.map(|x| pretty(x, 7)), "rhs": rr.map(|x| pretty(x, 5))})
    };
    let chain = |start: usize| -> Vec<serde_json::Value> {
        let mut v = vec![];
        let mut x = start as u32;
        while x != u32::MAX && v.len() < 100000 {
            v.push(describe(x as usize));
            x = parent[x as usize];
        }
        v
    };
    let first = |pred: &dyn Fn(usize) -> bool| (0..nrows).find(|&i| seen[i] && pred(i));
    let nat_rec_slot = slot_by_id.iter().find(|(_, i)| slot_name[**i] == "Nat.rec").map(|(id, _)| *id);
    let mut iota_shapes: HashMap<String, u64> = HashMap::new();
    for i in 0..nrows {
        if is(i, "red-iota") {
            if let Some(e) = get(&rules.rows[i], "e") {
                *iota_shapes.entry(pretty(e, 3)).or_default() += 1;
            }
        }
    }
    let lit_is = |id: u64, v: u32| matches!(node(id), Some(ExprNode::Nat { digits }) if digits.as_slice() == [v]);
    let chains = json!({
        "iota_shapes": sorted(iota_shapes),
        "red_nat_succ_2000": first(&|i| is(i, "red-nat-succ") && get(&rules.rows[i], "e").is_some_and(|e| lit_is(e, 2000))).map(chain),
        "first_nat_rec_iota": first(&|i| is(i, "red-iota") && get(&rules.rows[i], "r") == nat_rec_slot).map(chain),
        "first_red_nat_succ": first(&|i| is(i, "red-nat-succ")).map(chain),
    });
    // rule breakdown inside the biggest subtree (spanning tree); subtrees are contiguous in `order`
    let mut pos = vec![usize::MAX; nrows];
    for (k, &x) in order.iter().enumerate() {
        pos[x as usize] = k;
    }
    let mut inside: BTreeMap<String, u64> = BTreeMap::new();
    let mut inside_rows = vec![false; nrows];
    if let Some((_, b)) = big.first() {
        let start = pos[*b];
        for &x in &order[start..start + size[*b] as usize] {
            inside_rows[x as usize] = true;
            *inside.entry(rules.names[rules.rows[x as usize].rule as usize].clone()).or_default() += 1;
        }
    }
    let nat_rec_iota_inside = (0..nrows)
        .filter(|&i| is(i, "red-iota") && get(&rules.rows[i], "r") == nat_rec_slot && inside_rows[i])
        .count();
    // Unranked rows: attribute each to the next ranked row in certificate order (emission order).
    let mut unranked_inside = 0u64;
    let mut unranked_total = 0u64;
    let mut pending = 0u64;
    let mut unranked_inside_by: BTreeMap<String, u64> = BTreeMap::new();
    let mut pend_rules: Vec<u16> = vec![];
    let mut monotone_ranks = true;
    let mut last_rank = 0u64;
    for i in 0..nrows {
        match rules.rows[i].rank {
            None => {
                pending += 1;
                unranked_total += 1;
                pend_rules.push(rules.rows[i].rule);
            }
            Some(rk) => {
                if rk < last_rank {
                    monotone_ranks = false;
                }
                last_rank = rk;
                if inside_rows[i] {
                    unranked_inside += pending;
                    for r in &pend_rules {
                        *unranked_inside_by.entry(rules.names[*r as usize].clone()).or_default() += 1;
                    }
                }
                pending = 0;
                pend_rules.clear();
            }
        }
    }
    let beta_rows: Vec<usize> = (0..nrows).filter(|&i| is(i, "red-beta")).collect();
    let beta_inside = beta_rows.iter().filter(|&&i| inside_rows[i]).count();
    // root judgments by subtree size
    let mut rs: Vec<(u64, u32)> = roots.iter().map(|&r| (size[r as usize], r)).collect();
    rs.sort_by(|a, b| b.cmp(a));
    let root_list: Vec<_> = rs.iter().take(15).map(|(_, r)| describe(*r as usize)).collect();
    let store = json!({
        "expressions": stores.expressions.rows.len(),
        "levels": stores.levels.rows.len(),
        "expression_arrays": stores.expression_arrays.rows.len(),
        "level_arrays": stores.level_arrays.rows.len(),
        "slots": slots.rows.len(),
        "imports": imports.len(),
    });
    let out = json!({
        "cert": a[1],
        "rule_rows": nrows,
        "ranked_rows": ranked,
        "stores": store,
        "by_group": by_group,
        "by_rule_top": hist.iter().take(top).map(|(k, v)| json!([k, v])).collect::<Vec<_>>(),
        "by_rule": by_rule,
        "nat_ops": nat.iter().map(|(k, v)| json!({"rule":k,"count":v.0,"max_digits24":v.1,"sum_digits24":v.2,"width_hist":v.3})).collect::<Vec<_>>(),
        "nat_exprs_top": sorted(nat_exprs),
        "delta_rows_by_const": sorted(delta),
        "iota_rows_by_recursor": sorted(iota),
        "duplicates": json!({"ranked_facts_distinct": ranked_distinct, "ranked_dup_by_relation": dup_by_rel, "unranked_exact_duplicates": unranked_dups}),
        "dag": json!({"roots": roots.len(), "reached": order.len(), "unresolved_premises": unresolved}),
        "ranked_rows_by_nearest_delta_const": sorted(own_by_const),
        "ranked_rows_inclusive_by_delta_const": sorted(incl_by_const),
        "biggest_subtrees": big_rows,
        "unresolved_by": sorted(unresolved_by),
        "chains": chains,
        "inside_biggest": inside,
        "nat_rec_iota_inside_biggest": nat_rec_iota_inside,
        "unranked_total": unranked_total,
        "unranked_attributed_to_biggest": unranked_inside,
        "unranked_attributed_to_biggest_by_rule": unranked_inside_by,
        "ranks_monotone_in_row_order": monotone_ranks,
        "red_beta_total": beta_rows.len(),
        "red_beta_inside_biggest": beta_inside,
        "largest_roots": root_list,
    });
    std::fs::write(&a[3], serde_json::to_string_pretty(&out)?)?;
    Ok(())
}
