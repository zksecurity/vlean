//! Cut census: dependency DAG of a certificate's rule rows, dominator-based exclusive sizes,
//! boundary costs and a greedy multi-proof partition. See ../report.md.
use refcheck_trace::{check_with_rank_bits, trace, DEFAULT_RANK_BITS};
use rustc_hash::{FxHashMap, FxHashSet};
use serde_json::{json, Value};
use std::collections::BTreeMap;
use vlean_cert::schema::{catalog, FieldType};
use vlean_cert::{ArrayNode, Certificate, ExprNode, Field, Format, LevelNode, SlotKind, SlotRole};

const JUDG: [&str; 5] = ["Check", "Infer", "Red", "DefEq", "LvlLeq"];

fn family(rule: &str) -> &'static str {
    let p = |s: &str| rule.starts_with(s);
    if p("check-") || p("infer-") || p("proj-") {
        "typing"
    } else if p("red-") || p("nat-") || p("string-") {
        "reduction"
    } else if p("defeq-") || p("eta-") {
        "defeq"
    } else if p("leq-") || p("lvleqa-") || p("lz-") || p("lp-") {
        "level-judgment"
    } else if p("lsub-") || p("linst") || p("loffset") || p("lmax") || p("limax") || p("lget") {
        "level-structural"
    } else if p("inst-") {
        "Inst"
    } else if p("abs-") {
        "Abs"
    } else if p("spine-") {
        "Spine"
    } else if p("get-") {
        "Get"
    } else if p("apps-") || p("concat-") {
        "Apps/Concat"
    } else if rule == "digest" || rule == "ldigest" || rule == "ladigest" || rule == "bldigest" {
        "Digest"
    } else if p("adm-") || p("family-") || p("nested-") || p("ind-") || p("ctor-") || p("block-")
        || p("open-tele") || p("uniform-") || p("occurs-") || p("close-") || p("template-")
        || p("annotation-") || p("array-occurs") || p("contains-") || p("locals-after")
        || p("lparams-") || p("lam-prefix") || p("bvar-app") || p("pi-tail") || p("lam-tail")
        || p("reverse-") || p("scope-clear") || p("admission-span")
    {
        "admission/inductive"
    } else {
        "other-structural"
    }
}

struct StoreGraph {
    // node index space: exprs, levels, earrays, larrays, slots
    children: Vec<Vec<u32>>,
    is_fvar: Vec<bool>,
    kind: Vec<u8>, // 0 expr 1 level 2 earray 3 larray 4 slot
    expr: FxHashMap<u64, u32>,
    level: FxHashMap<u64, u32>,
    earr: FxHashMap<u64, u32>,
    larr: FxHashMap<u64, u32>,
    slot: FxHashMap<u64, u32>,
}

impl StoreGraph {
    fn new(c: &Certificate) -> Self {
        let st = &c.stores;
        let mut g = StoreGraph {
            children: vec![],
            is_fvar: vec![],
            kind: vec![],
            expr: Default::default(),
            level: Default::default(),
            earr: Default::default(),
            larr: Default::default(),
            slot: Default::default(),
        };
        let mut n = 0u32;
        let mut push = |map: &mut FxHashMap<u64, u32>, id: u64, k: u8, g_kind: &mut Vec<u8>| {
            map.insert(id, n);
            g_kind.push(k);
            n += 1;
        };
        let mut kinds = vec![];
        for r in &st.expressions.rows {
            push(&mut g.expr, r.id(st.expressions.providers).unwrap(), 0, &mut kinds)
        }
        for r in &st.levels.rows {
            push(&mut g.level, r.id(st.levels.providers).unwrap(), 1, &mut kinds)
        }
        for r in &st.expression_arrays.rows {
            push(&mut g.earr, r.id(st.expression_arrays.providers).unwrap(), 2, &mut kinds)
        }
        for r in &st.level_arrays.rows {
            push(&mut g.larr, r.id(st.level_arrays.providers).unwrap(), 3, &mut kinds)
        }
        for r in &c.slots.rows {
            push(&mut g.slot, r.id(c.slots.providers).unwrap(), 4, &mut kinds)
        }
        g.kind = kinds;
        g.children = vec![vec![]; n as usize];
        g.is_fvar = vec![false; n as usize];
        for r in &st.expressions.rows {
            let me = g.expr[&r.id(st.expressions.providers).unwrap()] as usize;
            let e = |id: &u64| g.expr[id];
            let ch: Vec<u32> = match &r.node.node {
                ExprNode::Fvar { ty, .. } => {
                    g.is_fvar[me] = true;
                    vec![e(ty)]
                }
                ExprNode::Sort { level } => vec![g.level[level]],
                ExprNode::Const { slot, levels } => vec![g.slot[slot], g.larr[levels]],
                ExprNode::App { function, argument } => vec![e(function), e(argument)],
                ExprNode::Lam { domain, body } | ExprNode::Pi { domain, body } => {
                    vec![e(domain), e(body)]
                }
                ExprNode::Let { ty, value, body } => vec![e(ty), e(value), e(body)],
                ExprNode::Proj { structure, target, .. } => vec![g.slot[structure], e(target)],
                _ => vec![],
            };
            g.children[me] = ch;
        }
        for r in &st.levels.rows {
            let me = g.level[&r.id(st.levels.providers).unwrap()] as usize;
            g.children[me] = match &r.node.node {
                LevelNode::Succ { level } => vec![g.level[level]],
                LevelNode::Max { left, right } | LevelNode::Imax { left, right } => {
                    vec![g.level[left], g.level[right]]
                }
                _ => vec![],
            };
        }
        for r in &st.expression_arrays.rows {
            let me = g.earr[&r.id(st.expression_arrays.providers).unwrap()] as usize;
            if let ArrayNode::Snoc { prefix, entry } = r.node.node {
                g.children[me] = vec![g.earr[&prefix], g.expr[&entry]];
            }
        }
        for r in &st.level_arrays.rows {
            let me = g.larr[&r.id(st.level_arrays.providers).unwrap()] as usize;
            if let ArrayNode::Snoc { prefix, entry } = r.node.node {
                g.children[me] = vec![g.larr[&prefix], g.level[&entry]];
            }
        }
        g
    }
    fn lookup(&self, t: FieldType, id: u64) -> Option<u32> {
        match t {
            FieldType::Expression => self.expr.get(&id).copied(),
            FieldType::Level => self.level.get(&id).copied(),
            FieldType::ExpressionArray => self.earr.get(&id).copied(),
            FieldType::LevelArray => self.larr.get(&id).copied(),
            FieldType::Slot => self.slot.get(&id).copied(),
            _ => None,
        }
    }
}

/// Stamp-based closure helper.
struct Closure {
    stamp: Vec<u32>,
    cur: u32,
    stack: Vec<u32>,
}
impl Closure {
    fn new(n: usize) -> Self {
        Closure { stamp: vec![0; n], cur: 0, stack: vec![] }
    }
    fn begin(&mut self) {
        self.cur += 1;
    }
    /// Add roots; returns (new nodes, new fvars)
    fn add(&mut self, g: &StoreGraph, roots: &[u32]) -> (u64, u64) {
        let (mut n, mut f) = (0, 0);
        for &r in roots {
            if self.stamp[r as usize] != self.cur {
                self.stamp[r as usize] = self.cur;
                self.stack.push(r);
            }
        }
        while let Some(v) = self.stack.pop() {
            n += 1;
            if g.is_fvar[v as usize] {
                f += 1;
            }
            for &c in &g.children[v as usize] {
                if self.stamp[c as usize] != self.cur {
                    self.stamp[c as usize] = self.cur;
                    self.stack.push(c);
                }
            }
        }
        (n, f)
    }
}

struct Dag {
    n: usize, // rule rows; node n = virtual root
    succ: Vec<Vec<u32>>,
    pred: Vec<Vec<u32>>,
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let (meta_path, files) = (&args[0], &args[1..]);
    let meta: Value = serde_json::from_str(&std::fs::read_to_string(meta_path).unwrap()).unwrap();
    let mut out = vec![];
    for file in files {
        let t0 = std::time::Instant::now();
        let cert = Certificate::read(std::fs::File::open(file).unwrap(), Format::Bincode, 4 << 30)
            .unwrap();
        let checked = check_with_rank_bits(&cert, DEFAULT_RANK_BITS);
        let ok = checked.is_ok();
        if let Err(e) = &checked {
            eprintln!("{file}: refcheck failed: {e}");
        }
        let edges = trace::take();
        let r = analyse(&cert, edges, &meta, file);
        let mut r = r;
        r["refcheck_ok"] = json!(ok);
        r["seconds"] = json!(t0.elapsed().as_secs_f64());
        eprintln!("{file}: done in {:.1}s", t0.elapsed().as_secs_f64());
        println!("{}", serde_json::to_string(&r).unwrap());
        out.push(r);
    }
}

struct Ctx<'a> {
    cert: &'a Certificate,
    g: StoreGraph,
    dag: Dag,
    row_stores: Vec<Vec<u32>>,   // store nodes mentioned in fields
    subjects: Vec<Vec<u32>>,     // store nodes in the conclusion
    is_judg: Vec<bool>,
    jkind: Vec<&'static str>,
    is_inst: Vec<bool>,
}

fn analyse(cert: &Certificate, edges: Vec<(i64, i64, bool)>, meta: &Value, file: &str) -> Value {
    let n = cert.rules.len();
    let cat = catalog();
    let g = StoreGraph::new(cert);
    // per-row stores and subjects
    let mut row_stores = Vec::with_capacity(n);
    let mut subjects = Vec::with_capacity(n);
    let mut is_judg = vec![false; n];
    let mut jkind = vec![""; n];
    let mut is_inst = vec![false; n];
    let mut fam: BTreeMap<&str, u64> = BTreeMap::new();
    for (i, row) in cert.rules.iter().enumerate() {
        *fam.entry(family(&row.rule)).or_default() += 1;
        let s = cat.rule(&row.rule).unwrap();
        let mut rs = vec![];
        for (name, t) in &s.fields {
            if let Some(Field::Integer(id)) = row.fields.get(name) {
                if let Some(x) = g.lookup(*t, *id) {
                    rs.push(x);
                }
            }
        }
        row_stores.push(rs);
        let rel = s.conclusion.split('(').next().unwrap_or("");
        if let Some(k) = JUDG.iter().find(|k| **k == rel) {
            is_judg[i] = true;
            jkind[i] = k;
        }
        is_inst[i] = rel == "Inst";
        let mut subj = vec![];
        for tok in s.conclusion.split(|c: char| "(),=".contains(c)) {
            let tok = tok.trim().trim_end_matches("+1");
            if let (Some(t), Some(Field::Integer(id))) = (s.fields.get(tok), row.fields.get(tok)) {
                if let Some(x) = g.lookup(*t, *id) {
                    subj.push(x);
                }
            }
        }
        subjects.push(subj);
    }
    // DAG
    let mut succ: Vec<Vec<u32>> = vec![vec![]; n + 1];
    let (mut missing, mut import_prov, mut boundary_need, mut self_loops) = (0u64, 0u64, 0u64, 0u64);
    let mut ranked_edges = 0u64;
    let mut struct_edges = 0u64;
    for (c, p, ranked) in edges {
        if c < 0 {
            boundary_need += 1;
            continue;
        }
        if p == i64::MIN {
            missing += 1;
            continue;
        }
        if p < 0 {
            import_prov += 1;
            continue;
        }
        if p == c {
            self_loops += 1;
            continue;
        }
        if ranked {
            ranked_edges += 1
        } else {
            struct_edges += 1
        }
        succ[c as usize].push(p as u32);
    }
    for s in succ.iter_mut() {
        s.sort_unstable();
        s.dedup();
    }
    let mut indeg = vec![0u32; n];
    for s in &succ[..n] {
        for &p in s {
            indeg[p as usize] += 1;
        }
    }
    let mut seen_rows: FxHashMap<String, u32> = FxHashMap::default();
    let mut dup_of = vec![false; n];
    for (i, row) in cert.rules.iter().enumerate() {
        let k = serde_json::to_string(row).unwrap();
        if seen_rows.contains_key(&k) { dup_of[i] = true; } else { seen_rows.insert(k, i as u32); }
    }
    drop(seen_rows);
    let orphan_dups = (0..n).filter(|&i| indeg[i] == 0 && dup_of[i]).count();
    let orphans_nonroot = (0..n).filter(|&i| indeg[i] == 0 && !cert.rules[i].rule.starts_with("adm-") && family(&cert.rules[i].rule) != "Digest").count();
    let roots: Vec<u32> = (0..n as u32).filter(|&i| indeg[i as usize] == 0).collect();
    let mut root_rules: BTreeMap<String, u64> = BTreeMap::new();
    for &r in &roots {
        *root_rules.entry(family(&cert.rules[r as usize].rule).to_string()).or_default() += 1;
    }
    succ[n] = roots.clone();
    let mut pred: Vec<Vec<u32>> = vec![vec![]; n + 1];
    for (v, s) in succ.iter().enumerate() {
        for &p in s {
            pred[p as usize].push(v as u32);
        }
    }
    let dag = Dag { n, succ, pred };
    let ctx = Ctx { cert, g, dag, row_stores, subjects, is_judg, jkind, is_inst };

    // topological order from root (Kahn on succ direction: node after all its preds)
    let topo = topo_order(&ctx.dag);
    assert_eq!(topo.len(), n + 1, "graph has a cycle or unreachable nodes");
    let idom = dominators(&ctx.dag, &topo);
    // dominator subtree sizes (rule rows)
    let mut sub = vec![1u64; n + 1];
    sub[n] = 0;
    for &v in topo.iter().rev() {
        if v as usize != n {
            let d = idom[v as usize] as usize;
            sub[d] += sub[v as usize];
        }
    }
    let mut dchildren: Vec<Vec<u32>> = vec![vec![]; n + 1];
    for &v in &topo {
        if v as usize != n {
            dchildren[idom[v as usize] as usize].push(v);
        }
    }
    let mut pre = vec![0u32; n + 1];
    {
        let mut k = 0u32;
        let mut st = vec![n as u32];
        while let Some(v) = st.pop() {
            pre[v as usize] = k;
            k += 1;
            for &c in dchildren[v as usize].iter().rev() { st.push(c); }
        }
    }
    // the declaration
    let (decl_kind, decl_slot) = cert
        .slots
        .rows
        .iter()
        .find(|r| matches!(r.node.role, SlotRole::Admitted { .. }))
        .map(|r| (r.node.kind.clone(), r.id(cert.slots.providers).unwrap()))
        .unwrap();
    let is_theorem = decl_kind == SlotKind::Theorem;
    let _ = decl_slot;
    // aux-lemma spine
    let spine = aux_spine(&ctx, is_theorem);

    // whole store closure
    let mut cl = Closure::new(ctx.g.children.len());
    cl.begin();
    for rs in &ctx.row_stores {
        cl.add(&ctx.g, rs);
    }
    let whole_store = cl.stamp.iter().filter(|&&s| s == cl.cur).count() as u64;
    let unsplit = n as u64 + whole_store;
    let store_rows = json!({
        "expressions": cert.stores.expressions.rows.len(),
        "levels": cert.stores.levels.rows.len(),
        "expression_arrays": cert.stores.expression_arrays.rows.len(),
        "level_arrays": cert.stores.level_arrays.rows.len(),
        "slots": cert.slots.rows.len(),
        "axiom_sets": cert.stores.axiom_sets.len(),
        "closure_of_rows": whole_store,
    });

    // candidates: top judgment rows by exclusive size
    let mut js: Vec<u32> = (0..n as u32).filter(|&v| ctx.is_judg[v as usize]).collect();
    js.sort_unstable_by_key(|&v| std::cmp::Reverse(sub[v as usize]));
    let mut cands = vec![];
    let mut seen: Vec<u32> = vec![0u32; n + 1];
    let mut stamp = 0u32;
    for &j in js.iter().take(60) {
        stamp += 1;
        let (cone, cone_store) = piece_of(&ctx, j, &|_| false, &mut seen, stamp, &mut cl);
        cl.begin();
        let (bnd, fv) = cl.add(&ctx.g, &ctx.subjects[j as usize]);
        cands.push(json!({
            "row": j, "rule": cert.rules[j as usize].rule, "kind": ctx.jkind[j as usize],
            "rank": cert.rules[j as usize].rank,
            "cone_rows": cone, "exclusive_rows": sub[j as usize], "cone_store": cone_store,
            "boundary_nodes": bnd, "fvars_in_support": fv, "closed": fv == 0,
            "aux_lemma": spine[j as usize],
        }));
    }
    // distribution of boundary/exclusive over all judgment rows with exclusive >= 1% of n
    let thr = (n as u64 / 100).max(1);
    let mut big = 0u64;
    let mut big_aux = 0u64;
    let mut ratios = vec![];
    for &j in &js {
        if sub[j as usize] < thr {
            break;
        }
        big += 1;
        big_aux += spine[j as usize] as u64;
        cl.begin();
        let (b, _) = cl.add(&ctx.g, &ctx.subjects[j as usize]);
        ratios.push(b as f64 / sub[j as usize] as f64);
    }
    ratios.sort_by(|a, b| a.partial_cmp(b).unwrap());
    let q = |p: f64| if ratios.is_empty() { 0.0 } else { ratios[((ratios.len() - 1) as f64 * p) as usize] };

    // partition search
    let modes: [(&str, Box<dyn Fn(u32) -> bool>); 2] = [
        ("aux_lemma", Box::new(|v: u32| spine[v as usize])),
        ("judgments", Box::new(|v: u32| ctx.is_judg[v as usize])),
    ];
    // absolute budgets in cost units, from CC_BUDGETS="b1,b2,..."; default: fractions of U
    let abs_budgets: Vec<u64> = std::env::var("CC_BUDGETS").ok().map(|v| v.split(',').map(|x| x.trim().parse().unwrap()).collect()).unwrap_or_default();
    let budget_list: Vec<(String, u64)> = if abs_budgets.is_empty() {
        [2u64, 4, 8].iter().map(|f| (format!("1/{f}"), unsplit / f)).collect()
    } else { abs_budgets.iter().map(|b| (format!("abs:{b}"), *b)).collect() };
    let min_budget = budget_list.iter().map(|b| b.1).min().unwrap();
    let mut parts = serde_json::Map::new();
    let mut lumps = serde_json::Map::new();
    for (mname, elig) in &modes {
        // irreducible lump: cut at every eligible node; exact piece per eligible node and root
        let mut worst = (0u64, n as u32, 0u64, 0u64, 0u64);
        let mut worst_rows = (0u64, n as u32);
        let mut costs_hist = [0u64; 4]; // pieces with cost > U/2, U/4, U/8, U/16
        for v in (0..=n as u32).filter(|&v| v as usize == n || elig(v)) {
            stamp += 1;
            let (rows, store, h, _) = piece_full(&ctx, v, &|x| elig(x), &mut seen, stamp, &mut cl);
            let cost = rows + store + 2 * h;
            for (k, f) in [2u64, 4, 8, 16].iter().enumerate() {
                if cost > unsplit / f { costs_hist[k] += 1; }
            }
            if cost > worst.0 { worst = (cost, v, rows, store, h); }
            if rows > worst_rows.0 { worst_rows = (rows, v); }
        }
        let comp_of = |root: u32, seen: &mut Vec<u32>, stamp: &mut u32| {
            *stamp += 1;
            let mut comp: BTreeMap<&str, u64> = BTreeMap::new();
            let mut stack = vec![root];
            seen[root as usize] = *stamp;
            while let Some(v) = stack.pop() {
                if (v as usize) < n { *comp.entry(family(&cert.rules[v as usize].rule)).or_default() += 1; }
                for &s in &ctx.dag.succ[v as usize] {
                    if seen[s as usize] != *stamp { seen[s as usize] = *stamp; if !elig(s) { stack.push(s); } }
                }
            }
            comp
        };
        let rname = |v: u32| if v as usize == n { "<declaration root>".to_string() } else { cert.rules[v as usize].rule.clone() };
        let c1 = comp_of(worst.1, &mut seen, &mut stamp);
        let c2 = comp_of(worst_rows.1, &mut seen, &mut stamp);
        let subj_nodes = |v: u32, cl: &mut Closure| if v as usize == n { 0 } else { cl.begin(); cl.add(&ctx.g, &ctx.subjects[v as usize]).0 };
        lumps.insert(mname.to_string(), json!({
            "eligible_cut_points": (0..n as u32).filter(|&v| elig(v)).count(),
            "max_cost_piece": {"root_row": worst.1, "root_rule": rname(worst.1), "kind": if (worst.1 as usize) < n {ctx.jkind[worst.1 as usize]} else {""},
                "cost": worst.0, "cost_share": worst.0 as f64 / unsplit as f64, "rows": worst.2, "store": worst.3, "hash_nodes": worst.4,
                "own_subject_nodes": subj_nodes(worst.1, &mut cl), "composition": c1},
            "max_rows_piece": {"root_row": worst_rows.1, "root_rule": rname(worst_rows.1), "rows": worst_rows.0,
                "row_share": worst_rows.0 as f64 / n as f64, "composition": c2},
            "pieces_over_U_2_4_8_16": costs_hist,
        }));
        let mut per_budget = serde_json::Map::new();
        let mut evals: Vec<(u64, u64, Value)> = vec![];
        let mut t = n as u64;
        let mut tries = 0;
        while t >= 16 && tries < 40 {
            tries += 1;
            let (_, cuts) = greedy(&ctx.dag, &topo, &dchildren, &|v| elig(v), t);
            let ev = evaluate(&ctx, &cuts, &mut seen, &mut stamp, &mut cl);
            let maxc = ev["max_piece_cost"].as_u64().unwrap();
            evals.push((t, maxc, ev));
            if maxc <= min_budget {
                break;
            }
            t = t * 4 / 5;
        }
        for (bname, budget) in budget_list.iter().cloned() {
            let pick = evals
                .iter()
                .filter(|e| e.1 <= budget)
                .min_by_key(|e| e.2["total_cost"].as_u64().unwrap())
                .or_else(|| evals.iter().min_by_key(|e| e.1))
                .unwrap();
            let mut best_pack: Option<(u64, Value)> = None;
            for e in evals.iter().filter(|e| e.1 <= budget) {
                let pcs: Vec<(u32, u64)> = serde_json::from_value(e.2["piece_costs"].clone()).unwrap();
                let pk = pack(&ctx, &pcs, &pre, budget, &mut seen, &mut stamp, &mut cl);
                let tc = pk["total_cost"].as_u64().unwrap();
                if best_pack.as_ref().is_none_or(|b| tc < b.0) { best_pack = Some((tc, json!({"threshold_rows": e.0, "pack": pk}))); }
            }
            let mut pick_ev = pick.2.clone();
            pick_ev.as_object_mut().unwrap().remove("piece_costs");
            per_budget.insert(bname, json!({
                "budget": budget, "achieved": pick.1 <= budget,
                "best": {"threshold_rows": pick.0, "eval": pick_ev},
                "packed": best_pack.map(|b| b.1),
            }));
        }
        per_budget.insert("min_max_piece_cost".into(), json!(evals.iter().map(|e| e.1).min()));
        parts.insert(mname.to_string(), Value::Object(per_budget));
    }
    let ex_hist: Vec<usize> = [2u64, 4, 8, 16, 32].iter().map(|f| js.iter().filter(|&&j| sub[j as usize] >= n as u64 / f).count()).collect();
    let aux_hist: Vec<usize> = [2u64, 4, 8, 16, 32].iter().map(|f| js.iter().filter(|&&j| spine[j as usize] && sub[j as usize] >= n as u64 / f).count()).collect();
    let m = meta.get(file.rsplit('/').next().unwrap().trim_end_matches(".bin"));
    json!({
        "file": file, "meta": m, "decl_kind": format!("{decl_kind:?}"),
        "rule_rows": n, "store_rows": store_rows, "unsplit_cost": unsplit,
        "families": fam,
        "edges": {"ranked": ranked_edges, "structural": struct_edges, "missing_provider": missing,
                  "import_provided": import_prov, "boundary_lookups": boundary_need, "self": self_loops},
        "dag_roots": roots.len(), "orphan_exact_duplicates": orphan_dups, "orphans_not_admission_or_digest": orphans_nonroot, "dag_root_families": root_rules,
        "judgment_rows": js.len(),
        "exclusive_hist": ex_hist, "aux_exclusive_hist": aux_hist, "aux_eligible_rows": spine.iter().filter(|&&b| b).count(),
        "top_candidates": cands,
        "big_judgments": {"threshold_rows": thr, "count": big, "aux_eligible": big_aux,
            "boundary_over_exclusive_p10_p50_p90": [q(0.1), q(0.5), q(0.9)]},
        "lumps": lumps, "partitions": parts,
    })
}

fn topo_order(d: &Dag) -> Vec<u32> {
    let mut indeg: Vec<u32> = d.pred.iter().map(|p| p.len() as u32).collect();
    let mut order = Vec::with_capacity(d.n + 1);
    let mut stack = vec![d.n as u32];
    while let Some(v) = stack.pop() {
        order.push(v);
        for &s in &d.succ[v as usize] {
            indeg[s as usize] -= 1;
            if indeg[s as usize] == 0 {
                stack.push(s);
            }
        }
    }
    order
}

fn dominators(d: &Dag, topo: &[u32]) -> Vec<u32> {
    const L: usize = 20;
    let m = d.n + 1;
    let mut up = vec![[0u32; L]; m];
    let mut depth = vec![0u32; m];
    let mut idom = vec![0u32; m];
    let root = d.n as u32;
    up[root as usize] = [root; L];
    idom[root as usize] = root;
    let lca = |up: &Vec<[u32; L]>, depth: &Vec<u32>, mut a: u32, mut b: u32| -> u32 {
        if depth[a as usize] < depth[b as usize] {
            std::mem::swap(&mut a, &mut b);
        }
        let mut diff = depth[a as usize] - depth[b as usize];
        let mut k = 0;
        while diff > 0 {
            if diff & 1 == 1 {
                a = up[a as usize][k];
            }
            diff >>= 1;
            k += 1;
        }
        if a == b {
            return a;
        }
        for k in (0..L).rev() {
            if up[a as usize][k] != up[b as usize][k] {
                a = up[a as usize][k];
                b = up[b as usize][k];
            }
        }
        up[a as usize][0]
    };
    for &v in &topo[1..] {
        let ps = &d.pred[v as usize];
        let mut x = ps[0];
        for &p in &ps[1..] {
            x = lca(&up, &depth, x, p);
        }
        idom[v as usize] = x;
        depth[v as usize] = depth[x as usize] + 1;
        let mut row = [0u32; L];
        row[0] = x;
        for k in 1..L {
            row[k] = up[row[k - 1] as usize][k - 1];
        }
        up[v as usize] = row;
    }
    idom
}

/// Greedy bottom-up packing on the dominator tree. threshold 0 = cut every eligible node.
fn greedy(
    d: &Dag,
    topo: &[u32],
    dch: &[Vec<u32>],
    elig: &dyn Fn(u32) -> bool,
    t: u64,
) -> (Vec<u64>, Vec<u32>) {
    let mut res = vec![0u64; d.n + 1];
    let mut cut = vec![false; d.n + 1];
    for &v in topo.iter().rev() {
        let mut r = if v as usize == d.n { 0 } else { 1 };
        let mut kids: Vec<(u64, u32)> = vec![];
        for &c in &dch[v as usize] {
            if t == 0 && elig(c) {
                cut[c as usize] = true;
                continue;
            }
            r += res[c as usize];
            if elig(c) {
                kids.push((res[c as usize], c));
            }
        }
        if t > 0 && r > t {
            kids.sort_unstable_by_key(|x| std::cmp::Reverse(x.0));
            for (s, c) in kids {
                if r <= t {
                    break;
                }
                cut[c as usize] = true;
                r -= s;
            }
        }
        res[v as usize] = r;
    }
    let cuts = (0..d.n as u32).filter(|&v| cut[v as usize]).collect();
    (res, cuts)
}

/// Rows reachable from `start` without entering a node with `stop` (other than start).
/// Returns (rule rows, store closure size incl. subjects of imported stops).
fn piece_of(
    ctx: &Ctx,
    start: u32,
    stop: &dyn Fn(u32) -> bool,
    seen: &mut [u32],
    stamp: u32,
    cl: &mut Closure,
) -> (u64, u64) {
    let (rows, store, _, _) = piece_full(ctx, start, stop, seen, stamp, cl);
    (rows, store)
}

/// Returns (rows, store, hash nodes, imports)
fn piece_full(
    ctx: &Ctx,
    start: u32,
    stop: &dyn Fn(u32) -> bool,
    seen: &mut [u32],
    stamp: u32,
    cl: &mut Closure,
) -> (u64, u64, u64, u64) {
    let n = ctx.dag.n;
    let mut stack = vec![start];
    seen[start as usize] = stamp;
    let mut rows = 0u64;
    let mut imports: Vec<u32> = vec![];
    cl.begin();
    let mut store = 0;
    while let Some(v) = stack.pop() {
        if v as usize != n {
            rows += 1;
            store += cl.add(&ctx.g, &ctx.row_stores[v as usize]).0;
        }
        for &s in &ctx.dag.succ[v as usize] {
            if seen[s as usize] == stamp {
                continue;
            }
            seen[s as usize] = stamp;
            if stop(s) {
                imports.push(s);
            } else {
                stack.push(s);
            }
        }
    }
    for &i in &imports {
        store += cl.add(&ctx.g, &ctx.subjects[i as usize]).0;
    }
    // hash nodes: union of closures of exported + imported subjects
    cl.begin();
    let mut h = 0;
    if start as usize != n {
        h += cl.add(&ctx.g, &ctx.subjects[start as usize]).0;
    }
    for &i in &imports {
        h += cl.add(&ctx.g, &ctx.subjects[i as usize]).0;
    }
    (rows, store, h, imports.len() as u64)
}

fn evaluate(ctx: &Ctx, cuts: &[u32], seen: &mut [u32], stamp: &mut u32, cl: &mut Closure) -> Value {
    let n = ctx.dag.n;
    let cutset: FxHashSet<u32> = cuts.iter().copied().collect();
    let stop = |v: u32| cutset.contains(&v);
    let (mut trows, mut tstore, mut thash) = (0u64, 0u64, 0u64);
    let mut maxc = 0u64;
    let mut maxp = json!(null);
    let mut open = 0u64;
    let mut used_cuts = 0u64;
    let mut kinds: BTreeMap<&str, u64> = BTreeMap::new();
    let mut piece_costs: Vec<(u32, u64)> = vec![];
    for &c in cuts.iter().chain(std::iter::once(&(n as u32))) {
        *stamp += 1;
        let (rows, store, h, imp) = piece_full(ctx, c, &stop, seen, *stamp, cl);
        let cost = rows + store + 2 * h;
        piece_costs.push((c, cost));
        trows += rows;
        tstore += store;
        thash += 2 * h;
        if (c as usize) < n {
            used_cuts += 1;
            *kinds.entry(if ctx.is_judg[c as usize] { ctx.jkind[c as usize] } else { "Inst" }).or_default() += 1;
            cl.begin();
            if cl.add(&ctx.g, &ctx.subjects[c as usize]).1 > 0 {
                open += 1;
            }
        }
        if cost > maxc {
            maxc = cost;
            maxp = json!({"root": c, "rows": rows, "store": store, "hash_nodes": h, "imports": imp});
        }
    }
    let total = trows + tstore + thash;
    json!({
        "pieces": cuts.len() + 1, "ghosts": used_cuts, "open_ghosts": open, "ghost_kinds": kinds,
        "max_piece_cost": maxc, "max_piece": maxp,
        "total_rows": trows, "total_store": tstore, "total_hash_cost": thash, "total_cost": total,
        "piece_costs": piece_costs,
    })
}

/// Check/Infer rows whose subject is the theorem's value or a sub-term of it opened with the
/// rule's own fresh variables (direct child, or opened binder body via field b_prime).
fn aux_spine(ctx: &Ctx, is_theorem: bool) -> Vec<bool> {
    let n = ctx.dag.n;
    let mut spine = vec![false; n];
    if !is_theorem {
        return spine;
    }
    let cert = ctx.cert;
    let expr_of = |row: usize, name: &str| -> Option<u64> {
        match cert.rules[row].fields.get(name) {
            Some(Field::Integer(x)) => Some(*x),
            _ => None,
        }
    };
    let subj = |row: usize| expr_of(row, "e");
    let mut stack = vec![];
    for (i, row) in cert.rules.iter().enumerate() {
        if row.rule == "adm-thm" {
            let v = expr_of(i, "v").unwrap();
            for &p in &ctx.dag.succ[i] {
                let p = p as usize;
                if matches!(ctx.jkind[p], "Check" | "Infer") && subj(p) == Some(v) && !spine[p] {
                    spine[p] = true;
                    stack.push(p);
                }
            }
        }
    }
    let exprs: FxHashMap<u64, &ExprNode> = cert
        .stores
        .expressions
        .rows
        .iter()
        .map(|r| (r.id(cert.stores.expressions.providers).unwrap(), &r.node.node))
        .collect();
    while let Some(r) = stack.pop() {
        let Some(e) = subj(r) else { continue };
        let mut ok: Vec<u64> = match exprs.get(&e) {
            Some(ExprNode::App { function, argument }) => vec![*function, *argument],
            Some(ExprNode::Lam { domain, .. }) | Some(ExprNode::Pi { domain, .. }) => vec![*domain],
            Some(ExprNode::Let { ty, value, .. }) => vec![*ty, *value],
            Some(ExprNode::Proj { target, .. }) => vec![*target],
            _ => vec![],
        };
        ok.push(e); // infer-check and similar same-subject steps
        let rule = cert.rules[r].rule.as_str();
        if matches!(rule, "check-lam" | "check-pi" | "infer-lam" | "infer-pi") {
            if let Some(b) = expr_of(r, "b_prime") {
                ok.push(b);
            }
        }
        for &p in &ctx.dag.succ[r] {
            let p = p as usize;
            if matches!(ctx.jkind[p], "Check" | "Infer") && !spine[p] {
                if let Some(s) = subj(p) {
                    if ok.contains(&s) {
                        spine[p] = true;
                        stack.push(p);
                    }
                }
            }
        }
    }
    spine
}

/// Pack pieces (in dominator pre-order) into proofs whose summed piece cost stays within budget;
/// then cost each proof exactly (union of rows and stores; hash only cross-proof boundaries).
fn pack(ctx: &Ctx, pieces: &[(u32, u64)], pre: &[u32], budget: u64, seen: &mut [u32], stamp: &mut u32, cl: &mut Closure) -> Value {
    let n = ctx.dag.n;
    let mut order: Vec<(u32, u64)> = pieces.to_vec();
    order.sort_unstable_by_key(|p| pre[p.0 as usize]);
    let mut bins: Vec<Vec<u32>> = vec![];
    let mut cur: Vec<u32> = vec![];
    let mut acc = 0u64;
    for (r, c) in order {
        if !cur.is_empty() && acc + c > budget {
            bins.push(std::mem::take(&mut cur));
            acc = 0;
        }
        cur.push(r);
        acc += c;
    }
    if !cur.is_empty() { bins.push(cur); }
    let cutset: FxHashSet<u32> = pieces.iter().map(|p| p.0).filter(|&v| (v as usize) < n).collect();
    let mut bin_of: FxHashMap<u32, usize> = FxHashMap::default();
    for (i, b) in bins.iter().enumerate() { for &r in b { bin_of.insert(r, i); } }
    // which cut roots are consumed from another bin (must be exported)
    let (mut total, mut maxc, mut thash, mut trows, mut tstore) = (0u64, 0u64, 0u64, 0u64, 0u64);
    let mut exported_ghosts = 0u64;
    let mut pass1: Vec<(u64, u64, Vec<u32>)> = vec![];
    let mut imported: FxHashSet<u32> = FxHashSet::default();
    for (bi, b) in bins.iter().enumerate() {
        *stamp += 1;
        let st = *stamp;
        let mut stack: Vec<u32> = vec![];
        for &r in b { seen[r as usize] = st; stack.push(r); }
        let mut imports: Vec<u32> = vec![];
        let mut rows = 0u64;
        cl.begin();
        let mut store = 0u64;
        while let Some(v) = stack.pop() {
            if (v as usize) != n { rows += 1; store += cl.add(&ctx.g, &ctx.row_stores[v as usize]).0; }
            for &s in &ctx.dag.succ[v as usize] {
                if seen[s as usize] == st { continue; }
                seen[s as usize] = st;
                if cutset.contains(&s) && bin_of.get(&s) != Some(&bi) { imports.push(s); } else { stack.push(s); }
            }
        }
        for &i in &imports { store += cl.add(&ctx.g, &ctx.subjects[i as usize]).0; imported.insert(i); }
        pass1.push((rows, store, imports));
    }
    let mut open_exports = 0u64;
    for (bi, b) in bins.iter().enumerate() {
        let (rows, store, imports) = &pass1[bi];
        cl.begin();
        let mut h = 0u64;
        for &i in imports { h += cl.add(&ctx.g, &ctx.subjects[i as usize]).0; }
        for &r in b {
            if imported.contains(&r) {
                exported_ghosts += 1;
                let mut one = Closure { stamp: vec![], cur: 0, stack: vec![] };
                let _ = &mut one;
                let (x, _) = cl.add(&ctx.g, &ctx.subjects[r as usize]);
                h += x;
            }
        }
        let cost = rows + store + 2 * h;
        total += cost; thash += 2 * h; trows += rows; tstore += store;
        maxc = maxc.max(cost);
    }
    // open exported ghosts
    for &r in &imported {
        cl.begin();
        if cl.add(&ctx.g, &ctx.subjects[r as usize]).1 > 0 { open_exports += 1; }
    }
    json!({"proofs": bins.len(), "max_proof_cost": maxc, "total_cost": total, "total_hash_cost": thash,
           "total_rows": trows, "total_store": tstore, "ghosts": exported_ghosts, "open_ghosts": open_exports})
}
