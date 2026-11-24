//! Reproducible synthetic recorder profile; see docs/reports/recorder-profile.md.
use std::{
    alloc::{GlobalAlloc, Layout, System},
    sync::atomic::{AtomicUsize, Ordering::Relaxed},
    time::Instant,
};
use vlean_trace::{
    emission::{metrics, Recording},
    env::{ConstInfo, ConstKind, Env, Hints},
    expr::{Store, E},
    tc::{Options, TypeChecker},
};
static LIVE: AtomicUsize = AtomicUsize::new(0);
static PEAK: AtomicUsize = AtomicUsize::new(0);
static ALLOCS: AtomicUsize = AtomicUsize::new(0);
struct Alloc;
unsafe impl GlobalAlloc for Alloc {
    unsafe fn alloc(&self, l: Layout) -> *mut u8 {
        let p = System.alloc(l);
        if !p.is_null() {
            ALLOCS.fetch_add(1, Relaxed);
            let n = LIVE.fetch_add(l.size(), Relaxed) + l.size();
            PEAK.fetch_max(n, Relaxed);
        }
        p
    }
    unsafe fn dealloc(&self, p: *mut u8, l: Layout) {
        LIVE.fetch_sub(l.size(), Relaxed);
        System.dealloc(p, l);
    }
    unsafe fn realloc(&self, p: *mut u8, l: Layout, n: usize) -> *mut u8 {
        let q = System.realloc(p, l, n);
        if !q.is_null() {
            ALLOCS.fetch_add(1, Relaxed);
            let live = if n >= l.size() {
                LIVE.fetch_add(n - l.size(), Relaxed) + n - l.size()
            } else {
                LIVE.fetch_sub(l.size() - n, Relaxed) - (l.size() - n)
            };
            PEAK.fetch_max(live, Relaxed);
        }
        q
    }
}
#[global_allocator]
static ALLOC: Alloc = Alloc;
fn make_env() -> Env {
    Env {
        store: Store::new(),
        consts: Default::default(),
        names: vec![],
        prims: Default::default(),
        quot_initialized: false,
        types_with_mdata: Default::default(),
    }
}
fn opts() -> Options {
    Options {
        unfold_theorems: false,
    }
}
fn start() -> (Instant, usize) {
    metrics::reset();
    let base = LIVE.load(Relaxed);
    PEAK.store(base, Relaxed);
    ALLOCS.store(0, Relaxed);
    (Instant::now(), base)
}
fn result(
    case: &str,
    size: usize,
    t: Instant,
    base: usize,
    env: &Env,
    r: &Recording,
) -> serde_json::Value {
    // Capture before JSON allocations. Requested heap bytes, not RSS/allocator overhead.
    let ns = t.elapsed().as_nanos();
    let peak = PEAK.load(Relaxed).saturating_sub(base);
    let retained = LIVE.load(Relaxed).saturating_sub(base);
    let allocs = ALLOCS.load(Relaxed);
    let rule_json_bytes: usize = r
        .rules()
        .iter()
        .map(|r| serde_json::to_vec(&r.instance).unwrap().len())
        .sum();
    let rule_scope_bytes: usize = r
        .rules()
        .iter()
        .map(|r| (r.scope.len() + r.source_scope.as_ref().map_or(0, Vec::len)) * size_of::<u32>())
        .sum();
    serde_json::json!({"rule_json_bytes":rule_json_bytes,"rule_scope_bytes":rule_scope_bytes,"case":case,"size":size,"ns":ns,"heap_peak_delta":peak,"heap_retained_delta":retained,"allocation_calls":allocs,"rows":r.rules().len(),"expression_arrays":r.expression_arrays().len(),"level_arrays":r.level_arrays().len(),"arena_nodes":env.store.len(),"arena_locals":env.store.lctx.len(),"metrics":metrics::snapshot()})
}
fn dag(n: usize) -> (Env, E, E) {
    let mut env = make_env();
    let mut e = env.store.bvar(0);
    for _ in 0..n {
        e = env.store.app(e, e);
    }
    let x = env.store.sort(0);
    (env, e, x)
}
fn binder(env: &mut Env, n: usize) -> E {
    binder_param(env, n, 10)
}
fn binder_param(env: &mut Env, n: usize, param: u32) -> E {
    let u = env.store.levels.param(param);
    let a = env.store.sort(u);
    let mut e = env.store.bvar(0);
    for _ in 0..n {
        e = env.store.lam(a, e);
    }
    e
}
fn main() {
    vlean_cert::schema::catalog(); // Exclude one-time schema parsing.
    let repeats = std::env::args()
        .nth(1)
        .map(|s| s.parse::<usize>().unwrap())
        .unwrap_or(3);
    for sample in 0..repeats {
        for n in [8, 16, 32, 64] {
            let (mut env, e, x) = dag(n);
            let (t, _) = start();
            let out = env.store.instantiate1(e, x);
            let baseline = t.elapsed().as_nanos();
            assert_eq!(env.store.lbr(out), 0);
            drop(env);
            let (mut env, e, x) = dag(n);
            let mut r = Recording::new();
            let (t, b2) = start();
            let out = r
                .instantiate(&mut TypeChecker::new(&mut env, opts()), e, &[x], 0)
                .unwrap();
            assert_eq!(env.store.lbr(out), 0);
            assert_eq!(r.rules().len(), n + 2);
            let mut v = result("shared_dag", n, t, b2, &env, &r);
            v["port_ns"] = serde_json::json!(baseline);
            v["sample"] = sample.into();
            println!("{v}");
        }
        for n in [8, 16, 32, 64] {
            let mut env = make_env();
            let e = binder(&mut env, n);
            let (t, _) = start();
            TypeChecker::new(&mut env, opts())
                .infer_type_core(e, false)
                .unwrap();
            let baseline = t.elapsed().as_nanos();
            drop(env);
            let mut env = make_env();
            let e = binder(&mut env, n);
            let (t, b) = start();
            let mut tc = TypeChecker::new_recording(&mut env, opts());
            tc.infer_type_core(e, false).unwrap();
            let r = tc.take_recording().unwrap();
            drop(tc);
            let mut v = result("nested_binders", n, t, b, &env, &r);
            v["port_ns"] = serde_json::json!(baseline);
            v["sample"] = sample.into();
            println!("{v}");
        }
        for distinct in [false, true] {
            for count in [1, 4, 16, 64] {
                let mut env = make_env();
                let mut declarations = Vec::new();
                for i in 0..count {
                    let param = if distinct { 10 + i as u32 } else { 10 };
                    let e = binder_param(&mut env, 8, param);
                    let u = env.store.levels.param(param);
                    let a = env.store.sort(u);
                    let mut ty = a;
                    for _ in 0..8 {
                        ty = env.store.pi(a, ty);
                    }
                    declarations.push(ConstInfo {
                        name: 100 + i as u32,
                        lparams: vec![param],
                        ty,
                        kind: ConstKind::Def {
                            value: e,
                            hints: Hints::Abbrev,
                        },
                    });
                }
                let input_nodes = env.store.len();
                let mut r = Recording::new();
                let (t, b) = start();
                for c in declarations {
                    r.admit_declaration(&mut env, c, 0, opts()).unwrap();
                }
                let mut v = result(
                    if distinct {
                        "admission_distinct_scopes"
                    } else {
                        "admission_shared"
                    },
                    count,
                    t,
                    b,
                    &env,
                    &r,
                );
                v["input_arena_nodes"] = input_nodes.into();
                v["sample"] = sample.into();
                println!("{v}");
            }
        }
        for n in [8, 16, 32, 64] {
            let mut env = make_env();
            let one = env.store.levels.one();
            let type_ = env.store.sort(one);
            let mut ty = type_;
            let mut r = Recording::new();
            // Each carried type reduces to Type, retaining the previous type-valued local.
            for level in 0..n {
                let x = env.store.mk_fvar(ty, None);
                r.register_fvar(&TypeChecker::new(&mut env, opts()), x, level as u64)
                    .unwrap();
                ty = env
                    .store
                    .mk(vlean_trace::expr::ExprNode::Let(type_, x, type_));
            }
            let (t, b) = start();
            for _ in 0..n {
                r.fvb(&TypeChecker::new(&mut env, opts()), ty).unwrap();
            }
            let mut v = result("carried_type_walks", n, t, b, &env, &r);
            v["sample"] = sample.into();
            println!("{v}");
        }
    }
}
