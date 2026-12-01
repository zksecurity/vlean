//! The soundness principle of simplifying universe instantiation (`docs/rules.md` section
//! 3.10), on the rows the tracer emits: for random levels over three universe parameters,
//! instantiated with random levels over two others, every `LOffset`, `LMaxS` and `LIMaxS` row
//! the recorder emits is a semantic identity, and the instantiated level is equivalent to the
//! unsimplified substitution, under every assignment in a small range. Plain Rust, no proof
//! system; the tracer itself checks that its result is the port's `instantiate_lparams`.

use vlean_cert::Field;
use vlean_trace::{
    emission::Recording,
    env,
    expr::ExprNode,
    level::{LevelNode, Levels, L},
    tc::{Options, TypeChecker},
};

/// Source parameters (export name indices) and the target parameters of the instantiation.
const SOURCE: [u32; 3] = [10, 11, 12];
const TARGET: [u32; 2] = [20, 21];
const RANGE: u64 = 4;

struct Random(u64);

impl Random {
    fn next(&mut self, bound: u64) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0 % bound
    }

    fn level(&mut self, levels: &mut Levels, params: &[u32], depth: u32) -> L {
        let leaf = depth == 0 || self.next(3) == 0;
        match if leaf { self.next(2) } else { 2 + self.next(3) } {
            0 => 0,
            1 => levels.param(params[self.next(params.len() as u64) as usize]),
            2 => {
                let a = self.level(levels, params, depth - 1);
                levels.succ(a)
            }
            kind => {
                let a = self.level(levels, params, depth - 1);
                let b = self.level(levels, params, depth - 1);
                levels.mk(if kind == 3 {
                    LevelNode::Max(a, b)
                } else {
                    LevelNode::IMax(a, b)
                })
            }
        }
    }
}

fn eval(levels: &Levels, l: L, env: &dyn Fn(u32) -> u64) -> u64 {
    match levels.node(l) {
        LevelNode::Zero => 0,
        LevelNode::Param(n) => env(n),
        LevelNode::Succ(a) => eval(levels, a, env) + 1,
        LevelNode::Max(a, b) => eval(levels, a, env).max(eval(levels, b, env)),
        LevelNode::IMax(a, b) => match eval(levels, b, env) {
            0 => 0,
            r => eval(levels, a, env).max(r),
        },
    }
}

fn assignments() -> impl Iterator<Item = [u64; 2]> {
    (0..RANGE).flat_map(|x| (0..RANGE).map(move |y| [x, y]))
}

fn target(values: [u64; 2]) -> impl Fn(u32) -> u64 {
    move |n| {
        values[TARGET
            .iter()
            .position(|&p| p == n)
            .expect("target parameter")]
    }
}

#[test]
fn emitted_simplifications_are_semantic_identities() {
    let mut env = env::Env::default();
    let mut tc = TypeChecker::new(
        &mut env,
        Options {
            unfold_theorems: false,
        },
    );
    let mut random = Random(0x9e37_79b9_7f4a_7c15);
    let mut simplified = 0;
    let mut seen = std::collections::BTreeSet::new();
    for _ in 0..3000 {
        let levels = &mut tc.env.store.levels;
        let l = random.level(levels, &SOURCE, 4);
        let us: Vec<L> = SOURCE
            .iter()
            .map(|_| random.level(levels, &TARGET, 2))
            .collect();
        let e = tc.env.store.sort(l);
        let mut recording = Recording::new();
        recording.set_scope(TARGET.to_vec());
        let out = recording
            .instantiate_lparams_simplifying(&mut tc, e, &SOURCE, &us)
            .unwrap();
        let ExprNode::Sort(l_prime) = tc.env.store.node(out) else {
            panic!("instantiated sort is not a sort");
        };
        let levels = &tc.env.store.levels;
        // The result is the unsimplified substitution, semantically.
        for values in assignments() {
            let target = target(values);
            let source = |n: u32| {
                let i = SOURCE
                    .iter()
                    .position(|&p| p == n)
                    .expect("source parameter");
                eval(levels, us[i], &target)
            };
            assert_eq!(eval(levels, l_prime, &target), eval(levels, l, &source));
        }
        // Every emitted combination and offset row is a semantic identity.
        for recorded in recording.rules() {
            let row = &recorded.instance;
            let n = |key: &str| match row.fields.get(key) {
                Some(&Field::Integer(id)) => id as L,
                _ => panic!("{} lacks {key}", row.rule),
            };
            let (a, b, result, imax) = match row.rule.as_str() {
                "loffset-base" => continue,
                "loffset-succ" => {
                    let (l, base, k) = (n("l"), n("base"), n("k") as u64 + 1);
                    for values in assignments() {
                        let target = target(values);
                        assert_eq!(
                            eval(levels, l, &target),
                            eval(levels, base, &target) + k,
                            "{row:?}"
                        );
                    }
                    continue;
                }
                "lmax-same" => (n("a"), n("a"), n("a"), false),
                "limax-same" => (n("a"), n("a"), n("a"), true),
                "lmax-zero-l" | "lmax-absorb-r" => (n("a"), n("b"), n("b"), false),
                "lmax-zero-r" | "lmax-absorb-l" => (n("a"), n("b"), n("a"), false),
                "lmax-explicit" | "lmax-offset" | "lmax-plain" => (n("a"), n("b"), n("out"), false),
                "limax-zero-r" | "limax-zero-l" | "limax-one-l" => (n("a"), n("b"), n("b"), true),
                "limax-pos" | "limax-plain" => (n("a"), n("b"), n("out"), true),
                rule => {
                    assert!(
                        rule.starts_with("linsts-")
                            || rule.starts_with("linstls-")
                            || rule.starts_with("linstas-")
                            || rule.starts_with("lget-")
                            || rule.starts_with("llt-"),
                        "unexpected row {rule}"
                    );
                    continue;
                }
            };
            if !row.rule.ends_with("-plain") {
                simplified += 1;
            }
            seen.insert(row.rule.clone());
            for values in assignments() {
                let target = target(values);
                let (x, y) = (eval(levels, a, &target), eval(levels, b, &target));
                let expected = if imax && y == 0 { 0 } else { x.max(y) };
                assert_eq!(eval(levels, result, &target), expected, "{row:?}");
            }
        }
    }
    assert!(simplified > 1000, "only {simplified} simplifying rows");
    // Every branch of `mk_max` and `mk_imax` was taken.
    assert_eq!(seen.len(), 14, "{seen:?}");
}
