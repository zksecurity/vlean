//! One test per result and failure branch of the level functions, and the randomized soundness
//! test of `leq`/`isEquiv` against a brute-force evaluator.

use vlean_conleche::level::*;

fn z() -> Level {
    Level::Zero
}

fn p(n: u64) -> Level {
    param(n)
}

fn s(l: Level) -> Level {
    succ(l)
}

fn one() -> Level {
    s(z())
}

#[test]
fn subst_replaces_listed_parameters_only() {
    let l = imax(max(p(0), s(p(1))), z());
    assert_eq!(subst(&[1], &[z()], &l), imax(max(p(0), s(z())), z()));
    assert_eq!(subst(&[2], &[z()], &l), l);
    // The first listed name wins; a name without a value is kept.
    assert_eq!(subst_go(&[0, 0], &[one(), z()], 0), one());
    assert_eq!(subst_go(&[3, 0], &[one()], 0), p(0));
}

#[test]
fn all_params_defined_branches() {
    assert!(all_params_defined(&[], &z()));
    assert!(all_params_defined(&[0], &s(p(0))));
    assert!(!all_params_defined(&[0], &max(p(0), p(1))));
    assert!(!all_params_defined(&[1], &imax(p(0), p(1))));
    assert!(all_params_defined(&[1, 0], &imax(p(0), p(1))));
}

#[test]
fn is_never_zero_branches() {
    assert!(!is_never_zero(&z()));
    assert!(!is_never_zero(&p(0)));
    assert!(is_never_zero(&s(p(0))));
    assert!(is_never_zero(&max(p(0), one())));
    assert!(is_never_zero(&max(one(), p(0))));
    assert!(!is_never_zero(&max(p(0), p(1))));
    assert!(is_never_zero(&imax(p(0), one())));
    assert!(!is_never_zero(&imax(one(), p(0))));
}

#[test]
fn combining_branches() {
    assert_eq!(combining(z(), p(0)), p(0));
    assert_eq!(combining(p(0), z()), p(0));
    assert_eq!(combining(s(p(0)), s(s(p(1)))), s(max(p(0), s(p(1)))));
    assert_eq!(combining(p(0), s(p(1))), max(p(0), s(p(1))));
    // `zero` on both sides takes the first case.
    assert_eq!(combining(z(), z()), z());
}

#[test]
fn simplify_branches() {
    assert_eq!(simplify(&z()), z());
    assert_eq!(simplify(&p(3)), p(3));
    assert_eq!(simplify(&s(max(z(), p(0)))), s(p(0)));
    assert_eq!(simplify(&max(s(p(0)), s(p(1)))), s(max(p(0), p(1))));
    // imax with a left side of 0 or 1 is its right side.
    assert_eq!(simplify(&imax(z(), p(1))), p(1));
    assert_eq!(simplify(&imax(max(z(), one()), p(1))), p(1));
    // Otherwise: a zero right side, a successor right side, and the rest.
    assert_eq!(simplify(&imax(p(0), max(z(), z()))), z());
    assert_eq!(simplify(&imax(s(p(0)), s(p(1)))), s(max(p(0), p(1))));
    assert_eq!(simplify(&imax(p(0), p(1))), imax(p(0), p(1)));
}

#[test]
fn leq_core_fuel_and_zero_shortcuts() {
    assert_eq!(leq_core(0, &z(), &z(), 0), None);
    assert_eq!(leq_core(1, &z(), &p(0), 0), Some(true));
    assert_eq!(leq_core(1, &p(0), &z(), -1), Some(false));
}

#[test]
fn rest_parameter_and_zero_cases() {
    assert_eq!(rest(5, &p(0), &p(0), 0), Some(true));
    assert_eq!(rest(5, &p(0), &p(0), -1), Some(false));
    assert_eq!(rest(5, &p(0), &p(1), 3), Some(false));
    assert_eq!(rest(5, &p(0), &z(), 7), Some(false));
    assert_eq!(rest(5, &z(), &p(0), 0), Some(true));
    assert_eq!(rest(5, &z(), &p(0), -1), Some(false));
}

#[test]
fn rest_successor_cases() {
    // succ p ≤ p fails, succ p ≤ succ p holds; the left successor is taken first.
    assert_eq!(rest(5, &s(p(0)), &p(0), 0), Some(false));
    assert_eq!(rest(5, &s(p(0)), &s(p(0)), 0), Some(true));
    assert_eq!(rest(5, &p(0), &s(p(0)), 0), Some(true));
    // The successor steps consume fuel.
    assert_eq!(rest(1, &s(s(p(0))), &p(0), 5), None);
}

#[test]
fn rest_max_cases() {
    assert_eq!(rest(5, &max(p(0), p(1)), &max(p(1), p(0)), 0), Some(true));
    assert_eq!(rest(5, &max(p(0), p(1)), &p(0), 0), Some(false));
    assert_eq!(rest(5, &max(p(1), p(0)), &p(0), 0), Some(false));
    // A parameter or zero against a max tries the left side, then the right side.
    assert_eq!(rest(5, &p(1), &max(p(0), p(1)), 0), Some(true));
    assert_eq!(rest(5, &p(2), &max(p(0), p(1)), 0), Some(false));
    assert_eq!(rest(5, &z(), &max(p(0), p(1)), -1), Some(false));
    assert_eq!(rest(5, &z(), &max(s(p(0)), p(1)), -1), Some(true));
    // `none` from the first comparison propagates.
    assert_eq!(rest(1, &max(s(p(0)), p(1)), &p(0), 0), None);
    assert_eq!(rest(1, &p(0), &max(s(s(p(1))), p(0)), -2), None);
}

#[test]
fn rest_imax_cases() {
    let l = imax(p(0), max(p(1), p(2)));
    assert_eq!(rest(5, &l, &l, 0), Some(true));
    // Not reachable on simplified input: no rule applies.
    assert_eq!(rest(5, &imax(p(0), z()), &p(1), 0), None);
    assert_eq!(imax_rules(5, &p(1), &imax(p(0), z()), 0), None);
}

#[test]
fn imax_rules_by_cases_on_a_parameter() {
    // imax p q ≤ q: at q = 0 both sides are 0; at q = q'+1 it is max p (q'+1) ≤ q'+1.
    assert_eq!(imax_rules(10, &imax(p(0), p(1)), &p(1), 0), Some(false));
    assert_eq!(imax_rules(10, &imax(p(1), p(1)), &p(1), 0), Some(true));
    // The parameter on the right: q+1 ≤ imax p q fails at q = 0, 0 ≤ imax p q holds.
    assert_eq!(imax_rules(10, &s(p(1)), &imax(p(0), p(1)), 0), Some(false));
    assert_eq!(imax_rules(10, &z(), &imax(p(0), p(1)), 0), Some(true));
}

#[test]
fn imax_rules_distribute_on_the_left() {
    // imax a (imax x y) becomes max (imax a y) (imax x y).
    let l = imax(p(0), imax(p(1), max(p(2), p(0))));
    assert_eq!(
        imax_rules(40, &l, &max(p(0), max(p(1), p(2))), 0),
        Some(true)
    );
    assert_eq!(imax_rules(40, &l, &p(2), 0), Some(false));
    // imax a (max x y) becomes the simplified max (imax a x) (imax a y).
    let l = imax(p(0), max(p(1), p(2)));
    assert_eq!(
        imax_rules(40, &l, &max(p(0), max(p(1), p(2))), 0),
        Some(true)
    );
    assert_eq!(imax_rules(40, &l, &p(1), 0), Some(false));
}

#[test]
fn imax_rules_distribute_on_the_right() {
    let r = imax(p(0), imax(p(1), max(p(2), p(0))));
    assert_eq!(imax_rules(40, &max(p(2), p(0)), &r, 0), Some(true));
    assert_eq!(imax_rules(40, &s(z()), &r, 0), Some(false));
    let r = imax(p(0), max(p(1), p(2)));
    assert_eq!(imax_rules(40, &max(p(1), p(2)), &r, 0), Some(true));
    assert_eq!(imax_rules(40, &p(0), &r, 0), Some(false));
}

#[test]
fn by_cases_branches() {
    // At p = 0 the comparison fails: the second split is not tried.
    assert_eq!(by_cases(10, 0, &s(z()), &imax(z(), p(0)), 0), Some(false));
    // Both splits hold.
    assert_eq!(
        by_cases(10, 0, &imax(p(1), p(0)), &max(p(1), p(0)), 0),
        Some(true)
    );
    // The zero split holds, the successor split fails.
    assert_eq!(by_cases(10, 0, &imax(s(p(1)), p(0)), &p(0), 0), Some(false));
    // `none` from the zero split propagates.
    assert_eq!(by_cases(1, 0, &s(s(imax(p(1), p(0)))), &s(p(1)), 0), None);
}

#[test]
fn leq_and_its_fuel_limit() {
    assert_eq!(leq(&p(0), &max(p(1), p(0))), Some(true));
    assert_eq!(leq(&max(p(1), p(0)), &p(0)), Some(false));
    // Running out of fuel is `none`, one successor short of it is a verdict.
    let deep = |n: usize| (0..n).fold(p(0), |l, _| s(l));
    let run = move || (leq(&deep(10000), &p(0)), leq(&deep(9999), &p(0)));
    let (exhausted, decided) = std::thread::Builder::new()
        .stack_size(1 << 30)
        .spawn(run)
        .unwrap()
        .join()
        .unwrap();
    assert_eq!(exhausted, None);
    assert_eq!(decided, Some(false));
}

#[test]
fn is_equiv_branches() {
    assert_eq!(is_equiv(&imax(p(0), p(1)), &imax(p(0), p(1))), Some(true));
    assert_eq!(is_equiv(&max(z(), p(0)), &p(0)), Some(true));
    // Neither fast path: the two `leq`s decide.
    assert_eq!(is_equiv(&max(p(0), p(1)), &max(p(1), p(0))), Some(true));
    assert_eq!(is_equiv(&max(p(0), p(1)), &p(0)), Some(false));
    assert_eq!(is_equiv(&p(0), &max(p(0), p(1))), Some(false));
}

#[test]
fn is_equiv_list_branches() {
    assert_eq!(is_equiv_list(&[], &[]), Some(true));
    assert_eq!(
        is_equiv_list(&[max(z(), p(0)), p(1)], &[p(0), p(1)]),
        Some(true)
    );
    assert_eq!(is_equiv_list(&[p(0), p(1)], &[p(1), p(1)]), Some(false));
    assert_eq!(is_equiv_list(&[p(0)], &[p(0), p(1)]), Some(false));
    assert_eq!(is_equiv_list(&[p(0), p(1)], &[p(0)]), Some(false));
    // A non-true head stops the walk before a length mismatch.
    assert_eq!(is_equiv_list(&[p(0), p(1)], &[p(1)]), Some(false));
}

#[test]
fn name_nodup_branches() {
    assert!(name_nodup(&[]));
    assert!(name_nodup(&[0, 1, 2]));
    assert!(!name_nodup(&[0, 1, 0]));
}

/// A small deterministic generator, so that a failure reproduces.
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }

    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }

    fn level(&mut self, depth: u32) -> Level {
        let pick = if depth == 0 {
            self.below(2)
        } else {
            self.below(6)
        };
        match pick {
            0 => Level::Zero,
            1 => param(self.below(3)),
            2 => succ(self.level(depth - 1)),
            3 => max(self.level(depth - 1), self.level(depth - 1)),
            _ => imax(self.level(depth - 1), self.level(depth - 1)),
        }
    }
}

fn assignments() -> impl Iterator<Item = [u64; 3]> {
    (0..6u64).flat_map(|a| (0..6u64).flat_map(move |b| (0..6u64).map(move |c| [a, b, c])))
}

fn holds_everywhere(l: &Level, r: &Level) -> bool {
    assignments().all(|phi| eval(&|n| phi[n as usize], l) <= eval(&|n| phi[n as usize], r))
}

/// `leq` and `isEquiv` against evaluation at every assignment of three parameters to `0..6`.
/// The generated levels have at most four successors on a path, so a counterexample to `l ≤ r`
/// exists among these assignments whenever one exists at all.
#[test]
fn leq_and_is_equiv_are_sound_against_evaluation() {
    let mut rng = Rng(0x9e37_79b9_7f4a_7c15);
    let mut verdicts = [0usize; 3];
    for _ in 0..4000 {
        let l = rng.level(4);
        let r = rng.level(4);
        let le = holds_everywhere(&l, &r);
        let ge = holds_everywhere(&r, &l);
        match leq(&l, &r) {
            Some(v) => {
                assert_eq!(v, le, "leq {l:?} {r:?}");
                verdicts[v as usize] += 1;
            }
            None => verdicts[2] += 1,
        }
        if let Some(v) = is_equiv(&l, &r) {
            assert_eq!(v, le && ge, "isEquiv {l:?} {r:?}");
        }
    }
    // Both verdicts occur, and the procedure decides every generated pair.
    assert!(verdicts[0] > 100 && verdicts[1] > 100, "{verdicts:?}");
    assert_eq!(verdicts[2], 0);
}
