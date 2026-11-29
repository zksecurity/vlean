//! The standalone term model, fed the kernel's `Nat` block by hand, reproduces the addresses
//! pinned from the Lean export, and so the importer's and K's encoding.
use vlean_hash::term::{Block, Constructor, Expr, Inductive, Level, Recursor, RuleConstructor};
use vlean_hash::{name_anon, name_str, nat_address, nat_constructor_address, role};

fn app(f: Expr, a: Expr) -> Expr {
    Expr::App(Box::new(f), Box::new(a))
}
fn pi(a: Expr, b: Expr) -> Expr {
    Expr::Pi(Box::new(a), Box::new(b))
}
fn lam(a: Expr, b: Expr) -> Expr {
    Expr::Lam(Box::new(a), Box::new(b))
}
fn b(i: u64) -> Expr {
    Expr::BVar(i)
}

#[test]
fn term_model_reproduces_the_pinned_nat_block() {
    let nat = || Expr::Member(role::INDUCTIVE, 0, 0, vec![]);
    let zero = || Expr::Member(role::CONSTRUCTOR, 0, 0, vec![]);
    let succ = || Expr::Member(role::CONSTRUCTOR, 0, 1, vec![]);
    let rec = || Expr::Member(role::RECURSOR, 0, 0, vec![Level::Param(0)]);
    let motive_ty = || pi(nat(), Expr::Sort(Level::Param(0)));
    // In the context [motive]: motive Nat.zero.
    let zero_ty = || app(b(0), zero());
    // In the context [motive, zero]: (n : Nat) -> motive n -> motive (Nat.succ n).
    let succ_ty = || pi(nat(), pi(app(b(2), b(0)), app(b(3), app(succ(), b(1)))));
    let rec_ty = pi(
        motive_ty(),
        pi(zero_ty(), pi(succ_ty(), pi(nat(), app(b(3), b(0))))),
    );
    let zero_rule = lam(motive_ty(), lam(zero_ty(), lam(succ_ty(), b(1))));
    let call = app(app(app(app(rec(), b(3)), b(2)), b(1)), b(0));
    let succ_rule = lam(
        motive_ty(),
        lam(
            zero_ty(),
            lam(succ_ty(), lam(nat(), app(app(b(1), b(0)), call))),
        ),
    );
    let name = name_str(&name_anon(), "Nat").unwrap();
    let block = Block {
        u: 0,
        num_params: 0,
        types: vec![Inductive {
            name,
            ty: Expr::Sort(Level::Succ(Box::new(Level::Zero))),
            num_indices: 0,
            is_rec: true,
            ctors: vec![
                Constructor {
                    name: name_str(&name, "zero").unwrap(),
                    ty: nat(),
                    num_fields: 0,
                },
                Constructor {
                    name: name_str(&name, "succ").unwrap(),
                    ty: pi(nat(), nat()),
                    num_fields: 1,
                },
            ],
            rec: Recursor {
                name: name_str(&name, "rec").unwrap(),
                u: 1,
                ty: rec_ty,
                num_indices: 0,
                num_motives: 1,
                num_minors: 2,
                k: false,
                rules: vec![
                    (RuleConstructor::Member { i: 0, j: 0 }, 0, zero_rule),
                    (RuleConstructor::Member { i: 0, j: 1 }, 1, succ_rule),
                ],
            },
        }],
        auxiliary: vec![],
    };
    let members = block.members().unwrap();
    assert_eq!(members[0].address, nat_address());
    assert_eq!(members[1].address, nat_constructor_address(false));
    assert_eq!(members[2].address, nat_constructor_address(true));
}
