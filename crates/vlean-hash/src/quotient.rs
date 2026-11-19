//! Fixed types installed by Lean v4.36.0's kernel/quot.cpp.
//! Binder references below are de Bruijn indices. Universe parameters are positional.
use super::*;
use std::sync::OnceLock;

pub struct Member {
    pub universes: u64,
    pub ty: Digest,
    pub name: Digest,
    pub hashes: AddrInfo,
}

pub struct Package {
    pub eq: Digest,
    pub eq_ty: Digest,
    pub members: [Member; 4],
}

pub fn package() -> &'static Package {
    static PACKAGE: OnceLock<Package> = OnceLock::new();
    PACKAGE.get_or_init(build)
}

fn build() -> Package {
    let b = |i| expr_bvar(i).unwrap();
    let pi = |domain, body| expr_pi(&domain, &body);
    let app = |f, x| expr_app(&f, &x);
    let u = level_param(0).unwrap();
    let v = level_param(1).unwrap();
    let us = level_list(&[u]).unwrap();
    let sort_u = expr_sort(&u);
    let prop = expr_sort(&level_zero());

    let eq_name = name_str(&name_anon(), "Eq").unwrap();
    let eq_ty = pi(sort_u, pi(b(0), pi(b(1), prop)));
    let eq_self = expr_self(0, &us).unwrap();
    let refl_ty = pi(sort_u, pi(b(0), app(app(app(eq_self, b(1)), b(0)), b(0))));
    let spec = IndSpec {
        name: eq_name,
        ty: eq_ty,
        ctors: vec![(name_str(&eq_name, "refl").unwrap(), refl_ty)],
    };
    let block = block_address(1, 2, &[spec]).unwrap();
    let eq = member_address(&block, role::INDUCTIVE, 0, 0).unwrap();
    let package = quot_package(&eq);
    let address = |i| hash_tagged(tag::ADDR_QUOT, &[i], &[package]).unwrap();

    let quot = expr_const(&address(quot_kind::QUOT), &us);
    let mk = expr_const(&address(quot_kind::MK), &us);
    let quot_r = |alpha, relation| app(app(quot, b(alpha)), b(relation));
    let relation = pi(b(0), pi(b(1), prop));
    let bind = |body| pi(sort_u, pi(relation, body));
    let eq_v = expr_const(&eq, &level_list(&[v]).unwrap());
    // Inside the respectfulness proof: h, b, a, f, β, r, α.
    let respects = pi(
        b(3),
        pi(
            b(4),
            pi(
                app(app(b(4), b(1)), b(0)),
                app(app(app(eq_v, b(4)), app(b(3), b(2))), app(b(3), b(1))),
            ),
        ),
    );
    let quotient_name = name_str(&name_anon(), "Quot").unwrap();
    let data = [
        (1, bind(sort_u), quotient_name),
        (
            1,
            bind(pi(b(1), quot_r(2, 1))),
            name_str(&quotient_name, "mk").unwrap(),
        ),
        (
            2,
            bind(pi(
                expr_sort(&v),
                pi(pi(b(2), b(1)), pi(respects, pi(quot_r(4, 3), b(3)))),
            )),
            name_str(&quotient_name, "lift").unwrap(),
        ),
        (
            1,
            bind(pi(
                pi(quot_r(1, 0), prop),
                pi(
                    pi(b(2), app(b(1), app(app(app(mk, b(3)), b(2)), b(0)))),
                    pi(quot_r(3, 2), app(b(2), b(0))),
                ),
            )),
            name_str(&quotient_name, "ind").unwrap(),
        ),
    ];
    let members = std::array::from_fn(|i| {
        let (universes, ty, name) = data[i];
        Member {
            universes,
            ty,
            name,
            hashes: quot_member(&package, i as u64, universes, &ty).unwrap(),
        }
    });
    Package { eq, eq_ty, members }
}
