use vlean_hash::{self as hash, tag};

use crate::air::{c, zeros, Bus, Spec, D, E};

pub(crate) fn empty() -> hash::Digest {
    hash::axiom_set(&[]).expect("constant axiom set")
}

fn empty_limbs() -> D {
    empty().map(E::constant)
}

pub(crate) fn set(s: &mut Spec, id: E, g: &E) -> (E, E, D) {
    let [len, open, a, b, c, d, e, f, h, i] = s.record(Bus::AxiomSet, id, g);
    (len, open, [a, b, c, d, e, f, h, i])
}

pub(crate) fn set_air() -> Spec {
    let mut s = Spec::new("axiom-set-store", 0);
    let g = s.valid.clone();
    let id = s.input("seq");
    s.sequence(id.clone());
    let len = s.input("len");
    s.range(&g, len.clone());
    let opened = s.flag(&g, "open");
    let digest = s.digest("digest");
    let open = s.and(g.clone(), opened.clone());
    let empty_id = s.is_zero(&g, id.clone());
    let enforce_empty = s.and(g.clone(), empty_id);
    s.digest_eq(&enforce_empty, &digest, &empty_limbs());
    s.eq(g.clone() - open.clone(), len.clone(), c(0));
    let zero = s.is_zero(&open, len.clone());
    let nonempty = s.and(open.clone(), c(1) - zero);
    let last = s.digest("last");
    let chain = s.digest("chain");
    s.digest_eq(&(open.clone() - nonempty.clone()), &chain, &zeros());
    let computed = s.tagged(
        &open,
        tag::AXSET,
        std::slice::from_ref(&len),
        std::slice::from_ref(&chain),
    );
    s.digest_eq(&open, &digest, &computed);
    s.lookup(
        Bus::AxiomPrefix,
        [id.clone(), len.clone()]
            .into_iter()
            .chain(last)
            .chain(chain),
        nonempty,
    );
    s.provide(
        Bus::AxiomSet,
        [id, len, opened].into_iter().chain(digest),
        g,
    );
    s
}

pub(crate) fn prefix_air() -> Spec {
    let mut s = Spec::new("axiom-set-prefix", 0);
    let g = s.valid.clone();
    let id = s.input("set");
    let index = s.input("index");
    s.pair_sequence(id.clone(), index.clone());
    s.lt(&g, c(0), index.clone());
    let (len, open, _) = set(&mut s, id.clone(), &g);
    s.eq(g.clone(), open, c(1));
    s.le(&g, index.clone(), len);
    let address = s.digest("address");
    let chain = s.digest("chain");
    let is_first = s.is_zero(&g, index.clone() - c(1));
    let first = s.and(g.clone(), is_first);
    let more = g.clone() - first.clone();
    s.digest_eq(&first, &chain, &address);
    let prev = s.digest("previous-address");
    let prev_chain = s.digest("previous-chain");
    s.lookup(
        Bus::AxiomPrefix,
        [id.clone(), index.clone() - c(1)]
            .into_iter()
            .chain(prev.clone())
            .chain(prev_chain.clone()),
        more.clone(),
    );
    s.digest_lt(&more, &prev, &address);
    let next = s.compress(&more, prev_chain, address.clone());
    s.digest_eq(&more, &chain, &next);
    s.provide(
        Bus::AxiomPrefix,
        [id.clone(), index]
            .into_iter()
            .chain(address.clone())
            .chain(chain),
        g.clone(),
    );
    s.provide(Bus::AxiomMember, std::iter::once(id).chain(address), g);
    s
}

pub(crate) fn singleton_air() -> Spec {
    let mut s = Spec::new("axiom-singleton", 0);
    let g = s.valid.clone();
    let id = s.input("set");
    let address = s.digest("address");
    let (_, _, digest) = set(&mut s, id.clone(), &g);
    let expected = s.tagged(&g, tag::AXSET, &[c(1)], std::slice::from_ref(&address));
    s.digest_eq(&g, &digest, &expected);
    s.provide(Bus::AxiomSingleton, std::iter::once(id).chain(address), g);
    s
}

pub(crate) fn union_air() -> Spec {
    let mut s = Spec::new("axiom-union", 0);
    let g = s.valid.clone();
    let out = s.input("out");
    let a = s.input("a");
    let b = s.input("b");
    let d = s.input("c");
    for source in [&a, &b, &d] {
        subset(&mut s, &g, source.clone(), [out.clone(), c(0), c(0)]);
    }
    subset(&mut s, &g, out.clone(), [a.clone(), b.clone(), d.clone()]);
    s.provide(Bus::AxiomUnion, [out, a, b, d], g);
    s
}

fn subset(s: &mut Spec, g: &E, source: E, destinations: [E; 3]) {
    let (len, opened, digest) = set(s, source.clone(), g);
    let mut remaining = g.clone() - s.digest_equal(g, &digest, &empty_limbs());
    for id in &destinations {
        let (_, _, other) = set(s, id.clone(), g);
        remaining = remaining.clone() - s.digest_equal(&remaining, &digest, &other);
    }
    s.eq(remaining.clone(), opened, c(1));
    s.lookup(
        Bus::AxiomSubset,
        std::iter::once(source).chain(destinations).chain([len]),
        remaining,
    );
}

pub(crate) fn subset_air() -> Spec {
    let mut s = Spec::new("axiom-subset", 0);
    let g = s.valid.clone();
    let src = s.input("src");
    let dst = ["a", "b", "c"].map(|key| s.input(key));
    let n = s.input("count");
    s.range(&g, n.clone());
    let zero = s.is_zero(&g, n.clone());
    let more = s.and(g.clone(), c(1) - zero);
    let address = s.digest("address");
    let chain = s.digest("chain");
    s.lookup(
        Bus::AxiomPrefix,
        [src.clone(), n.clone()]
            .into_iter()
            .chain(address.clone())
            .chain(chain),
        more.clone(),
    );
    let choices = ["pick-a", "pick-b", "pick-c"].map(|key| s.flag(&g, key));
    s.eq(
        g.clone(),
        choices[0].clone() + choices[1].clone() + choices[2].clone(),
        more.clone(),
    );
    for (id, choice) in dst.iter().zip(choices) {
        let gate = s.and(g.clone(), choice);
        s.lookup(
            Bus::AxiomMember,
            std::iter::once(id.clone()).chain(address.clone()),
            gate,
        );
    }
    s.lookup(
        Bus::AxiomSubset,
        std::iter::once(src.clone())
            .chain(dst.clone())
            .chain([n.clone() - c(1)]),
        more,
    );
    s.provide(
        Bus::AxiomSubset,
        std::iter::once(src).chain(dst).chain([n]),
        g,
    );
    s
}
