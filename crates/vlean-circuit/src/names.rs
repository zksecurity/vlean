//! Open one name component from its prefix, followed by any packed tail blocks.
use crate::air::{c, Bus, Spec, D};
use vlean_hash::{tag, INLINE, NAT_BASE_BITS};

pub fn component(tail: bool) -> Spec {
    let mut s = Spec::new(if tail { "name-chunk" } else { "name-component" }, 0);
    let g = s.valid.clone();
    let depth = s.input("depth");
    let remaining = s.input("remaining");
    for x in [&depth, &remaining] {
        s.range(&g, x.clone());
    }
    s.lt(&g, c(0), depth.clone());
    let num = s.flag(&g, "numeric");
    let numeric = s.and(g.clone(), num.clone());
    let string = g.clone() - numeric.clone();
    let previous = s.digest("previous");
    let scoped = s.flag(&g, "macro-scoped");
    let context = |r| [depth.clone(), r, num.clone(), scoped.clone()].into_iter();
    let chunks = Bus::NameChunks;
    if tail {
        s.lt(&g, c(0), remaining.clone());
        s.lookup(
            chunks,
            context(remaining.clone()).chain(previous.clone()),
            g.clone(),
        );
    } else {
        let first = s.is_zero(&g, depth.clone() - c(1));
        let root = s.and(g.clone(), first);
        s.digest_eq(
            &root,
            &previous,
            &vlean_hash::to_u32s(&vlean_hash::name_anon()).map(c),
        );
        let inherited = s.flag(&g, "parent-scoped");
        s.eq(root.clone(), inherited.clone(), c(0));
        s.eq(numeric.clone(), scoped.clone(), inherited.clone());
        s.lookup(
            Bus::NamePrefix,
            [depth.clone() - c(1), inherited]
                .into_iter()
                .chain(previous.clone()),
            g.clone() - root,
        );
    }
    let width = if tail { 8 } else { INLINE };
    let mut words = Vec::new();
    for i in 0..width {
        let x = s.input(&format!("word{i}"));
        let used = s.less_than(&g, c(i as u32), remaining.clone());
        let padding = s.and(g.clone(), c(1) - used);
        s.eq(padding, x.clone(), c(0));
        s.range(&g, x.clone());
        s.lt(&numeric, x.clone(), c(1 << NAT_BASE_BITS));
        let last = s.is_zero(&numeric, remaining.clone() - c(i as u32 + 1));
        let top = s.and(numeric.clone(), last);
        s.lt(&top, c(0), x.clone());
        s.lt(&string, x.clone(), c(0x110000));
        let high = s.less_than(&string, c(0xd7ff), x.clone());
        let above = s.and(string.clone(), high);
        s.le(&above, c(0xe000), x.clone());
        words.push(x);
    }
    let result = if tail {
        s.compress(&g, previous, words.try_into().unwrap())
    } else {
        let header: D = [
            c(tag::NAME_STR) + num.clone().scale(tag::NAME_NUM - tag::NAME_STR),
            remaining.clone(),
        ]
        .into_iter()
        .chain(words)
        .collect::<Vec<_>>()
        .try_into()
        .unwrap();
        // Lean's Name.hasMacroScopes looks past numeral components to the last string.
        let marker = [tag::NAME_STR, 4, 95, 104, 121, 103, 0, 0].map(c);
        let hygienic = s.digest_equal(&string, &header, &marker);
        s.eq(string.clone(), scoped.clone(), hygienic);
        let initial = s.hash_start(&g, header);
        s.compress(&g, initial, previous)
    };
    let more = s.less_than(&g, c(width as u32), remaining.clone());
    let next = s.and(g.clone(), more);
    s.provide(
        chunks,
        context(remaining - c(width as u32)).chain(result.clone()),
        next.clone(),
    );
    let done = g - next;
    let forbidden = vlean_hash::name_str(&vlean_hash::name_anon(), "_nested").unwrap();
    let reserved = s.digest_equal(&done, &result, &vlean_hash::to_u32s(&forbidden).map(c));
    s.eq(done.clone(), reserved, c(0));
    s.provide(
        Bus::NamePrefix,
        [depth, scoped].into_iter().chain(result),
        done,
    );
    s
}
