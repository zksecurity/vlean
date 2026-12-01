//! Open one name component from its prefix, followed by any packed tail blocks.
use crate::air::{c, Bus, Spec, D};
use vlean_hash::{tag, INLINE, NAT_BASE_BITS};

pub(crate) fn component(tail: bool, suffix: bool) -> Spec {
    let mut s = Spec::new(
        match (suffix, tail) {
            (false, false) => "name-component",
            (false, true) => "name-chunk",
            (true, false) => "nested-name-component",
            (true, true) => "nested-name-chunk",
        },
        0,
    );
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
    let parent = if suffix {
        s.digest("parent")
    } else {
        std::array::from_fn(|_| c(0))
    };
    let plain = if suffix {
        s.flag(&g, "no-underscore")
    } else {
        c(0)
    };
    let scoped = if suffix {
        c(0)
    } else {
        s.flag(&g, "macro-scoped")
    };
    let context = |r| {
        [depth.clone(), r, num.clone()]
            .into_iter()
            .chain(suffix.then_some(plain.clone()))
            .chain((!suffix).then_some(scoped.clone()))
            .chain(parent.iter().take(if suffix { 8 } else { 0 }).cloned())
    };
    let chunks = if suffix {
        Bus::NestedNameChunks
    } else {
        Bus::NameChunks
    };
    if tail {
        s.lt(&g, c(0), remaining.clone());
        s.lookup(
            chunks,
            context(remaining.clone()).chain(previous.clone()),
            g.clone(),
        );
    } else if suffix {
        s.digest_eq(&g, &parent, &previous);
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
        if suffix {
            let plain_string = s.and(string.clone(), plain.clone());
            let underscore = s.is_zero(&plain_string, x.clone() - c(95));
            s.eq(plain_string.clone(), underscore, c(0));
            let last = s.is_zero(&string, remaining.clone() - c(i as u32 + 1));
            let end = s.and(string.clone() - plain_string, last);
            let below = s.less_than(&end, x.clone(), c(48));
            let above = s.and(end, c(1) - below);
            s.le(&above, c(58), x.clone());
        }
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
        if !suffix {
            // Lean's Name.hasMacroScopes looks past numeral components to the last string.
            let marker = [tag::NAME_STR, 4, 95, 104, 121, 103, 0, 0].map(c);
            let hygienic = s.digest_equal(&string, &header, &marker);
            s.eq(string.clone(), scoped.clone(), hygienic);
        }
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
    if suffix {
        s.provide(Bus::NestedNameChild, parent.into_iter().chain(result), done);
        return s;
    }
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

/// A counted hash fold opening one selected item. Both the index and the
/// selected digest travel through every link, including the terminal lookup.
pub(crate) fn selected_prefix(member: bool) -> Spec {
    let mut s = Spec::new(
        if member {
            "nested-selected-member"
        } else {
            "nested-selected-block"
        },
        0,
    );
    let g = s.valid.clone();
    let bus = if member {
        Bus::NestedSelectedSpec
    } else {
        Bus::NestedSelectedBlock
    };
    let index = s.input("index");
    let count = s.input("count");
    let selected = s.input("selected");
    let wanted = s.digest("wanted");
    let owner = s.digest("owner");
    let fields = ["u", "params"].map(|k| s.input(k));
    let context: Vec<_> = if member {
        owner.to_vec()
    } else {
        fields.to_vec()
    };
    let packet = |k, state: D| {
        context
            .clone()
            .into_iter()
            .chain([count.clone(), selected.clone(), k])
            .chain(wanted.clone())
            .chain(state)
    };
    s.range(&g, index.clone());
    let zero = s.is_zero(&g, index.clone());
    let base = s.and(g.clone(), zero);
    let step = g.clone() - base.clone();
    let state = s.digest("state");
    let start = if member {
        let ty = s.digest("type");
        s.tagged(
            &base,
            tag::IND_SPEC,
            std::slice::from_ref(&count),
            &[owner, ty],
        )
    } else {
        s.tagged(
            &base,
            tag::ADDR_BLOCK,
            &[fields[0].clone(), fields[1].clone(), count.clone()],
            &[],
        )
    };
    s.digest_eq(&base, &state, &start);
    let previous = s.digest("previous");
    s.lookup(
        bus,
        packet(index.clone() - c(1), previous.clone()),
        step.clone(),
    );
    let item = s.digest("item");
    let here = s.is_zero(&step, index.clone() - c(1) - selected.clone());
    let bind = s.and(step.clone(), here);
    s.digest_eq(&bind, &item, &wanted);
    let next = s.compress(&step, previous, item);
    let next = if member {
        let ty = s.digest("type");
        s.compress(&step, next, ty)
    } else {
        next
    };
    s.digest_eq(&step, &state, &next);
    s.provide(bus, packet(index, state), g);
    s
}
