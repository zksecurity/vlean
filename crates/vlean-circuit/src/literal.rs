use vlean_hash::{tag, INLINE, NAT_BASE_BITS};

use crate::{
    air::{c, zeros, Bus, Spec, E},
    store::{expression, NAT, STR},
};

fn literal_kind(s: &mut Spec, g: &E, kind: E) -> (E, E) {
    let nat = s.is_zero(g, kind.clone() - c(NAT));
    let string = s.is_zero(g, kind - c(STR));
    s.eq(g.clone(), nat.clone() + string.clone(), c(1));
    (nat, string)
}

fn digits(s: &mut Spec, g: &E, id: &E, nat: E, start: E, count: E, width: usize) -> Vec<E> {
    let mut values = Vec::with_capacity(width);
    for j in 0..width {
        let digit = s.input(&format!("digit{j}"));
        let used = s.flag(g, &format!("used{j}"));
        let active = s.and(g.clone(), used);
        let padding = g.clone() - active.clone();
        let position = start.clone() + c(j as u32);
        s.le(&active, position.clone() + c(1), count.clone());
        s.le(&padding, count.clone(), position.clone());
        s.eq(padding, digit.clone(), c(0));
        s.range(&active, digit.clone());
        let natural = s.and(active.clone(), nat.clone());
        let codepoint = active - natural.clone();
        s.lt(&natural, digit.clone(), c(1 << NAT_BASE_BITS));
        s.lt(&codepoint, digit.clone(), c(0x110000));
        let high = s.flag(&codepoint, &format!("high{j}"));
        let above = s.and(codepoint.clone(), high);
        s.lt(
            &(codepoint.clone() - above.clone()),
            digit.clone(),
            c(0xd800),
        );
        s.le(&above, c(0xe000), digit.clone());
        let last = s.is_zero(&natural, count.clone() - position.clone() - c(1));
        let final_digit = s.and(natural.clone(), last);
        let leading_zero = s.is_zero(&final_digit, digit.clone());
        s.eq(final_digit, leading_zero, c(0));
        s.provide(
            Bus::StringScalar,
            [id.clone(), position.clone(), digit.clone()],
            codepoint,
        );
        s.provide(
            Bus::NatDigit,
            [id.clone(), position, digit.clone()],
            natural,
        );
        values.push(digit);
    }
    values
}

pub(crate) fn literal_hash() -> Spec {
    let mut s = Spec::new("literal-hash", 0);
    let g = s.valid.clone();
    let id = s.input("id");
    let node = expression(&mut s, &g, id.clone());
    let (nat, string) = literal_kind(&mut s, &g, node.kind);
    let [count, ..] = node.fields;
    let natural = s.and(g.clone(), nat.clone());
    let empty = s.is_zero(&natural, count.clone());
    let nonempty = s.and(natural.clone(), c(1) - empty.clone());
    let top = s.input("nat-top");
    s.lookup(
        Bus::NatDigit,
        [id.clone(), count.clone() - c(1), top.clone()],
        nonempty.clone(),
    );
    s.eq(natural.clone() - nonempty, top.clone(), c(0));
    let mid = s.less_than(&natural, c(255), top.clone());
    let high = s.less_than(&natural, c(65535), top);
    let bytes = (count.clone() - c(1) + empty).scale(3) + c(1) + mid + high;
    let words = s.input("nat-words");
    s.range(&natural, words.clone());
    s.lt(&natural, words.clone(), c(1 << 27));
    let pad = words.clone().scale(8) - bytes;
    s.range(&natural, pad.clone());
    s.lt(&natural, pad, c(8));
    s.provide(Bus::NatWords, [id.clone(), words.clone()], natural.clone());
    let fits = s.less_than(&natural, words, c(vlean_hash::NAT_MAX_WORDS + 1));
    let bounded = s.and(natural, fits);
    s.provide(Bus::NatBounded, [id.clone()], bounded);
    let header_tag = c(tag::EXPR_NAT) + string.scale(tag::EXPR_STR - tag::EXPR_NAT);
    let header: [_; 8] = [header_tag, count.clone()]
        .into_iter()
        .chain(digits(&mut s, &g, &id, nat, c(0), count.clone(), INLINE))
        .collect::<Vec<_>>()
        .try_into()
        .expect("literal header width");
    let has_tail = s.flag(&g, "has-tail");
    let long = s.and(g.clone(), has_tail);
    let short = g.clone() - long.clone();
    s.lt(&long, c(INLINE as u32), count.clone());
    s.le(&short, count.clone(), c(INLINE as u32));
    let chain = s.digest("chain");
    let inline = s.compress(&short, header.clone(), zeros());
    s.digest_eq(&short, &chain, &inline);
    s.lookup(
        Bus::LiteralChunks,
        [id.clone(), count]
            .into_iter()
            .chain(header)
            .chain(chain.clone()),
        long,
    );
    let computed = chain;
    s.lookup(
        Bus::LiteralCommit,
        std::iter::once(id.clone()).chain(computed.clone()),
        g.clone(),
    );
    s.provide(
        Bus::ExprHash,
        std::iter::once(id.clone()).chain(computed),
        g.clone(),
    );
    s.provide(Bus::LiteralValid, [id], g);
    s
}

pub(crate) fn literal_chunk() -> Spec {
    let mut s = Spec::new("literal-chunk", 0);
    let g = s.valid.clone();
    let id = s.input("id");
    let row = expression(&mut s, &g, id.clone());
    let (nat, _) = literal_kind(&mut s, &g, row.kind);
    let [count, ..] = row.fields;
    let start = s.input("start");
    let end = s.input("end");
    for index in [&start, &end] {
        s.range(&g, index.clone());
    }
    s.le(&g, c(INLINE as u32), start.clone());
    s.lt(&g, start.clone(), end.clone());
    s.le(&g, end.clone(), start.clone() + c(8));
    s.le(&g, end.clone(), count.clone());
    let last = s.is_zero(&g, end.clone() - count.clone());
    let nonfinal = s.and(g.clone(), c(1) - last);
    s.eq(nonfinal, end.clone(), start.clone() + c(8));
    let chunk = digits(&mut s, &g, &id, nat, start.clone(), count, 8)
        .try_into()
        .expect("literal chunk width");
    let first = s.is_zero(&g, start.clone() - c(INLINE as u32));
    let base = s.and(g.clone(), first);
    let more = g.clone() - base.clone();
    let header = s.digest("header");
    let previous = s.digest("previous");
    s.lookup(
        Bus::LiteralChunks,
        [id.clone(), start]
            .into_iter()
            .chain(header.clone())
            .chain(previous.clone()),
        more.clone(),
    );
    let acc = s.digest("chain");
    s.digest_eq(&base, &previous, &header);
    let next = s.compress(&g, previous, chunk);
    s.digest_eq(&g, &acc, &next);
    s.provide_once(
        Bus::LiteralChunks,
        [id, end].into_iter().chain(header).chain(acc),
        g,
    );
    s
}
