//! Diagnostic fingerprints only. Exclude open judgments. Use constant names
//! within this single input, never compare local slot or expression numbers.
use std::hash::{DefaultHasher, Hash, Hasher};
use vlean_cert::{ArrayNode, Certificate, ExprNode, Field, LevelNode};

fn hash(x: impl Hash) -> u64 {
    let mut h = DefaultHasher::new();
    x.hash(&mut h);
    h.finish()
}

pub fn sample(cert: &Certificate) -> serde_json::Value {
    let stores = &cert.stores;
    let mut levels = Vec::<u64>::with_capacity(stores.levels.rows.len());
    for r in &stores.levels.rows {
        let h = match r.node.node {
            LevelNode::Zero => hash(0),
            LevelNode::Param { index } => hash((1, index)),
            LevelNode::Succ { level } => hash((2, levels[level as usize])),
            LevelNode::Max { left, right } => {
                hash((3, levels[left as usize], levels[right as usize]))
            }
            LevelNode::Imax { left, right } => {
                hash((4, levels[left as usize], levels[right as usize]))
            }
        };
        levels.push(h);
    }
    let mut arrays = Vec::<u64>::new();
    for r in &stores.level_arrays.rows {
        arrays.push(match r.node.node {
            ArrayNode::Nil => 0,
            ArrayNode::Snoc { prefix, entry } => {
                hash((arrays[prefix as usize], levels[entry as usize]))
            }
        });
    }
    let name = |slot: u64| cert.slots.rows[slot as usize].node.name;
    let mut exprs = Vec::<u64>::with_capacity(stores.expressions.rows.len());
    for r in &stores.expressions.rows {
        use ExprNode::*;
        let e = |i: u64| exprs[i as usize];
        let h = match r.node.node {
            Bvar { index } => hash((0, index)),
            Fvar { .. } => 0,
            Sort { level } => hash((2, levels[level as usize])),
            Const { slot, levels } => hash((3, name(slot), arrays[levels as usize])),
            App { function, argument } => hash((4, e(function), e(argument))),
            Lam { domain, body } => hash((5, e(domain), e(body))),
            Pi { domain, body } => hash((6, e(domain), e(body))),
            Let { ty, value, body } => hash((7, e(ty), e(value), e(body))),
            Proj {
                structure,
                index,
                target,
            } => hash((8, name(structure), index, e(target))),
            Nat { ref digits } => hash((9, digits)),
            Str { ref value } => hash((10, value)),
        };
        exprs.push(h);
    }
    let mut samples = Vec::new();
    let mut closed = 0;
    for rule in &cert.rules {
        let check = rule.rule.starts_with("check-");
        if !check && !rule.rule.starts_with("infer-") {
            continue;
        }
        let field = |key: &str| match rule.fields.get(key) {
            Some(Field::Integer(i)) => Some(*i as usize),
            _ => None,
        };
        let Some(subject) = field("e") else { continue };
        let Some(ty) = field(match rule.rule.as_str() {
            "check-app" | "check-app-open" | "infer-app" => "R",
            "check-lam" | "infer-lam" => "P",
            "check-fvar" | "infer-fvar" => "A",
            _ => "T",
        }) else {
            continue;
        };
        if [subject, ty].iter().any(|&i| {
            let x = &stores.expressions.rows[i].node;
            x.fvb != 0 || x.lbr != 0
        }) {
            continue;
        }
        closed += 1;
        let h = hash((check, exprs[subject], exprs[ty]));
        if h & 255 == 0 {
            samples.push(h)
        }
    }
    samples.sort_unstable();
    samples.dedup();
    serde_json::json!({"closed":closed,"sample":samples})
}
