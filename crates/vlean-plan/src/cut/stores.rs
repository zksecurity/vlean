//! Downward store closure of one piece, starting at local rules and boundary operands.
use std::collections::{HashMap, HashSet};
use vlean_cert::{
    schema::{catalog, FieldType},
    *,
};

#[derive(Clone, Copy, Hash, PartialEq, Eq)]
enum Key {
    Expr(Id),
    Level(Id),
    Exprs(Id),
    Levels(Id),
    Slot(Id),
    Ax(Id),
}

fn index<T>(store: &Store<T>) -> HashMap<Id, &T> {
    store
        .rows
        .iter()
        .map(|r| (r.id(store.providers).unwrap(), &r.node))
        .collect()
}
pub(super) fn restrict(
    cert: &Certificate,
    rules: Vec<RuleInstance>,
    mut boundary: MixedBoundary,
) -> Certificate {
    use Key::*;
    let mut todo = Vec::new();
    for r in &rules {
        for (name, t) in &catalog().rule(&r.rule).unwrap().fields {
            let Field::Integer(n) = r.fields[name] else {
                continue;
            };
            todo.push(match t {
                FieldType::Expression => Expr(n),
                FieldType::Level => Level(n),
                FieldType::ExpressionArray => Exprs(n),
                FieldType::LevelArray => Levels(n),
                FieldType::Slot => Slot(n),
                FieldType::AxiomSet => Ax(n),
                _ => continue,
            });
        }
    }
    let b = &boundary;
    let mut operands = vec![];
    for i in &b.imports {
        if let ImportEntry::Judgment { opening, .. } = i {
            operands.push(opening);
        }
    }
    for e in &b.exports {
        match e {
            ExportEntry::Declaration(id) => todo.push(Slot(*id)),
            ExportEntry::Judgment { opening, .. } => operands.push(opening),
        }
    }
    for j in operands {
        let k = if j.kind == JudgmentKind::LvlLeq {
            Level
        } else {
            Expr
        };
        todo.extend([k(j.left), k(j.right)]);
    }
    let ex = index(&cert.stores.expressions);
    let lv = index(&cert.stores.levels);
    let ea = index(&cert.stores.expression_arrays);
    let la = index(&cert.stores.level_arrays);
    let sl = index(&cert.slots);
    let mut reached = HashSet::new();
    while let Some(key) = todo.pop() {
        if !reached.insert(key) {
            continue;
        }
        match key {
            Expr(i) => {
                let e = ex[&i];
                todo.push(Ax(e.ax));
                match e.node {
                    ExprNode::Fvar { ty, .. } => todo.push(Expr(ty)),
                    ExprNode::Sort { level } => todo.push(Level(level)),
                    ExprNode::Const { slot, levels } => todo.extend([Slot(slot), Levels(levels)]),
                    ExprNode::App {
                        function: a,
                        argument: b,
                    }
                    | ExprNode::Pi { domain: a, body: b }
                    | ExprNode::Lam { domain: a, body: b } => todo.extend([Expr(a), Expr(b)]),
                    ExprNode::Let { ty, value, body } => {
                        todo.extend([Expr(ty), Expr(value), Expr(body)])
                    }
                    ExprNode::Proj {
                        structure, target, ..
                    } => todo.extend([Slot(structure), Expr(target)]),
                    _ => (),
                }
            }
            Level(i) => match lv[&i].node {
                LevelNode::Succ { level } => todo.push(Level(level)),
                LevelNode::Max { left, right } | LevelNode::Imax { left, right } => {
                    todo.extend([Level(left), Level(right)])
                }
                _ => (),
            },
            Exprs(i) => {
                if let ArrayNode::Snoc { prefix, entry } = ea[&i].node {
                    todo.extend([Exprs(prefix), Expr(entry)]);
                }
            }
            Levels(i) => {
                if let ArrayNode::Snoc { prefix, entry } = la[&i].node {
                    todo.extend([Levels(prefix), Level(entry)]);
                }
            }
            Slot(i) => {
                let s = sl[&i];
                todo.extend([Ax(s.ax), Expr(s.ty)]);
                todo.extend(s.value.map(Expr));
            }
            Ax(_) => (),
        }
    }
    fn select<T: Clone>(s: &Store<T>, f: impl Fn(Id) -> bool) -> Store<T> {
        Store {
            providers: s.providers,
            rows: s
                .rows
                .iter()
                .filter(|r| f(r.id(s.providers).unwrap()))
                .cloned()
                .collect(),
        }
    }
    boundary.imports.retain(|i| match i {
        ImportEntry::Declaration(i) => reached.contains(&Slot(i.slot)),
        _ => true,
    });
    Certificate {
        stores: Stores {
            expressions: select(&cert.stores.expressions, |i| reached.contains(&Expr(i))),
            levels: select(&cert.stores.levels, |i| reached.contains(&Level(i))),
            expression_arrays: select(&cert.stores.expression_arrays, |i| {
                reached.contains(&Exprs(i))
            }),
            level_arrays: select(&cert.stores.level_arrays, |i| reached.contains(&Levels(i))),
            axiom_sets: cert
                .stores
                .axiom_sets
                .iter()
                .filter(|s| reached.contains(&Ax(s.id)))
                .cloned()
                .collect(),
        },
        slots: select(&cert.slots, |i| reached.contains(&Slot(i))),
        imports: vec![],
        exports: vec![],
        rules,
        boundary: Some(boundary),
    }
}
