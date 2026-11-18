use std::collections::HashSet;
use vlean_cert::{Certificate, Field, SlotKind, SlotRole};
fn number(row: &vlean_cert::RuleInstance, k: &str) -> u64 {
    match row.fields[k] {
        Field::Integer(x) => x,
        _ => panic!(),
    }
}
fn fact(text: &str, row: &vlean_cert::RuleInstance) -> (String, Vec<u64>) {
    let relation = text.split('(').next().unwrap().to_string();
    let args = text[relation.len()..]
        .split(|c: char| !c.is_ascii_alphanumeric() && c != '_' && c != '+')
        .filter(|s| !s.is_empty())
        .map(|s| {
            let mut p = s.split('+');
            let x = p.next().unwrap();
            x.parse::<u64>().unwrap_or_else(|_| number(row, x))
                + p.next().map(|x| x.parse::<u64>().unwrap()).unwrap_or(0)
        })
        .collect();
    (relation, args)
}
pub fn check_ranked_premises(cert: &Certificate) {
    let mut facts = HashSet::new();
    for i in &cert.imports {
        let slot = &cert.slots.rows[i.slot as usize].node;
        if i.bind_type {
            facts.insert((("ConstType".into(), vec![i.slot, slot.u, slot.ty]), 0));
        }
        if i.bind_value {
            facts.insert((("ConstValue".into(), vec![i.slot, slot.value.unwrap()]), 0));
        }
        if slot.kind == SlotKind::Constructor {
            let arity = |name| match i.info_fields[name] {
                Field::Integer(n) => n,
                _ => panic!("constructor count must be an integer"),
            };
            facts.insert((
                (
                    "CtorData".into(),
                    vec![i.slot, arity("num_params"), arity("num_fields")],
                ),
                0,
            ));
        }
    }
    for row in &cert.rules {
        let schema = vlean_cert::schema::catalog().rule(&row.rule).unwrap();
        vlean_cert::schema::catalog()
            .validate_rule_shape(row)
            .unwrap();
        if let Some(rank) = row.rank {
            for (i, p) in schema.premises.iter().enumerate() {
                let key = format!("premise_{i}_rank");
                if let Some(Field::Integer(q)) = row.fields.get(&key) {
                    assert!(*q < rank);
                    assert!(
                        facts.contains(&(fact(&p.fact, row), *q)),
                        "{} missing {} at {}",
                        row.rule,
                        p.fact,
                        q
                    );
                }
            }
            facts.insert((fact(&schema.conclusion, row), rank));
            if row.rule.starts_with("adm-") {
                let id = number(row, "c");
                let s = &cert.slots.rows[id as usize].node;
                assert_eq!(s.role, SlotRole::Admitted { rank });
                facts.insert((("ConstType".into(), vec![id, s.u, s.ty]), rank));
                if s.kind == SlotKind::Definition {
                    facts.insert((("ConstValue".into(), vec![id, s.value.unwrap()]), rank));
                }
            }
        }
    }
}
