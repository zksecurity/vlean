use eyre::{bail, ensure, OptionExt, Result};

pub(super) enum Expr<'a> {
    Path(&'a str),
    Name(&'a str),
    Leaf(usize),
    Empty,
    Branch([usize; 2]),
}

pub(super) fn valid_path(path: &str) -> bool {
    path == "." || (!path.is_empty() && path.bytes().all(|c| matches!(c, b'L' | b'R')))
}

pub(super) fn valid_name(name: &str) -> bool {
    let mut chars = name.bytes();
    chars
        .next()
        .is_some_and(|c| c.is_ascii_alphabetic() || c == b'_')
        && chars.all(|c| c.is_ascii_alphanumeric() || matches!(c, b'_' | b'-' | b'.'))
}

struct Frame {
    balance: bool,
    children: Vec<usize>,
}

fn push<'a>(nodes: &mut Vec<Expr<'a>>, expr: Expr<'a>) -> Result<usize> {
    ensure!(
        nodes.len() < super::MAX_ITEMS,
        "rearrangement exceeds the item table limit of {} rows",
        super::MAX_ITEMS
    );
    let index = nodes.len();
    nodes.push(expr);
    Ok(index)
}

fn balance(nodes: &mut Vec<Expr<'_>>, children: &[usize]) -> Result<usize> {
    if let [root] = *children {
        return Ok(root);
    }
    let (left, right) = children.split_at(vlean_hash::largest_power_of_two_below(children.len()));
    let left = balance(nodes, left)?;
    let right = balance(nodes, right)?;
    push(nodes, Expr::Branch([left, right]))
}

pub(super) fn selected(leaves: &[usize]) -> Result<Vec<Expr<'static>>> {
    ensure!(!leaves.is_empty(), "expected at least one selector");
    let mut nodes = Vec::new();
    let mut children = Vec::new();
    for &leaf in leaves {
        children.push(push(&mut nodes, Expr::Leaf(leaf))?);
    }
    balance(&mut nodes, &children)?;
    Ok(nodes)
}

/// Parse into a flat tree so even deeply nested expressions use bounded call stack.
pub(super) fn parse(text: &str) -> Result<Vec<Expr<'_>>> {
    let mut rest = text;
    let mut frames: Vec<Frame> = Vec::new();
    let mut nodes = Vec::new();
    loop {
        rest = rest.trim_start();
        let offset = text.len() - rest.len() + 1;
        if let Some(tail) = rest.strip_prefix('(') {
            frames.push(Frame {
                balance: false,
                children: Vec::new(),
            });
            rest = tail;
            continue;
        }
        let len = rest
            .find(|c: char| c.is_whitespace() || matches!(c, '(' | ')' | ','))
            .unwrap_or(rest.len());
        let (word, tail) = rest.split_at(len);
        rest = tail.trim_start();
        let expr = match word {
            "balance" => {
                rest = rest
                    .strip_prefix('(')
                    .ok_or_eyre("expected '(' after balance")?;
                frames.push(Frame {
                    balance: true,
                    children: Vec::new(),
                });
                continue;
            }
            "empty" => Expr::Empty,
            path if valid_path(path) => Expr::Path(path),
            name if name.strip_prefix('@').is_some_and(valid_name) => Expr::Name(&name[1..]),
            "" => bail!("expected a tree expression at byte {offset}"),
            _ => bail!("invalid tree expression {word:?} at byte {offset}"),
        };
        let mut current = push(&mut nodes, expr)?;
        loop {
            let Some(frame) = frames.last_mut() else {
                ensure!(
                    rest.is_empty(),
                    "unexpected text after tree expression: {rest:?}"
                );
                return Ok(nodes);
            };
            frame.children.push(current);
            if let Some(tail) = rest.strip_prefix(',') {
                ensure!(
                    frame.balance || frame.children.len() == 1,
                    "a pair requires exactly two children"
                );
                rest = tail;
                break;
            }
            let Some(tail) = rest.strip_prefix(')') else {
                bail!("expected ',' or ')' after tree expression");
            };
            let frame = frames.pop().unwrap();
            current = if frame.balance {
                balance(&mut nodes, &frame.children)?
            } else {
                let [left, right] = frame.children[..] else {
                    bail!("a pair requires exactly two children");
                };
                push(&mut nodes, Expr::Branch([left, right]))?
            };
            rest = tail.trim_start();
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn refuses_malformed_expressions() {
        for text in [
            "",
            "L R",
            "X",
            "()",
            "(L)",
            "(L,R,.)",
            "(L,R",
            "(L,R))",
            "(L,)",
            "balance()",
            "balance(L,)",
            "balance R",
            "@",
            "@1",
        ] {
            assert!(parse(text).is_err(), "{text:?}");
        }
    }

    #[test]
    fn refuses_oversized_item_table() {
        let leaves = super::super::MAX_ITEMS / 2 + 1;
        let text = format!("balance({}empty)", "empty,".repeat(leaves - 1));
        let Err(error) = parse(&text) else {
            panic!("accepted oversized item table");
        };
        assert!(error.to_string().contains("item table limit"));
    }
}
