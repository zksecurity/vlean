//! The expression store, packed in parallel.
use super::*;
use crate::kernel::eval::{BusRecords, MAX_DENSE};

/// Expressions in one task.
const CHUNK: usize = 1 << 13;

/// The four tables of the store, by provider.
const TABLES: [&str; 4] = [
    "expression-0",
    "expression-1",
    "expression-2",
    "expression-3",
];

/// The input positions of one table.
struct Layout {
    width: usize,
    valid: Option<u32>,
    seq: Option<u32>,
    fields: [Option<u32>; 8],
    literal: [Option<u32>; 8],
    private: Option<u32>,
}

impl Layout {
    fn new(member: &Member) -> Self {
        let find = |name: &str| member.inputs.get(&Key::from(name)).copied();
        let literal = Key::from("literal-hash.");
        Self {
            width: member.inputs.len(),
            valid: find("valid"),
            seq: find("seq"),
            fields: EXPR_FIELDS.map(find),
            literal: std::array::from_fn(|i| member.inputs.get(&literal.index(i)).copied()),
            private: find("private"),
        }
    }
}

fn is_literal(node: &ExprNode) -> bool {
    matches!(node, ExprNode::Nat { .. } | ExprNode::Str { .. })
}

/// Give each chunk its part of the rows of every table. `counts` is by chunk, then by table.
pub fn split_rows<'a, C: AsRef<[usize]>>(
    mut rows: &'a mut [F],
    counts: &[C],
    widths: &[usize],
) -> Vec<Vec<&'a mut [F]>> {
    let mut parts: Vec<_> = counts
        .iter()
        .map(|_| Vec::with_capacity(widths.len()))
        .collect();
    for (table, width) in widths.iter().enumerate() {
        for (part, count) in parts.iter_mut().zip(counts) {
            let (own, rest) = rows.split_at_mut(count.as_ref()[table] * width);
            part.push(own);
            rows = rest;
        }
    }
    parts
}

/// Whether each expression mentions a private slot. Empty if there is no such slot.
fn private(cert: &Certificate) -> Result<Vec<bool>> {
    let slots = &cert.slots.rows;
    if !slots.iter().any(|slot| slot.node.role.is_private()) {
        return Ok(vec![]);
    }
    let rows = &cert.stores.expressions.rows;
    let mut private = Vec::with_capacity(rows.len());
    for row in rows {
        let mentions = row.node.node.mentions_private(
            |slot| {
                slots
                    .get(slot as usize)
                    .map(|row| row.node.role.is_private())
                    .ok_or_else(|| eyre!("missing slot {slot}"))
            },
            |child| {
                private
                    .get((child / 4) as usize)
                    .copied()
                    .ok_or_else(|| eyre!("missing expression child {child}"))
            },
        )?;
        private.push(mentions);
    }
    Ok(private)
}

impl Programs {
    /// Append the rows of the expression store of a normalized certificate to `inputs`. The
    /// result has their places, their records and the rows of the literals.
    pub(super) fn expressions(
        &self,
        cert: &Certificate,
        hashes: &Hashes<'_>,
        inputs: &mut Vec<F>,
    ) -> Result<Witness> {
        let rows = &cert.stores.expressions.rows;
        let mut witness = Witness::default();
        if rows.is_empty() {
            return Ok(witness);
        }
        let layouts = TABLES
            .iter()
            .map(|name| {
                let name = Key::from(*name);
                let member = self.members.iter().find(|member| member.name == name);
                Ok(Layout::new(
                    member.ok_or_else(|| eyre!("missing expression table"))?,
                ))
            })
            .collect::<Result<Vec<_>>>()?;
        let widths: Vec<_> = layouts.iter().map(|layout| layout.width).collect();
        let counts: Vec<([usize; 4], usize)> = rows
            .par_chunks(CHUNK)
            .map(|rows| {
                let (mut tables, mut literals) = ([0; 4], 0);
                for row in rows {
                    tables[row.tag as usize] += 1;
                    literals += usize::from(is_literal(&row.node.node));
                }
                (tables, literals)
            })
            .collect();
        let (tables, literals): (Vec<_>, Vec<_>) = counts.into_iter().unzip();

        let start = inputs.len();
        let mut end = start;
        for (table, width) in widths.iter().enumerate() {
            let rows = tables.iter().map(|count| count[table]).sum();
            if rows != 0 {
                let place = Placed {
                    rows,
                    first_input: end,
                };
                witness.direct.insert(Key::from(TABLES[table]), place);
            }
            end += rows * width;
        }
        if start == 0 {
            *inputs = F::zero_vec(end);
        } else {
            inputs.resize(end, F::ZERO);
        }
        let mut values = F::zero_vec(8 * (rows.len() + literals.iter().sum::<usize>()));
        ensure!(
            values.len() < u32::MAX as usize,
            "record values exceed 32 bits"
        );
        // Identifiers grow with the row.
        let dense_rows = rows.len().min(MAX_DENSE / 4);
        let last = rows[dense_rows - 1].id(4).expect("normalized id");
        let mut dense = vec![0u32; 4 * dense_rows];
        let private = private(cert)?;
        let mut flags = F::zero_vec(rows.len());
        let mut private_dense = vec![0u32; 4 * dense_rows];

        let mut value_parts = Vec::with_capacity(literals.len());
        let (mut rest, mut at) = (&mut values[..], 0);
        for (rows, literals) in rows.chunks(CHUNK).zip(&literals) {
            let len = 8 * (rows.len() + literals);
            let (own, tail) = rest.split_at_mut(len);
            value_parts.push((at, own));
            at += len;
            rest = tail;
        }
        // Past the dense identifiers these are empty.
        let mut dense_parts: Vec<_> = dense.chunks_mut(4 * CHUNK).collect();
        dense_parts.resize_with(literals.len(), || &mut []);
        let mut private_parts: Vec<_> = private_dense.chunks_mut(4 * CHUNK).collect();
        private_parts.resize_with(literals.len(), || &mut []);
        let input_parts = split_rows(&mut inputs[start..], &tables, &widths);

        let sparse = rows
            .par_chunks(CHUNK)
            .zip(input_parts)
            .zip(value_parts)
            .zip(flags.par_chunks_mut(CHUNK))
            .zip(dense_parts)
            .zip(private_parts)
            .enumerate()
            .map(|(chunk, part)| {
                let (((((rows, mut inputs), (mut at, mut values)), flags), dense), private_dense) =
                    part;
                let mut sparse = Vec::new();
                for (i, row) in rows.iter().enumerate() {
                    let index = chunk * CHUNK + i;
                    let id = row.id(4).expect("normalized id");
                    let own = |child: Id| -> Result<u64> {
                        ensure!(
                            (child / 4) < index as u64,
                            "missing expression child {child}"
                        );
                        Ok(child)
                    };
                    let e = &row.node;
                    let [x, y, z] = scalars(&e.node, own)?;
                    let kind = expr_kind(&e.node).into();
                    let numbers = [kind, x, y, z, e.lbr, e.fvb, e.lpb, e.ax];
                    let mut fields = [F::ZERO; 8];
                    for (field, n) in fields.iter_mut().zip(numbers) {
                        *field = integer(n)?;
                    }
                    let is_private = private.get(index).copied().unwrap_or(false);
                    let digest = is_literal(&e.node).then(|| hashes.values[&Node::Expr(id)]);

                    let layout = &layouts[row.tag as usize];
                    let rest = std::mem::take(&mut inputs[row.tag as usize]);
                    let (out, rest) = rest.split_at_mut(layout.width);
                    inputs[row.tag as usize] = rest;
                    let mut put = |column: Option<u32>, value: F| {
                        if let Some(column) = column {
                            out[column as usize] = value;
                        }
                    };
                    put(layout.valid, F::ONE);
                    put(layout.seq, integer(row.seq)?);
                    put(layout.private, F::from_bool(is_private));
                    for (&column, &value) in layout.fields.iter().zip(&fields) {
                        put(column, value);
                    }
                    for (&column, &value) in layout.literal.iter().zip(digest.iter().flatten()) {
                        put(column, value);
                    }

                    let len = if digest.is_some() { 16 } else { 8 };
                    let (record, rest) = std::mem::take(&mut values).split_at_mut(len);
                    values = rest;
                    record[..8].copy_from_slice(&fields);
                    if let Some(digest) = digest {
                        record[8..].copy_from_slice(&digest);
                    }
                    flags[i] = F::from_bool(is_private);
                    let places = (at as u32 + 1, index as u32 + 1);
                    at += len;
                    match dense.get_mut(4 * i + row.tag as usize) {
                        Some(place) => {
                            *place = places.0;
                            private_dense[4 * i + row.tag as usize] = places.1;
                        }
                        None => sparse.push((id as u32, places)),
                    }
                }
                Ok(sparse)
            })
            .collect::<Result<Vec<_>>>()?;

        dense.truncate(last as usize + 1);
        private_dense.truncate(last as usize + 1);
        let sparse = || sparse.iter().flatten();
        let all_literals = literals.iter().sum::<usize>() == rows.len();
        witness.records.set(
            Bus::Expr,
            BusRecords {
                values,
                dense,
                sparse: sparse().map(|&(id, at)| (id, at.0)).collect(),
                width: if all_literals { 16 } else { 8 },
            },
        );
        witness.records.set(
            Bus::ExprPrivate,
            BusRecords {
                values: flags,
                dense: private_dense,
                sparse: sparse().map(|&(id, at)| (id, at.1)).collect(),
                width: 1,
            },
        );
        for (rows, literals) in rows.chunks(CHUNK).zip(&literals) {
            if *literals != 0 {
                for row in rows {
                    witness.literal(row.id(4).expect("normalized id"), &row.node.node)?;
                }
            }
        }
        Ok(witness)
    }
}

/// The fields `x`, `y` and `z`. `own` checks a child, which must be an earlier expression.
fn scalars(node: &ExprNode, own: impl Fn(Id) -> Result<u64>) -> Result<[u64; 3]> {
    use ExprNode::*;
    Ok(match *node {
        Bvar { index } => [index, 0, 0],
        Fvar { level, ty } => [level, own(ty)?, 0],
        Sort { level } => [level, 0, 0],
        Const { slot, levels } => [slot, levels, 0],
        App { function, argument } => [own(function)?, own(argument)?, 0],
        Lam { domain, body } | Pi { domain, body } => [own(domain)?, own(body)?, 0],
        Let { ty, value, body } => [own(ty)?, own(value)?, own(body)?],
        Proj {
            structure,
            index,
            target,
        } => [structure, index, own(target)?],
        Nat { ref digits } => [digits.len() as u64, 0, 0],
        Str { ref value } => [value.chars().count() as u64, 0, 0],
    })
}

/// Copy slices one after the other into new memory.
pub(super) fn concatenate<T: Copy + Default + Send + Sync>(parts: &[&[T]]) -> Vec<T> {
    let mut out = Vec::new();
    out.resize(parts.iter().map(|part| part.len()).sum(), T::default());
    let mut rest = &mut out[..];
    let mut jobs = Vec::new();
    for part in parts {
        let (own, tail) = rest.split_at_mut(part.len());
        rest = tail;
        jobs.extend(own.chunks_mut(1 << 18).zip(part.chunks(1 << 18)));
    }
    jobs.into_par_iter()
        .for_each(|(to, from)| to.copy_from_slice(from));
    out
}
