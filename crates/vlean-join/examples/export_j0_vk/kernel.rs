//! Compact export of the production K key. The only omitted AIR is Poseidon2.
#[path = "kernel/literals.rs"]
mod literals;
use std::{
    cell::RefCell, collections::BTreeMap, fmt::Write, fs, mem::offset_of, path::Path, sync::Arc,
};

use openvm_recursion_circuit::transcript::poseidon2::Poseidon2Cols;
use openvm_stark_backend::StarkEngine;
use openvm_stark_sdk::config::app_params_with_100_bits_security;
use vlean_circuit::{
    air::{Bus, Cell, Column, E},
    Engine, KernelCircuit, Table, EXPORTS_AIR, IMPORTS_AIR, RANGE12_AIR, RANGE16_AIR,
};

use super::{is_cur, references, AirKey, Entry, Node};
use eyre::{ensure, eyre, Result, WrapErr};
use p3_field::{PrimeCharacteristicRing, PrimeField32};
use vlean_hash::F;

const ALPHABET: &[u8; 64] = b"0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz-_";
const AIRS_PER_MODULE: usize = 16;
const STRING_CHUNK: usize = 16_384;
const COMMAND: &str =
    "cargo run --locked --release --quiet -p vlean-join --example export_j0_vk -- --kernel";

/// One provider row can emit one compression event. The other provider register
/// is on Permute, a bus with no modeled readers. Validate both registers before
/// forgetting the provider constraints.
fn check_provider(key: &AirKey) -> Result<()> {
    type Cols = Poseidon2Cols<u8, 1>;
    let d = &key.symbolic_constraints;
    let input = offset_of!(Cols, inner.inputs);
    let permute = offset_of!(Cols, permute_mult);
    let compress = offset_of!(Cols, compress_mult);
    // The final full round's post-state occupies the last 16 sub-AIR columns.
    let output = permute
        .checked_sub(16)
        .ok_or_else(|| eyre!("missing provider output"))?;
    ensure!(
        d.interactions.len() == 2 && key.params.width.common_main == compress + 1,
        "unexpected K provider layout"
    );
    for (x, bus, output_len, mult) in [
        (&d.interactions[0], Bus::Permute, 16, permute),
        (&d.interactions[1], Bus::Compress, 8, compress),
    ] {
        let nodes = &d.constraints.nodes;
        ensure!(
            x.bus_index == bus.index()
                && x.count_weight == 0
                && x.message.len() == 16 + output_len
                && matches!(nodes[x.count], Node::Neg { idx, .. } if is_cur(&nodes[idx], mult)),
            "unexpected K provider register on {bus:?}"
        );
        for (&idx, col) in x
            .message
            .iter()
            .zip((input..input + 16).chain(output..output + output_len))
        {
            ensure!(
                is_cur(&nodes[idx], col),
                "unexpected {bus:?} provider column {col}"
            );
        }
    }
    ensure!(
        !key.is_required && !key.params.need_rot && key.params.num_public_values == 0,
        "unexpected K provider shape"
    );
    Ok(())
}

/// A compression message is affine in the source row. Compare coefficients
/// after group column relabeling and specialization of the member's valid flag.
#[derive(Debug, Default, PartialEq, Eq)]
struct Affine {
    constant: F,
    terms: BTreeMap<Cell, F>,
}

impl Affine {
    fn variable(cell: Cell) -> Self {
        Self {
            constant: F::ZERO,
            terms: BTreeMap::from([(cell, F::ONE)]),
        }
    }

    fn from_source(e: &E, layout: Option<&[usize]>) -> Result<Self> {
        let cells = RefCell::new(Vec::new());
        let mut expr = Self {
            constant: e.eval(|cell| {
                cells.borrow_mut().push(cell);
                F::ZERO
            }),
            terms: BTreeMap::new(),
        };
        let mut cells = cells.into_inner();
        cells.sort_unstable();
        cells.dedup();
        for cell in cells {
            let coefficient = e.eval(|x| F::from_bool(x == cell)) - expr.constant;
            if coefficient != F::ZERO {
                expr.terms.insert(cell, coefficient);
            }
        }
        if let Some(layout) = layout {
            let mut mapped = Self {
                constant: expr.constant,
                terms: BTreeMap::new(),
            };
            for (cell, coefficient) in expr.terms {
                match cell {
                    Cell::Local(0) => mapped.constant += coefficient,
                    Cell::Local(i) => {
                        *mapped.terms.entry(Cell::Local(layout[i])).or_default() += coefficient
                    }
                    _ => return Err(eyre!("nonlocal compression input in selector group")),
                }
            }
            mapped.terms.retain(|_, x| *x != F::ZERO);
            return Ok(mapped);
        }
        Ok(expr)
    }

    fn add_scaled(mut self, rhs: Self, scale: F) -> Self {
        self.constant += rhs.constant * scale;
        for (cell, coefficient) in rhs.terms {
            *self.terms.entry(cell).or_default() += coefficient * scale;
        }
        self.terms.retain(|_, x| *x != F::ZERO);
        self
    }

    fn from_dag(nodes: &[Node<F>], root: usize) -> Result<Self> {
        let go = |i| Self::from_dag(nodes, i);
        Ok(match nodes[root] {
            Node::Constant(constant) => Self {
                constant,
                terms: BTreeMap::new(),
            },
            Node::Variable(v) => Self::variable(match v.entry {
                Entry::Main {
                    part_index: 0,
                    offset: 0,
                } => Cell::Local(v.index),
                Entry::Main {
                    part_index: 0,
                    offset: 1,
                } => Cell::Next(v.index),
                Entry::Public => Cell::Public(v.index),
                _ => return Err(eyre!("unsupported compression variable {v:?}")),
            }),
            Node::Add {
                left_idx,
                right_idx,
                ..
            } => go(left_idx)?.add_scaled(go(right_idx)?, F::ONE),
            Node::Sub {
                left_idx,
                right_idx,
                ..
            } => go(left_idx)?.add_scaled(go(right_idx)?, -F::ONE),
            Node::Neg { idx, .. } => Self::default().add_scaled(go(idx)?, -F::ONE),
            Node::Mul {
                left_idx,
                right_idx,
                ..
            } => {
                let left = go(left_idx)?;
                let right = go(right_idx)?;
                if left.terms.is_empty() {
                    Self::default().add_scaled(right, left.constant)
                } else {
                    ensure!(right.terms.is_empty(), "nonaffine K compression message");
                    Self::default().add_scaled(left, right.constant)
                }
            }
            _ => return Err(eyre!("unexpected selector in K compression message")),
        })
    }
}

fn factors(node: &Node<F>) -> Option<(usize, usize)> {
    match *node {
        Node::Mul {
            left_idx,
            right_idx,
            ..
        } => Some((left_idx, right_idx)),
        _ => None,
    }
}

/// Check the actual boolean constraint on a request's positive multiplicity.
/// For a group this is either the selector itself or the selector times a
/// boolean expression checked under that selector.
fn check_request_count(key: &AirKey, root: usize, member: Option<usize>) -> Result<()> {
    let dag = &key.symbolic_constraints.constraints;
    let nodes = &dag.nodes;
    let (selector, count) = if let Some(member) = member {
        if is_cur(&nodes[root], member) {
            (None, root)
        } else {
            let (selector, count) = factors(&nodes[root])
                .ok_or_else(|| eyre!("missing compression request selector"))?;
            ensure!(
                is_cur(&nodes[selector], member),
                "wrong compression request selector"
            );
            // A gated boolean check only constrains the inner count on
            // selected rows. The selector itself must be a bit on every row.
            check_request_count(key, selector, None)
                .wrap_err("missing boolean constraint on compression group selector")?;
            (Some(selector), count)
        }
    } else {
        (None, root)
    };
    let mut minus_one = Affine::from_dag(nodes, count)?;
    minus_one.constant -= F::ONE;
    let checked = dag.constraint_idx.iter().copied().any(|constraint| {
        let product = if let Some(selector) = selector {
            let Some((gate, product)) = factors(&nodes[constraint]) else {
                return false;
            };
            if gate != selector {
                return false;
            }
            product
        } else {
            constraint
        };
        let Some((left, right)) = factors(&nodes[product]) else {
            return false;
        };
        left == count && Affine::from_dag(nodes, right).is_ok_and(|rhs| rhs == minus_one)
    });
    ensure!(
        checked,
        "missing boolean constraint on compression request multiplicity"
    );
    Ok(())
}

/// Each application compression has eight contiguous witness columns. Check
/// its raw output (with feed-forward removed) against the actual register.
fn check_requests(table: Option<&Table>, key: &AirKey, air: usize) -> Result<usize> {
    let d = &key.symbolic_constraints;
    let nodes = &d.constraints.nodes;
    let mut expected = Vec::new();
    if let Some(table) = table {
        let members: Vec<_> = match table {
            Table::Single(spec) => vec![(spec.as_ref(), None)],
            Table::Group(group) => group
                .members()
                .iter()
                .enumerate()
                .map(|(i, member)| (member, Some((i, group.member_columns(i)))))
                .collect(),
        };
        for (spec, group_member) in members {
            let layout = group_member.map(|(_, columns)| columns);
            for (col, column) in spec.columns().iter().enumerate() {
                let Column::Compress(inputs, 0) = column else {
                    continue;
                };
                for limb in 0..8 {
                    ensure!(
                        matches!(spec.columns().get(col + limb),
                            Some(Column::Compress(other, i)) if *i == limb && Arc::ptr_eq(other, inputs)),
                        "K AIR {air}: inconsistent compression column sequence"
                    );
                }
                let output =
                    std::array::from_fn::<_, 8, _>(|i| layout.map_or(col + i, |map| map[col + i]));
                expected.push((inputs, group_member, output));
            }
        }
    }
    let mut slots = d
        .interactions
        .iter()
        .enumerate()
        .filter(|(_, x)| x.bus_index == Bus::Compress.index());
    for (inputs, group_member, outputs) in &expected {
        let (slot, x) = slots
            .next()
            .ok_or_else(|| eyre!("K AIR {air}: missing compression request"))?;
        ensure!(
            x.count_weight == 1
                && x.message.len() == 24
                && !matches!(nodes[x.count], Node::Neg { .. }),
            "K AIR {air} register {slot}: unexpected compression count or arity"
        );
        if let (Some(Table::Group(group)), Some((member, _))) = (table, group_member) {
            ensure!(
                group.interaction_member(slot) == *member,
                "K AIR {air} register {slot}: unexpected compression register member"
            );
        }
        check_request_count(key, x.count, group_member.map(|(member, _)| member))
            .wrap_err_with(|| format!("K AIR {air} register {slot}"))?;
        let layout = group_member.map(|(_, columns)| columns);
        for (limb, &out) in outputs.iter().enumerate() {
            let left = Affine::from_source(&inputs.0[limb], layout)?;
            let right = Affine::from_source(&inputs.1[limb], layout)?;
            let raw = Affine::variable(Cell::Local(out))
                .add_scaled(Affine::from_source(&inputs.0[limb], layout)?, -F::ONE);
            for (root, expression) in [
                (x.message[limb], left),
                (x.message[8 + limb], right),
                (x.message[16 + limb], raw),
            ] {
                ensure!(
                    Affine::from_dag(nodes, root)? == expression,
                    "K AIR {air} register {slot}: unexpected compression message limb {limb}"
                );
            }
        }
    }
    ensure!(
        slots.next().is_none(),
        "K AIR {air}: extra compression register"
    );
    ensure!(
        d.interactions
            .iter()
            .all(|x| x.bus_index != Bus::Permute.index()),
        "K AIR {air}: Permute register outside provider"
    );
    Ok(expected.len())
}

/// Little-endian base 32 with a continuation bit, using a printable ASCII digit
/// for each six bits. Lean decodes this exact stream to the frozen Expr type.
fn nat(out: &mut String, mut n: usize) {
    while n >= 32 {
        out.push(char::from(ALPHABET[(n & 31) + 32]));
        n >>= 5;
    }
    out.push(char::from(ALPHABET[n]));
}

fn encode_air(key: &AirKey, air: usize) -> Result<String> {
    let d = &key.symbolic_constraints;
    let nodes = &d.constraints.nodes;
    let mut out = String::new();
    nat(&mut out, air);
    nat(&mut out, nodes.len());
    for (i, node) in nodes.iter().enumerate() {
        ensure!(
            references(node).iter().all(|&j| j < i),
            "K AIR {air}: forward edge at node {i}"
        );
        let (tag, args): (_, &[_]) = match *node {
            Node::Constant(x) => (0, &[x.as_canonical_u32() as usize]),
            Node::Variable(v) => match v.entry {
                Entry::Main {
                    part_index: 0,
                    offset: 0,
                } if v.index < key.params.width.common_main => (1, &[v.index]),
                Entry::Main {
                    part_index: 0,
                    offset: 1,
                } if key.params.need_rot && v.index < key.params.width.common_main => {
                    (2, &[v.index])
                }
                Entry::Public if v.index < key.params.num_public_values => (3, &[v.index]),
                _ => {
                    return Err(eyre!(
                        "K AIR {air}: unsupported variable at node {i}: {v:?}"
                    ))
                }
            },
            Node::IsFirstRow => (4, &[]),
            Node::IsLastRow => (5, &[]),
            Node::IsTransition => (6, &[]),
            Node::Add {
                left_idx,
                right_idx,
                ..
            } => (7, &[left_idx, right_idx]),
            Node::Sub {
                left_idx,
                right_idx,
                ..
            } => (8, &[left_idx, right_idx]),
            Node::Mul {
                left_idx,
                right_idx,
                ..
            } => (9, &[left_idx, right_idx]),
            Node::Neg { idx, .. } => (10, &[idx]),
        };
        nat(&mut out, tag);
        for &arg in args {
            nat(&mut out, arg);
        }
    }
    let roots = |out: &mut String, indices: &[usize]| -> Result<()> {
        nat(out, indices.len());
        for &r in indices {
            ensure!(r < nodes.len(), "K AIR {air}: missing expression {r}");
            nat(out, r);
        }
        Ok(())
    };
    roots(&mut out, &d.constraints.constraint_idx)?;
    nat(&mut out, d.interactions.len());
    for x in &d.interactions {
        nat(&mut out, usize::from(x.bus_index));
        nat(&mut out, x.count_weight as usize);
        ensure!(
            x.count < nodes.len(),
            "K AIR {air}: missing count expression"
        );
        nat(&mut out, x.count);
        roots(&mut out, &x.message)?;
    }
    Ok(out)
}

/// Independent evaluation of the production DAG. A small checksum covers the
/// ordered constraints, bus IDs, weights, signed counts and message limbs.
fn samples(key: &AirKey) -> u64 {
    let d = &key.symbolic_constraints;
    let width = key.params.width.common_main;
    let mut checksum = 0u64;
    let mut word = |n| checksum = (48271 * checksum + n) % 2147483647;
    for (first, last) in [(true, false), (false, false), (false, true)] {
        let cur = (0..width).map(|i| F::from_usize(i + 1)).collect::<Vec<_>>();
        let next = (0..width)
            .map(|i| -F::from_usize(i + 2))
            .collect::<Vec<_>>();
        let pv = (0..key.params.num_public_values)
            .map(|i| F::from_usize(37 * i + 11))
            .collect::<Vec<_>>();
        let values = vlean_prove::kernel::interactions::eval_all(
            &d.constraints.nodes,
            &cur,
            &next,
            &pv,
            first,
            last,
        );
        let value = |i: usize| u64::from(values[i].as_canonical_u32());
        word(d.constraints.constraint_idx.len() as u64);
        for &root in &d.constraints.constraint_idx {
            word(value(root));
        }
        word(d.interactions.len() as u64);
        for x in &d.interactions {
            word(u64::from(x.bus_index));
            word(u64::from(x.count_weight));
            word(value(x.count));
            word(x.message.len() as u64);
            for &root in &x.message {
                word(value(root));
            }
        }
    }
    checksum
}

fn header(out: &mut String, imports: &str) -> Result<()> {
    writeln!(
        out,
        "/- Generated by `{COMMAND} OUTPUT_DIRECTORY`. -/\n{imports}\n\nset_option autoImplicit false\nnamespace VLean.K.Generated\n"
    )?;
    Ok(())
}

pub(super) fn export(dir: &Path) -> Result<()> {
    let kernel = KernelCircuit::new();
    let engine = Engine::new(app_params_with_100_bits_security(24));
    let (_, vk) = kernel.keygen(&engine);
    let pins: serde_json::Value = serde_json::from_str(include_str!(
        "../../tests/join/tests/production_key_pins.json"
    ))?;
    ensure!(
        serde_json::json!(vlean_hash::to_u32s(&vk.pre_hash)) == pins["K"]["pre_hash"],
        "K pre-hash differs from the production pin"
    );
    let link = vlean_link::LinkKey::new(Arc::new(vk))?;
    let pin = link.kernel_pin();
    ensure!(
        serde_json::json!(vlean_hash::to_u32s(&pin.cached_commit)) == pins["K"]["cache"],
        "K cache differs from the production pin"
    );
    let vk = link.kernel();
    let airs = &vk.inner.per_air;
    let provider = kernel.tables().len() + 2;
    ensure!(airs.len() == provider + 1, "unexpected K AIR inventory");
    check_provider(&airs[provider])?;

    let params = &vk.inner.params;
    let max_log = params.log_stacked_height();
    let stock_limit = 1u64
        .checked_shl(max_log as u32)
        .ok_or_else(|| eyre!("K maximum height overflows"))?;
    ensure!(
        params.l_skip <= max_log && stock_limit < u64::from(F::ORDER_U32),
        "unsupported K height bound"
    );
    let mut shapes = String::new();
    let mut modules = Vec::new();
    let mut request_slots = 0;
    let mut checksums = Vec::new();
    for (i, a) in airs.iter().enumerate() {
        let w = &a.params.width;
        ensure!(
            a.preprocessed_data.is_none()
                && w.preprocessed.is_none()
                && w.cached_mains.is_empty()
                && w.common_main > 0
                && a.is_required
                    == matches!(i, RANGE16_AIR | RANGE12_AIR | IMPORTS_AIR | EXPORTS_AIR)
                && a.params.num_public_values
                    == if matches!(i, IMPORTS_AIR | EXPORTS_AIR) {
                        8
                    } else {
                        0
                    },
            "unsupported K shape at AIR {i}"
        );
        let close = if i == provider { "]" } else { "," };
        writeln!(
            shapes,
            "  ⟨{}, {}, [], {}, {}⟩{close} -- {i} {}",
            a.is_required,
            w.common_main,
            a.params.num_public_values,
            a.params.need_rot,
            kernel
                .air_name(i)
                .ok_or_else(|| eyre!("missing AIR name {i}"))?
        )?;
        if i == provider {
            break;
        }
        request_slots +=
            check_requests(i.checked_sub(2).and_then(|j| kernel.tables().get(j)), a, i)?;
        if i % AIRS_PER_MODULE == 0 {
            let mut out = String::new();
            header(&mut out, "")?;
            writeln!(
                out,
                "def data{} : Array (Array String) := #[",
                modules.len()
            )?;
            modules.push(out);
        }
        let out = modules.last_mut().expect("AIR data module");
        writeln!(out, "  #[ -- {i} {}", kernel.air_name(i).unwrap())?;
        let encoded = encode_air(a, i)?;
        checksums.push(samples(a));
        for chunk in encoded.as_bytes().chunks(STRING_CHUNK) {
            writeln!(out, "    \"{}\",", std::str::from_utf8(chunk)?)?;
        }
        writeln!(out, "  ],")?;
    }
    let mut out = String::new();
    let imports = std::iter::once("import Proof.K.Encoding".to_owned())
        .chain((0..modules.len()).map(|i| format!("import Proof.K.Data{i}")))
        .collect::<Vec<_>>()
        .join("\n");
    header(&mut out, &imports)?;
    writeln!(
        out,
        "open VLean.Swirl\n\ndef shapes : List AirShape := [\n{shapes}"
    )?;
    writeln!(out, "def limits : List HeightLimit := [")?;
    for limit in &vk.inner.trace_height_constraints {
        ensure!(
            limit.coefficients.len() == airs.len()
                && limit
                    .coefficients
                    .iter()
                    .map(|&x| u64::from(x))
                    .sum::<u64>()
                    .checked_mul(stock_limit)
                    .is_some(),
            "unsupported K height limit"
        );
        writeln!(out, "  ⟨{:?}, {}⟩,", limit.coefficients, limit.threshold)?;
    }
    let data = (0..modules.len())
        .map(|i| format!("data{i}"))
        .collect::<Vec<_>>()
        .join(" ++ ");
    writeln!(
        out,
        "]\n\ndef compressBus : Nat := {}",
        Bus::Compress.index()
    )?;
    writeln!(out, "def providerAir : Nat := {provider}")?;
    writeln!(out, "def compressionRequestSlots : Nat := {request_slots}")?;
    writeln!(out, "def sampleChecksums : List Nat := [")?;
    for chunk in checksums.chunks(12) {
        let line = chunk
            .iter()
            .map(u64::to_string)
            .collect::<Vec<_>>()
            .join(", ");
        writeln!(out, "  {line},")?;
    }
    writeln!(out, "]\n")?;
    writeln!(
        out,
        "def decodeCircuit (slots : Nat → Array SetupSlot) : Option OracleCircuit := do
  let airs ← decodeAirs ({data}) slots
  guard (airs.length == providerAir)
  return {{
    circuit := ⟨shapes, airs, {}, {max_log}, {}, limits⟩
    compressBus := compressBus
    stockLimit := {stock_limit}
  }}
\n/-- Concrete K literals, with only the final Poseidon2 provider omitted. -/
def concreteCircuit : Option OracleCircuit := decodeCircuit (fun _ => #[])
\nend VLean.K.Generated",
        params.l_skip, params.w_stack
    )?;
    let (inventory, slots) = literals::inventory(&kernel, &airs[..provider])?;
    fs::create_dir_all(dir)?;
    for (i, mut module) in modules.into_iter().enumerate() {
        writeln!(module, "]\n\nend VLean.K.Generated")?;
        fs::write(dir.join(format!("Data{i}.lean")), module)?;
    }
    fs::write(dir.join("Generated.lean"), out)?;
    fs::write(dir.join("LiteralInventory.md"), inventory)?;
    fs::write(dir.join("CandidateSlots.lean"), slots)?;
    Ok(())
}
