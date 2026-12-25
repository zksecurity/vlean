//! Sweep the two PhaseA fixtures and InitSelected: eight expression-2 rows, two live rows each
//! of inst-app, red-app and red-beta, one inst-app padding row, and six positions per range table.
//! Try the original value plus one, zero, and 2^30 + 7 in each cell, skipping unchanged values.
use super::{emit, nested::Mutations, rule_rows, BATCHES, F};
use p3_field::PrimeCharacteristicRing;
use std::collections::HashMap;
use vlean_circuit::store::{APP, CONST, FVAR, LAM, PI};
use vlean_prove::kernel::interactions::{eval_all, Traces};

fn maximum_tied(row: &[F], col: usize) -> bool {
    let limb = (col - 143) / 4;
    let rhs = row[136 + limb] - if limb == 0 { row[142] } else { F::ZERO };
    row[128 + limb] == rhs
}

// Four active-path exceptions. The fixture fixes the column layout.
fn active_exception(label: &str, col: usize, replacement: F, row: &[F]) -> bool {
    match (label, col) {
        // The selected kind has difference zero, so its inverse is arbitrary.
        ("FVAR", 24)
        | ("CONST", 61)
        | ("APP", 112)
        | ("LAM-closed" | "LAM-open", 115)
        | ("PI-closed" | "PI-open", 118) => true,
        // APP disables both binder zero-test equations.
        ("APP", 140 | 141) => true,
        // A closed body's zero bound leaves the binder inverse arbitrary.
        ("LAM-closed" | "PI-closed", 141) => true,
        // Either boolean selector proves the same maximum exactly at a tie.
        ("APP" | "LAM-open" | "LAM-closed" | "PI-open" | "PI-closed", 143 | 147 | 151) => {
            maximum_tied(row, col) && (replacement == F::ZERO || replacement == F::ONE)
        }
        _ => false,
    }
}

// These inactive paths have zero lookup counts, and the cell contributes nothing to active equations.
// Some are operands of an ungated product with a zero cofactor on this row,
// e.g. choose in choose*(a-b) at an inactive tie. Other product cells stay fixed.
fn inactive_exception(label: &str, col: usize, row: &[F]) -> bool {
    if matches!(label, "CONST" | "FVAR" | "PAD")
        && matches!(col, 143 | 147 | 151)
        && !maximum_tied(row, col)
    {
        return false;
    }
    match label {
        "APP" | "LAM-closed" | "LAM-open" | "PI-open" | "PI-closed" => {
            matches!(col, 26..=59 | 63..=110 | 157 | 159)
        }
        "CONST" => {
            matches!(col, 26..=59 | 120..=127 | 131..=135 | 139..=141 | 143 | 145..=147 | 149..=151 | 153..=154 | 157 | 161..=162)
        }
        "FVAR" => {
            matches!(col, 63..=110 | 120..=127 | 130..=135 | 138..=141 | 143 | 145..=147 | 149..=150 | 153..=154 | 159 | 161..=162)
        }
        // Padding disables kind and lookup gates; only unconditional products and flags still bind cells.
        "PAD" => {
            matches!(col, 1 | 3..=24 | 26..=61 | 63..=112 | 114..=115 | 117..=118 | 120..=127 | 131..=135 | 139..=141 | 143 | 145..=147 | 149..=151 | 153..=154 | 156..=157 | 159 | 161..=162)
        }
        "inst-app padding" => matches!(col, 1..=26),
        _ => false,
    }
}

pub(super) fn sweep(m: &Mutations, traces: &Traces, air: usize, r: usize, label: &str) {
    let trace = traces[air].as_ref().unwrap();
    let width = trace.matrix.width;
    let height = trace.matrix.values.len() / width;
    let row = |i: usize| &trace.matrix.values[i * width..(i + 1) * width];
    let dag = &m.vk.inner.per_air[air].symbolic_constraints;
    let eval = |i: usize, local: &[F], next: &[F]| {
        eval_all(
            &dag.constraints.nodes,
            local,
            next,
            &trace.public_values,
            i == 0,
            i + 1 == height,
        )
    };
    let prev = (r + height - 1) % height;
    let next = (r + 1) % height;
    let before = [eval(prev, row(prev), row(r)), eval(r, row(r), row(next))];
    for col in 0..width {
        for value in [row(r)[col] + F::ONE, F::ZERO, F::from_u32((1 << 30) + 7)] {
            if value == row(r)[col] {
                continue;
            }
            let mut mutated = row(r).to_vec();
            mutated[col] = value;
            let after = [
                eval(prev, row(prev), &mutated),
                eval(r, &mutated, row(next)),
            ];
            let mut delta = HashMap::new();
            let local_ok = after.iter().all(|v| {
                dag.constraints
                    .constraint_idx
                    .iter()
                    .all(|&k| v[k] == F::ZERO)
            });
            let allowed = active_exception(label, col, value, row(r))
                || inactive_exception(label, col, row(r));
            if !local_ok {
                assert!(
                    !allowed,
                    "local constraint rejects allowed {label} row {r} column {col} set to {value}"
                );
                continue;
            }
            for (windows, sign) in [(&before, -F::ONE), (&after, F::ONE)] {
                for v in windows {
                    for ix in &dag.interactions {
                        if v[ix.count] != F::ZERO {
                            let msg: Vec<_> = ix.message.iter().map(|&k| v[k]).collect();
                            *delta.entry((ix.bus_index, msg)).or_insert(F::ZERO) +=
                                sign * v[ix.count];
                        }
                    }
                }
            }
            assert_eq!(
                delta.values().all(|&count| count == F::ZERO),
                allowed,
                "bus balance for {label} row {r} column {col} set to {value}"
            );
        }
    }
}

#[test]
fn single_cell_mutations_stay_within_reviewed_exceptions() {
    let m = Mutations::new();
    let fixture = |i: usize| m.honest(&emit(BATCHES[i].1, BATCHES[i].2));
    let phase = fixture(0);
    let init = fixture(2);
    let (air, _) = m.circuit.locate("expression-2").unwrap();
    let vlean_circuit::Table::Single(spec) = &m.circuit.tables()[air - 2] else {
        unreachable!()
    };
    let kind = spec.input_column("kind").unwrap();
    // Sharing a binder can move the first occurrence of an expression.
    // Select the same eight cases by their active constraints.
    for (traces, label, k) in [
        (&phase, "APP", APP),
        (&phase, "CONST", CONST),
        (&phase, "FVAR", FVAR),
        (&init, "LAM-closed", LAM),
        (&phase, "LAM-open", LAM),
        (&phase, "PAD", 0),
        (&phase, "PI-closed", PI),
        (&phase, "PI-open", PI),
    ] {
        let t = traces[air].as_ref().unwrap();
        let width = t.matrix.width;
        assert_eq!(width, 166);
        let r = t
            .matrix
            .values
            .chunks_exact(width)
            .position(|row| {
                if label == "PAD" {
                    return row[0] == F::ZERO;
                }
                row[0] == F::ONE
                    && row[kind] == F::from_u32(k)
                    && (!matches!(k, LAM | PI)
                        || (row[136] == F::ZERO) == label.ends_with("closed"))
            })
            .unwrap_or_else(|| panic!("missing expression-2 fixture for {label}"));
        sweep(&m, traces, air, r, label);
    }
    let imports = fixture(1);
    for rule in ["inst-app", "red-app", "red-beta"] {
        let (air, _) = m.circuit.locate(rule).unwrap();
        let traces = [&phase, &imports, &init]
            .into_iter()
            .find(|ts| ts[air].is_some() && !rule_rows(&m.circuit, ts, rule).1.is_empty())
            .unwrap();
        let (_, rows) = rule_rows(&m.circuit, traces, rule);
        for &r in &rows[..2] {
            sweep(&m, traces, air, r, rule);
        }
    }
    // A compact fixture may fill its entire table. Find an actual padding
    // row emitted by the prover and check every cell before mutating it.
    let (air, _) = m.circuit.locate("inst-app").unwrap();
    let (traces, r) = [&phase, &imports, &init]
        .into_iter()
        .find_map(|ts| {
            let t = ts[air].as_ref()?;
            assert_eq!(t.matrix.width, 28);
            let mut rows = t.matrix.values.chunks_exact(t.matrix.width);
            let r = rows.position(|row| row[0] == F::ZERO)?;
            assert!(t.matrix.values[r * t.matrix.width..]
                .iter()
                .all(|&x| x == F::ZERO));
            Some((ts, r))
        })
        .expect("an inst-app fixture with padding");
    sweep(&m, traces, air, r, "inst-app padding");
    for air in [vlean_circuit::RANGE16_AIR, vlean_circuit::RANGE12_AIR] {
        let t = phase[air].as_ref().unwrap();
        let h = t.matrix.values.len() / 2;
        let busy = t
            .matrix
            .values
            .as_chunks::<2>()
            .0
            .iter()
            .position(|row| row[1] != F::ZERO)
            .unwrap();
        for r in [0, 1, busy, h / 2, h - 2, h - 1] {
            sweep(&m, &phase, air, r, "range");
        }
    }
}
