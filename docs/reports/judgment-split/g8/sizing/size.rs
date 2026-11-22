// Diagnostic module inside an isolated copy of the host witness generator.
// Reuse the ordinary witness and VK. Retain one dense AIR at a time.
use super::*;
use p3_matrix::Matrix;
use std::collections::HashMap;

#[derive(Default)]
pub(super) struct CountRows {
    keep: FxHashSet<String>,
    heights: BTreeMap<String, usize>,
    packed: BTreeMap<String, Packed>,
}

#[derive(Default)]
struct Packed {
    // Usually every row has the same keys. Allow sparse and varying rows.
    key_ids: FxHashMap<String, u16>,
    keys: Vec<String>,
    data: Vec<(u16, F)>,
    ends: Vec<usize>,
}

impl Packed {
    fn push(&mut self, input: Inputs) {
        for (key, value) in input {
            let id = *self.key_ids.entry(key).or_insert_with_key(|key| {
                self.keys.push(key.clone());
                u16::try_from(self.keys.len() - 1).expect("field count")
            });
            self.data.push((id, value));
        }
        self.ends.push(self.data.len());
    }

    fn unpack(self) -> Vec<Inputs> {
        let mut start = 0;
        self.ends
            .into_iter()
            .map(|end| {
                let row = self.data[start..end]
                    .iter()
                    .map(|&(k, v)| (self.keys[k as usize].clone(), v))
                    .collect();
                start = end;
                row
            })
            .collect()
    }
}

pub(super) fn ordinary(name: &str) -> bool {
    // The production witness edits these four tables after insertion.
    matches!(
        name,
        "imports" | "slot-store" | "axiom-set-store" | "axiom-subset"
    )
}

impl CountRows {
    pub(super) fn capture(&mut self, name: &str, input: Inputs) {
        *self.heights.entry(name.to_owned()).or_default() += 1;
        if self.keep.contains(name) {
            self.packed.entry(name.to_owned()).or_default().push(input);
        }
    }
}

fn sizing_bus(bus: u16) -> bool {
    [
        Bus::AbstractionScope,
        Bus::AxiomUnion,
        Bus::AxiomSubset,
        Bus::Compress,
    ]
    .into_iter()
    .any(|b| b.index() == bus)
}

fn auxiliary(name: &str) -> bool {
    matches!(name, "abstraction-scope" | "axiom-union" | "axiom-subset")
}

fn members(table: &Table) -> Vec<&str> {
    match table {
        Table::Single(s) => vec![s.name.as_str()],
        Table::Group(g) => g.members().iter().map(|s| s.name.as_str()).collect(),
    }
}

struct Layout<'a> {
    circuit: &'a KernelCircuit,
    vk: &'a MultiStarkVerifyingKey<SC>,
    messages: HashMap<u16, FxHashSet<Vec<F>>>,
    rows: Vec<(String, usize, usize)>,
}

impl Layout<'_> {
    fn read(&mut self, witness: &mut Witness, idx: usize) {
        let table = &self.circuit.tables[idx - 2];
        let members = members(table);
        let heights = &witness.sizing.as_ref().unwrap().heights;
        let n = members
            .iter()
            .map(|&m| {
                if ordinary(m) {
                    witness.rows.get(m).map_or(0, Vec::len)
                } else {
                    heights.get(m).copied().unwrap_or(0)
                }
            })
            .sum::<usize>();
        if n == 0 {
            return;
        }
        let height = height(n);
        let width = self.vk.inner.per_air[idx].params.width.common_main;
        self.rows.push((table.name().to_owned(), height, width));
        let dag = &self.vk.inner.per_air[idx].symbolic_constraints;
        let wanted: Vec<_> = dag
            .interactions
            .iter()
            .filter(|i| i.count_weight == 1 && sizing_bus(i.bus_index))
            .collect();
        if wanted.is_empty() {
            return;
        }
        for &member in &members {
            if let Some(packed) = witness.sizing.as_mut().unwrap().packed.remove(member) {
                assert!(witness
                    .rows
                    .insert(member.to_owned(), packed.unpack())
                    .is_none());
            }
        }
        let t = witness.table_trace(table).unwrap();
        assert_eq!((t.matrix.height(), t.matrix.width), (height, width));
        for member in members {
            witness.rows.remove(member);
        }
        let matrix = t.matrix.values;
        for i in 0..height {
            let j = (i + 1) % height;
            let vals = interactions::eval_all(
                &dag.constraints.nodes,
                &matrix[i * width..(i + 1) * width],
                &matrix[j * width..(j + 1) * width],
                &t.public_values,
                i == 0,
                i + 1 == height,
            );
            for interaction in &wanted {
                if vals[interaction.count] != F::ZERO {
                    let msg = interaction.message.iter().map(|&m| vals[m]).collect();
                    self.messages
                        .entry(interaction.bus_index)
                        .or_default()
                        .insert(msg);
                }
            }
        }
    }

    fn take(&mut self, bus: Bus) -> Vec<Vec<F>> {
        self.messages
            .remove(&bus.index())
            .unwrap_or_default()
            .into_iter()
            .collect()
    }
}

pub fn measure(
    circuit: &KernelCircuit,
    vk: &MultiStarkVerifyingKey<SC>,
    source: Certificate,
) -> Result<Vec<(String, usize, usize)>> {
    let mut cert = normalize::certificate(source)?;
    let hashes = Hashes::build(&cert)?;
    let mut collector = CountRows::default();
    for (t, table) in circuit.tables.iter().enumerate() {
        if vk.inner.per_air[t + 2]
            .symbolic_constraints
            .interactions
            .iter()
            .any(|i| i.count_weight == 1 && sizing_bus(i.bus_index))
        {
            collector
                .keep
                .extend(members(table).into_iter().map(str::to_owned));
        }
    }
    let mut w = Witness {
        sizing: Some(collector),
        ..Default::default()
    };
    let sets = w.axiom_sets(&cert, &hashes)?;
    w.stores(&cert, &hashes)?;
    w.rules(&cert, &sets, &hashes)?;
    w.boundaries(&cert, &hashes)?;
    drop(hashes);
    // The remaining host calculations use expression-array prefixes and the
    // recorded axiom sets. Release the original rule and expression heap.
    drop(std::mem::take(&mut cert.rules));
    drop(std::mem::take(&mut cert.stores.expressions.rows));
    let mut layout = Layout {
        circuit,
        vk,
        rows: vec![(
            "range16".into(),
            65536,
            vk.inner.per_air[0].params.width.common_main,
        )],
        messages: HashMap::new(),
    };
    for (i, table) in circuit.tables.iter().enumerate() {
        if !auxiliary(table.name()) {
            layout.read(&mut w, i + 2);
        }
    }
    w.scopes(&cert, layout.take(Bus::AbstractionScope))?;
    w.unions(layout.take(Bus::AxiomUnion));
    for name in ["abstraction-scope", "axiom-union"] {
        layout.read(&mut w, circuit.locate(name).unwrap().0);
    }
    w.subsets(layout.take(Bus::AxiomSubset))?;
    layout.read(&mut w, circuit.locate("axiom-subset").unwrap().0);
    let inputs: FxHashSet<_> = layout
        .take(Bus::Compress)
        .into_iter()
        .map(|m| m[..16].to_vec())
        .collect();
    if !inputs.is_empty() {
        layout.rows.push((
            "poseidon2".into(),
            height(inputs.len()),
            vk.inner.per_air[1].params.width.common_main,
        ));
    }
    layout.rows.sort();
    Ok(layout.rows)
}
