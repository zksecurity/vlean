//! The range requests of each AIR, compiled from the verifying key for the device interpreter.
use eyre::{bail, ensure, eyre, Result, WrapErr};
use openvm_stark_backend::{
    air_builders::symbolic::{symbolic_variable::Entry, SymbolicExpressionNode},
    keygen::types::MultiStarkVerifyingKey,
    p3_field::PrimeCharacteristicRing,
};
use std::collections::{BTreeSet, HashMap};
use vlean_circuit::{air::Bus, RANGE12_AIR, RANGE16_AIR, SC};
use vlean_hash::F;

/// The range tables in AIR order. Table `k` answers the one-limb requests on `bus`.
pub const TABLES: [(usize, Bus, usize); 2] = [
    (RANGE16_AIR, Bus::Range, 1 << 16),
    (RANGE12_AIR, Bus::Range12, 1 << 12),
];

/// The registers of one row in `cuda/src/kernel_range.cu`.
const MAX_REGISTERS: usize = 8;

/// Two tag bits and an index.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(transparent)]
pub struct Operand(u32);

impl Operand {
    const REGISTER: u32 = 0;
    const LOCAL: u32 = 1;
    const NEXT: u32 = 2;
    const CONSTANT: u32 = 3;

    fn new(tag: u32, index: usize) -> Self {
        assert!(index < 1 << 30, "operand index {index}");
        Self(tag << 30 | index as u32)
    }

    fn register(self) -> Option<usize> {
        (self.0 >> 30 == Self::REGISTER).then_some(self.0 as usize)
    }
}

#[derive(Clone, Copy, Debug)]
#[repr(u32)]
pub enum Code {
    Add,
    Sub,
    Mul,
    /// Add `a` to the multiplicity of value `b` in table `dst`.
    Request,
}

/// `Op` in `cuda/src/kernel_range.cu`.
#[derive(Clone, Copy, Debug)]
#[repr(C)]
pub struct Op {
    pub code: Code,
    /// A register, or the table of a request.
    pub dst: u32,
    pub a: Operand,
    pub b: Operand,
}

/// Straight-line code for the range requests of one row.
#[derive(Default)]
pub struct Program {
    pub ops: Vec<Op>,
    pub constants: Vec<F>,
    /// Requests per row.
    pub requests: usize,
    /// One more than the largest column read.
    pub width: usize,
    registers: usize,
}

/// One program per AIR. It is empty for an AIR without range requests.
pub fn compile(vk: &MultiStarkVerifyingKey<SC>) -> Result<Vec<Program>> {
    vk.inner
        .per_air
        .iter()
        .enumerate()
        .map(|(air, key)| {
            let dag = &key.symbolic_constraints;
            let nodes = &dag.constraints.nodes;
            let mut multiplicities = BTreeSet::new();
            let mut requests = Vec::new();
            for interaction in &dag.interactions {
                if interaction.count_weight == 0 {
                    // A provider counts minus its multiplicity column.
                    let column = match &nodes[interaction.count] {
                        SymbolicExpressionNode::Neg { idx, .. } => match &nodes[*idx] {
                            SymbolicExpressionNode::Variable(v) => v.index,
                            node => bail!("AIR {air}: provider count is minus {node:?}"),
                        },
                        node => bail!("AIR {air}: provider count is {node:?}"),
                    };
                    multiplicities.insert(column);
                } else if let Some(table) = TABLES
                    .iter()
                    .position(|(_, bus, _)| interaction.bus_index == bus.index())
                {
                    ensure!(
                        interaction.count_weight == 1 && interaction.message.len() == 1,
                        "AIR {air}: malformed range request"
                    );
                    requests.push((table, interaction.count, interaction.message[0]));
                }
            }
            Compiler::new(nodes, &requests, multiplicities)
                .compile(&requests)
                .wrap_err_with(|| format!("compile the range requests of AIR {air}"))
        })
        .collect()
}

/// The operands of an arithmetic node.
fn children(node: &SymbolicExpressionNode<F>) -> impl Iterator<Item = usize> {
    use SymbolicExpressionNode::*;
    let (left, right) = match node {
        Add {
            left_idx,
            right_idx,
            ..
        }
        | Sub {
            left_idx,
            right_idx,
            ..
        }
        | Mul {
            left_idx,
            right_idx,
            ..
        } => (Some(*left_idx), Some(*right_idx)),
        Neg { idx, .. } => (Some(*idx), None),
        _ => (None, None),
    };
    left.into_iter().chain(right)
}

struct Compiler<'a> {
    nodes: &'a [SymbolicExpressionNode<F>],
    /// Provider multiplicities, which are assigned after the requests have been counted.
    multiplicities: BTreeSet<usize>,
    /// Reads of each node that are still to be emitted.
    uses: Vec<usize>,
    values: Vec<Option<Operand>>,
    constants: HashMap<F, Operand>,
    free: BTreeSet<usize>,
    program: Program,
}

impl<'a> Compiler<'a> {
    fn new(
        nodes: &'a [SymbolicExpressionNode<F>],
        requests: &[(usize, usize, usize)],
        multiplicities: BTreeSet<usize>,
    ) -> Self {
        let mut uses = vec![0; nodes.len()];
        for &(_, count, value) in requests {
            uses[count] += 1;
            uses[value] += 1;
        }
        // Operands precede their consumers.
        for i in (0..nodes.len()).rev() {
            if uses[i] != 0 {
                children(&nodes[i]).for_each(|child| uses[child] += 1);
            }
        }
        Self {
            nodes,
            multiplicities,
            uses,
            values: vec![None; nodes.len()],
            constants: HashMap::new(),
            free: BTreeSet::new(),
            program: Program::default(),
        }
    }

    /// Each request follows the nodes it is the first to need, which keeps few registers live.
    fn compile(mut self, requests: &[(usize, usize, usize)]) -> Result<Program> {
        for &(table, count, value) in requests {
            let mut missing = BTreeSet::new();
            let mut stack = vec![count, value];
            while let Some(node) = stack.pop() {
                if self.values[node].is_none() && missing.insert(node) {
                    stack.extend(children(&self.nodes[node]));
                }
            }
            for node in missing {
                let operand = self.node(node)?;
                self.values[node] = Some(operand);
            }
            let (a, b) = (self.read(count), self.read(value));
            self.program.ops.push(Op {
                code: Code::Request,
                dst: table as u32,
                a,
                b,
            });
        }
        self.program.requests = requests.len();
        ensure!(
            self.program.registers <= MAX_REGISTERS,
            "{} registers needed, the device has {MAX_REGISTERS}",
            self.program.registers
        );
        Ok(self.program)
    }

    fn node(&mut self, node: usize) -> Result<Operand> {
        use SymbolicExpressionNode::*;
        let (code, a, b) = match &self.nodes[node] {
            Variable(v) => {
                let tag = match v.entry {
                    Entry::Main {
                        part_index: 0,
                        offset: 0,
                    } => Operand::LOCAL,
                    Entry::Main {
                        part_index: 0,
                        offset: 1,
                    } => Operand::NEXT,
                    entry => bail!("a range request reads {entry:?}"),
                };
                ensure!(
                    !self.multiplicities.contains(&v.index),
                    "a range request reads the provider multiplicity in column {}",
                    v.index
                );
                self.program.width = self.program.width.max(v.index + 1);
                return Ok(Operand::new(tag, v.index));
            }
            Constant(value) => return Ok(self.constant(*value)),
            Add {
                left_idx,
                right_idx,
                ..
            } => (Code::Add, self.read(*left_idx), self.read(*right_idx)),
            Sub {
                left_idx,
                right_idx,
                ..
            } => (Code::Sub, self.read(*left_idx), self.read(*right_idx)),
            Mul {
                left_idx,
                right_idx,
                ..
            } => (Code::Mul, self.read(*left_idx), self.read(*right_idx)),
            Neg { idx, .. } => (Code::Sub, self.constant(F::ZERO), self.read(*idx)),
            other => return Err(eyre!("a range request reads {other:?}")),
        };
        let register = self.free.pop_first().unwrap_or(self.program.registers);
        self.program.registers = self.program.registers.max(register + 1);
        self.program.ops.push(Op {
            code,
            dst: register as u32,
            a,
            b,
        });
        Ok(Operand::new(Operand::REGISTER, register))
    }

    /// The operand of a computed node. Its last read frees its register.
    fn read(&mut self, node: usize) -> Operand {
        let operand = self.values[node].expect("operands precede their consumers");
        self.uses[node] -= 1;
        if self.uses[node] == 0 {
            self.free.extend(operand.register());
        }
        operand
    }

    fn constant(&mut self, value: F) -> Operand {
        let constants = &mut self.program.constants;
        *self.constants.entry(value).or_insert_with(|| {
            constants.push(value);
            Operand::new(Operand::CONSTANT, constants.len() - 1)
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use openvm_stark_backend::StarkEngine;
    use openvm_stark_sdk::config::app_params_with_100_bits_security;
    use vlean_circuit::{Engine, KernelCircuit};
    use vlean_gpu_witness::kernel::interactions::{count_table, LookupCounts, Trace};

    /// The device interpreter on the host.
    fn requests(program: &Program, local: &[F], next: &[F], counts: &mut LookupCounts) {
        let mut registers = [F::ZERO; MAX_REGISTERS];
        for op in &program.ops {
            let [a, b] = [op.a, op.b].map(|operand| {
                let index = (operand.0 & ((1 << 30) - 1)) as usize;
                match operand.0 >> 30 {
                    Operand::REGISTER => registers[index],
                    Operand::LOCAL => local[index],
                    Operand::NEXT => next[index],
                    _ => program.constants[index],
                }
            });
            let dst = op.dst as usize;
            match op.code {
                Code::Add => registers[dst] = a + b,
                Code::Sub => registers[dst] = a - b,
                Code::Mul => registers[dst] = a * b,
                Code::Request if a == F::ZERO => {}
                Code::Request => {
                    *counts.entry((TABLES[dst].1.index(), vec![b])).or_default() += a;
                }
            }
        }
    }

    #[test]
    fn programs_match_the_interactions_of_the_production_key() {
        let engine = Engine::new(app_params_with_100_bits_security(24));
        let (_, vk) = KernelCircuit::new().keygen(&engine);
        let programs = compile(&vk).unwrap();
        let mut state = 1u32;
        let mut active = 0;
        for (air, program) in programs.iter().enumerate() {
            let key = &vk.inner.per_air[air];
            let (width, height) = (key.params.width.common_main, 4);
            assert!(program.width <= width);
            // Small values make zero counts, repeated messages and cancellation likely.
            let values: Vec<_> = (0..width * height)
                .map(|_| {
                    state = state.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
                    F::from_u32((state >> 16) % 3)
                })
                .collect();
            let row = |i: usize| &values[i % height * width..][..width];
            let mut actual = LookupCounts::default();
            for i in 0..height {
                requests(program, row(i), row(i + 1), &mut actual);
            }
            let trace = Trace {
                matrix: openvm_stark_backend::p3_matrix::dense::RowMajorMatrix::new(
                    values.clone(),
                    width,
                ),
                public_values: vec![F::ZERO; key.params.num_public_values],
            };
            let mut expected = LookupCounts::default();
            count_table(&vk, air, &trace, &mut expected);
            expected.retain(|(bus, _), _| TABLES.iter().any(|(_, range, _)| *bus == range.index()));
            assert_eq!(actual, expected, "AIR {air}");
            active += usize::from(program.requests != 0);
        }
        assert!(active > 0);
    }
}
