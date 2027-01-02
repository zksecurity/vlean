//! Export only the compression inputs needed to compute the K setup candidates.
//! The concrete result of each compression is used to link the trace and to
//! check the replay. The Lean program receives only the inputs and indices.

use std::{
    collections::{HashMap, HashSet},
    fmt::Write,
    fs,
    io::{BufWriter, Write as _},
    path::Path,
};

use eyre::{ensure, eyre, OptionExt, Result, WrapErr};
use vlean_hash::{
    self as hash,
    setup_trace::{self, Event},
    tag, Digest, F, ZERO,
};
use vlean_verify::{DeclarationIndex, Export};

const CANDIDATES: &str = include_str!("../../../fv/Proof/K/CandidateSlots.lean");
const FIXTURES: [(&str, &[u8]); 4] = [
    (
        "LiteralAdmission",
        include_bytes!("../../../tests/lean/LiteralAdmission.ndjson"),
    ),
    (
        "NatArithmetic",
        include_bytes!("../../../tests/lean/NatArithmetic.ndjson"),
    ),
    (
        "VectorAttach",
        include_bytes!("../../../tests/lean/VectorAttach.ndjson"),
    ),
    (
        "KernelNames",
        include_bytes!("../../../tests/lean/KernelNames.ndjson"),
    ),
];

struct Roots {
    params: Vec<(String, Digest)>,
    reserved_names: Vec<Digest>,
    nat_addresses: [Digest; 15],
}

fn roots() -> Result<Roots> {
    let mut params = Vec::new();
    let [inductive, recursor] =
        [[0, 0, 0], [2, 0, 0]].map(|coordinates| hash::address_fields(&coordinates));
    for (tag, fields) in [
        (tag::LEVEL_ZERO, &[][..]),
        (tag::LEVEL_SUCC, &[]),
        (tag::LEVEL_MAX, &[]),
        (tag::LEVEL_IMAX, &[]),
        (tag::EXPR_SORT, &[]),
        (tag::EXPR_CONST, &[]),
        (tag::EXPR_APP, &[]),
        (tag::EXPR_LAM, &[]),
        (tag::EXPR_PI, &[]),
        (tag::EXPR_LET, &[]),
        (tag::EXPR_SELF, &[0]),
        (tag::NAME_ANON, &[]),
        (tag::NAME_STR, &[3, 114, 101, 99]),
        (tag::IND_SPEC, &[0]),
        (tag::ADDR_MEMBER, inductive.as_slice()),
        (tag::ADDR_MEMBER, recursor.as_slice()),
        (tag::ADDR_FACT, &[]),
        (tag::BLOCK_INTERFACE, &[]),
        (tag::MEMBER_INTERFACES, &[]),
        (tag::INFO_FACT, &[]),
        (tag::REC_RULE, &[0]),
        (tag::REC_RULE, &[1]),
        (tag::AXSET, &[0]),
        (tag::AXSET, &[1]),
        (tag::CORE, &[]),
        (tag::EXPORT_NODE, &[]),
        (tag::EXPORT_EMPTY, &[]),
        (tag::FACT, &[1]),
        (tag::FACT, &[2]),
        (tag::FACT, &[3]),
        (tag::FACT, &[4]),
    ] {
        params.push((
            format!("header {tag} {fields:?}"),
            hash::hash_tagged(tag, fields, &[])?,
        ));
    }
    params.push((
        "name _nested".to_owned(),
        hash::name_str(&hash::name_anon(), "_nested")?,
    ));

    let exports = FIXTURES
        .iter()
        .map(|&(label, bytes)| Export::read(bytes).wrap_err_with(|| format!("{label} fixture")))
        .collect::<Result<Vec<_>>>()?;
    let mut indices: Vec<_> = exports.iter().map(DeclarationIndex::new).collect();
    let mut reserved_names = Vec::new();
    let mut reserved_addresses = HashSet::new();
    let mut canonical_eq = None;
    for pin in hash::reserved::reserved_names() {
        let name = pin.spelling.parse()?;
        let mut errors = Vec::new();
        let resolved = indices
            .iter_mut()
            .zip(FIXTURES)
            .find_map(|(index, (label, _))| match index.hash(&name) {
                Ok(found) => Some(found),
                Err(err) => {
                    errors.push(format!("{label}: {err:#}"));
                    None
                }
            })
            .ok_or_else(|| eyre!("{}: {}", pin.spelling, errors.join("; ")))?;
        let address = resolved.address.digest();
        ensure!(address == pin.address, "reserved address {}", pin.spelling);
        if pin.spelling == "Eq" {
            canonical_eq = Some((pin.name, address, resolved.info.digest()));
        }
        reserved_names.push(pin.name);
        reserved_addresses.insert(address);
        params.push((format!("reserved name {}", pin.spelling), pin.name));
        params.push((format!("reserved address {}", pin.spelling), address));
    }

    // The Rust template reads the concrete Eq pin. Its use of that digest
    // becomes an edge to the Eq address just computed from the kernel export.
    let package = hash::quotient::package();
    let (eq_name, eq_address, eq_info) = canonical_eq.ok_or_eyre("missing canonical Eq")?;
    ensure!(package.eq == eq_address, "canonical Eq address");
    ensure!(
        hash::inductive_info(&eq_name, 1, 2, 1, 1, false, &package.eq_ty)? == eq_info,
        "canonical Eq interface"
    );
    params.push(("Eq type".to_owned(), package.eq_ty));
    let empty = hash::axiom_set(&[])?;
    for (i, member) in package.members.iter().enumerate() {
        for (part, digest) in [
            ("name", member.name),
            ("type", member.ty),
            ("address", member.hashes.address),
            ("info", member.hashes.info),
            (
                "core",
                hash::core(&member.hashes.address, &member.hashes.info, &empty),
            ),
        ] {
            params.push((format!("quotient {i} {part}"), digest));
        }
    }

    let nat_addresses = hash::reserved::nat_primitive_addresses();
    ensure!(
        nat_addresses.iter().all(|d| reserved_addresses.contains(d)),
        "unresolved Nat primitive address"
    );
    for digests in [reserved_names.as_slice(), nat_addresses.as_slice()] {
        let mut first_limbs = HashSet::new();
        ensure!(
            digests.iter().all(|d| first_limbs.insert(d[0])),
            "concrete selector has a first-limb collision"
        );
    }
    Ok(Roots {
        params,
        reserved_names,
        nat_addresses,
    })
}

struct Trace {
    literals: HashSet<Digest>,
    compressions: HashMap<Digest, [Digest; 2]>,
}

impl Trace {
    fn new(events: Vec<Event>) -> Result<Self> {
        let mut literals = HashSet::from([ZERO]);
        let mut compressions = HashMap::new();
        for event in events {
            match event {
                Event::Literal(digest) => {
                    literals.insert(digest);
                }
                Event::Compression {
                    left,
                    right,
                    digest,
                } => {
                    let inputs = [left, right];
                    ensure!(
                        compressions
                            .insert(digest, inputs)
                            .is_none_or(|old| old == inputs),
                        "different compression inputs for digest {:?}",
                        hash::to_u32s(&digest)
                    );
                }
            }
        }
        ensure!(
            literals
                .iter()
                .all(|literal| !compressions.contains_key(literal)),
            "literal aliases a compression result"
        );
        Ok(Self {
            literals,
            compressions,
        })
    }

    // Visit only ancestors of the requested roots, in root and operand order.
    fn visit(&self, digest: Digest, dag: &mut Dag, active: &mut HashSet<Digest>) -> Result<()> {
        if dag.addresses.contains_key(&digest) {
            return Ok(());
        }
        let operand = if self.literals.contains(&digest) {
            let index = dag.literals.len();
            dag.literals.push(digest);
            Operand::Literal(index)
        } else {
            ensure!(active.insert(digest), "cycle in compression trace");
            let &inputs = self
                .compressions
                .get(&digest)
                .ok_or_else(|| eyre!("untraced input {:?}", hash::to_u32s(&digest)))?;
            for input in inputs {
                self.visit(input, dag, active)?;
            }
            active.remove(&digest);
            let index = dag.steps.len();
            dag.steps.push((inputs.map(|d| dag.addresses[&d]), digest));
            Operand::Result(index)
        };
        dag.addresses.insert(digest, operand);
        Ok(())
    }
}

#[derive(Clone, Copy)]
enum Operand {
    Literal(usize),
    Result(usize),
}

#[derive(Default)]
struct Dag {
    literals: Vec<Digest>,
    steps: Vec<([Operand; 2], Digest)>,
    addresses: HashMap<Digest, Operand>,
}

impl Dag {
    fn index(&self, operand: Operand) -> usize {
        match operand {
            Operand::Literal(i) => i,
            Operand::Result(i) => self.literals.len() + i,
        }
    }

    fn result_index(&self, digest: Digest) -> Result<usize> {
        match self.addresses.get(&digest).copied() {
            Some(op @ Operand::Result(_)) => Ok(self.index(op)),
            _ => Err(eyre!("root is not a compression")),
        }
    }

    fn render(&self, roots: &Roots) -> Result<String> {
        let mut lean = String::new();
        writeln!(
            lean,
            "/- Generated by vlean-verify's export_k_setup example. See Setup.md. -/\n\
             import Spec.EndToEnd.Oracle\n\n\
             set_option autoImplicit false\n\
             namespace VLean.K.SetupData\n\n\
             open VLean.EndToEnd (Digest)\n\n\
             /-- Validated object headers, packed payload words and the zero initial state. -/\n\
             def literals : Array Digest := #["
        )?;
        for literal in &self.literals {
            writeln!(lean, "  #v{:?},", hash::to_u32s(literal))?;
        }
        writeln!(lean, "]\n")?;
        // Keep individual array declarations within Lean's elaboration limits.
        let chunks = self.steps.chunks(384);
        let chunk_count = chunks.len();
        for (i, chunk) in chunks.enumerate() {
            writeln!(lean, "private def steps{i} : Array (Nat × Nat) := #[")?;
            for line in chunk.chunks(6) {
                write!(lean, " ")?;
                for &([left, right], _) in line {
                    write!(lean, " ({}, {}),", self.index(left), self.index(right))?;
                }
                writeln!(lean)?;
            }
            writeln!(lean, "]\n")?;
        }
        writeln!(
            lean,
            "/-- Operand indices in the arena of literals followed by earlier results. -/\n\
             def steps : Array (Nat × Nat) := #["
        )?;
        for i in 0..chunk_count {
            writeln!(lean, "  steps{i},")?;
        }
        writeln!(
            lean,
            "].flatten\n\n/-- Result indices in candidate digest order. -/\ndef roots : Array Nat := #["
        )?;
        for (label, digest) in &roots.params {
            writeln!(lean, "  {}, -- {label}", self.result_index(*digest)?)?;
        }
        writeln!(lean, "]")?;
        for (name, digests) in [
            ("reservedNames", roots.reserved_names.as_slice()),
            ("natAddresses", roots.nat_addresses.as_slice()),
        ] {
            let indices = digests
                .iter()
                .map(|d| self.result_index(*d))
                .collect::<Result<Vec<_>>>()?;
            writeln!(lean, "\ndef {name} : Array Nat := #{indices:?}")?;
        }
        writeln!(lean, "\nend VLean.K.SetupData")?;
        Ok(lean)
    }

    fn replay(&self, mut oracle_rows: Option<&mut BufWriter<fs::File>>) -> Result<Vec<Digest>> {
        let mut arena = self.literals.clone();
        for &([left, right], expected) in &self.steps {
            let [left, right] = [left, right].map(|op| arena[self.index(op)]);
            let input = std::array::from_fn(|i| if i < 8 { left[i] } else { right[i - 8] });
            let output = hash::permute(input);
            let digest = std::array::from_fn(|i| output[i] + left[i]);
            ensure!(
                digest == expected,
                "compression replay at index {}",
                arena.len()
            );
            if let Some(writer) = oracle_rows.as_deref_mut() {
                write_oracle_row(writer, &input, &output)?;
            }
            arena.push(digest);
        }
        Ok(arena)
    }
}

fn write_oracle_row(
    writer: &mut impl std::io::Write,
    input: &[F; 16],
    output: &[F; 16],
) -> Result<()> {
    use p3_field::PrimeField32;

    for (i, word) in input.iter().chain(output).enumerate() {
        if i != 0 {
            write!(writer, " ")?;
        }
        write!(writer, "{}", word.as_canonical_u32())?;
    }
    writeln!(writer)?;
    Ok(())
}

fn check_params(dag: &Dag, arena: &[Digest], roots: &Roots) -> Result<()> {
    let mut lines = CANDIDATES
        .lines()
        .skip_while(|line| *line != "def candidateDigests : Array (String × Vector F 8) := #[");
    ensure!(lines.next().is_some(), "missing candidateDigests");
    for (label, digest) in &roots.params {
        let line = lines.next().ok_or_eyre("truncated candidateDigests")?;
        let (candidate, limbs) = line
            .trim()
            .strip_prefix("(\"")
            .and_then(|line| line.split_once("\", #v["))
            .ok_or_eyre("malformed candidate digest")?;
        ensure!(
            candidate == label,
            "expected candidate {label}, got {candidate}"
        );
        let expected = limbs
            .strip_suffix("]),")
            .ok_or_eyre("malformed candidate limbs")?
            .split(", ")
            .map(str::parse::<u32>)
            .collect::<std::result::Result<Vec<_>, _>>()?;
        let expected: [u32; 8] = expected.try_into().map_err(|_| eyre!("candidate width"))?;
        let signed = |digest: Digest| digest.map(|x| [x, -x]);
        ensure!(
            signed(arena[dag.result_index(*digest)?]) == signed(hash::from_u32s(expected)),
            "signed parameters for {label}"
        );
    }
    ensure!(lines.next() == Some("]"), "extra candidate digests");
    Ok(())
}

fn main() -> Result<()> {
    let mut args = std::env::args_os().skip(1);
    let output = args
        .next()
        .ok_or_eyre("usage: export_k_setup LEAN_OUTPUT [ORACLE_ROWS]")?;
    let rows = args.next();
    ensure!(args.next().is_none(), "unexpected export_k_setup argument");

    let (roots, events) = setup_trace::capture(roots);
    let roots = roots?;
    let trace = Trace::new(events)?;
    let mut dag = Dag::default();
    for (label, digest) in &roots.params {
        trace
            .visit(*digest, &mut dag, &mut HashSet::new())
            .wrap_err_with(|| format!("tracing {label}"))?;
    }
    let mut writer = rows.map(fs::File::create).transpose()?.map(BufWriter::new);
    let arena = dag.replay(writer.as_mut())?;
    if let Some(writer) = &mut writer {
        writer.flush()?;
    }
    check_params(&dag, &arena, &roots)?;
    fs::write(Path::new(&output), dag.render(&roots)?)?;
    eprintln!(
        "Replayed {} compressions and matched {} signed parameters",
        dag.steps.len(),
        16 * roots.params.len()
    );
    Ok(())
}
