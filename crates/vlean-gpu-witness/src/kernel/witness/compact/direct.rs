//! Rows of rules that never were in a certificate. The planner decodes them from the registry in
//! packed form, and only the rules that the rest of the witness reads are left in the certificate.
use super::*;

/// Whether the witness reads the rule itself, and not only its row.
fn is_read(rule: &str) -> bool {
    needs_context(rule)
        || rule == "bldigest"
        || rule == "ctor-field"
        || rule.starts_with("red-iota")
        // The meaning of its operands depends on their values.
        || rule == "np-apps-phapp-step"
}

/// The packed columns of a rule that can bypass the certificate.
pub struct DirectRule<'a> {
    /// In [`Programs::members`].
    pub member: usize,
    /// Columns of a row.
    pub width: usize,
    inputs: &'a FxHashMap<Key, u32>,
}

impl DirectRule<'_> {
    /// The position of a field in the row, if the circuit has a column for it.
    pub fn column(&self, field: &str) -> Option<usize> {
        self.inputs.get(&Key::from(field)).map(|&at| at as usize)
    }

    /// The positions of the limbs of a digest.
    pub fn digest(&self, field: &str) -> [Option<usize>; 8] {
        let prefix = Key::from(field).then(".");
        std::array::from_fn(|i| self.inputs.get(&prefix.index(i)).map(|&at| at as usize))
    }
}

/// The rows of some rules with normalized identifiers, one member after the other.
#[derive(Default)]
pub struct DirectRows {
    pub inputs: Vec<F>,
    /// The member and its rows, each in certificate order.
    pub members: Vec<(usize, usize)>,
}

/// Where the direct rows of one member are.
#[derive(Clone, Copy)]
pub(in super::super) struct Placed {
    pub rows: usize,
    pub first_input: usize,
}

impl Programs {
    /// `None` if the rule must be in the certificate.
    pub fn direct_rule(&self, rule: &str) -> Option<DirectRule<'_>> {
        let name = Key::from(rule);
        let member = self.members.iter().position(|m| m.name == name)?;
        let inputs = &self.members[member].inputs;
        let direct = DirectRule {
            member,
            width: inputs.len(),
            inputs,
        };
        // The interfaces of a rank are only known with all publications.
        let bypasses = !is_read(rule) && direct.digest("interfaces").iter().all(Option::is_none);
        bypasses.then_some(direct)
    }

    pub(super) fn place(&self, direct: &DirectRows) -> Result<FxHashMap<Key, Placed>> {
        let mut first_input = 0;
        let mut placed = FxHashMap::default();
        for &(member, rows) in &direct.members {
            let member = &self.members[member];
            let previous = placed.insert(member.name, Placed { rows, first_input });
            ensure!(previous.is_none(), "a rule has two parts");
            first_input += rows * member.inputs.len();
        }
        ensure!(
            first_input == direct.inputs.len(),
            "direct rows have the wrong width"
        );
        Ok(placed)
    }
}

/// As [`measure`], for a certificate without the rules that `direct` has.
pub fn measure_direct(
    circuit: &KernelCircuit,
    programs: &Programs,
    certificate: Certificate,
    direct: DirectRows,
    vk: &MultiStarkVerifyingKey<SC>,
    mark: impl FnMut(&'static str),
) -> Result<(Dimensions, KernelInputs)> {
    let (inputs, hashed) = prepare_inputs(circuit, programs, certificate, direct, vk, true, mark)?;
    Ok((inputs.dimensions(vk, hashed.len()), inputs))
}

/// Compare two packed witnesses of the same batch. The order of the spans in the packed columns
/// can differ. For tests.
pub fn check_same(a: &KernelInputs, b: &KernelInputs) -> Result<()> {
    ensure!(a.tables.len() == b.tables.len(), "different tables");
    ensure!(a.spans.len() == b.spans.len(), "different spans");
    for (x, y) in a.tables.iter().zip(&b.tables) {
        ensure!(
            (x.air, x.height, x.width, &x.public_values, &x.spans)
                == (y.air, y.height, y.width, &y.public_values, &y.spans),
            "table of AIR {} differs from AIR {}",
            x.air,
            y.air
        );
        for (s, t) in a.spans[x.spans.clone()]
            .iter()
            .zip(&b.spans[y.spans.clone()])
        {
            let layout = |s: &Span| {
                let steps = (s.first_step, s.steps, s.first_row, s.rows);
                (steps, s.live, s.inputs, s.public, s.member)
            };
            ensure!(layout(s) == layout(t), "a span of AIR {} differs", x.air);
            let len = s.live as usize * s.inputs as usize;
            let [x, y] = [(a, s), (b, t)].map(|(k, s)| &k.inputs[s.first_input as usize..][..len]);
            if let Some(i) = (0..len).find(|&i| x[i] != y[i]) {
                eyre::bail!(
                    "member {} differs in row {}, input {}",
                    s.member,
                    i / s.inputs as usize,
                    i % s.inputs as usize
                );
            }
        }
    }
    ensure!(a.inputs.len() == b.inputs.len(), "different input lengths");
    ensure!(a.public == b.public, "different public values");
    ensure!(a.index == b.index, "different record indices");
    ensure!(a.records == b.records, "different records");
    ensure!(a.declarations == b.declarations, "different declarations");
    Ok(())
}
