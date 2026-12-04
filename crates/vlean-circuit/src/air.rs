use std::{
    collections::BTreeMap,
    ops::{Add, Sub},
    sync::Arc,
};

use openvm_stark_backend::{
    interaction::{BusIndex, InteractionBuilder, LookupBus, PermutationCheckBus},
    BaseAirWithPublicValues, PartitionedBaseAir,
};
use p3_air::{Air, AirBuilder, AirBuilderWithPublicValues, BaseAir};
use p3_field::{Field, PrimeCharacteristicRing, PrimeField32};
use p3_matrix::Matrix;
use rustc_hash::FxHashMap;
use vlean_hash::F;
use vlean_spike::kernel::bus as spike_bus;

mod group;
pub(crate) use group::Group;
#[cfg(test)]
pub(crate) use group::Label;

#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
#[repr(u16)]
pub(crate) enum Bus {
    // The range and Poseidon2 AIRs are shared with the spike kernel and come with its bus
    // numbers; every other bus is numbered by its position here.
    Range = spike_bus::RANGE,
    /// The shared Poseidon2 AIR's permutation bus. No kernel table uses it.
    #[cfg_attr(not(test), allow(dead_code))]
    Permute = spike_bus::P2_PERMUTE,
    Compress = spike_bus::P2_COMPRESS,
    Expr,
    Level,
    ExprArray,
    LevelArray,
    Slot,
    Get,
    LGet,
    Inst,
    Abs,
    LInst,
    LInstL,
    LInstA,
    Spine,
    Zero,
    Pos,
    Check,
    Infer,
    Red,
    DefEq,
    Leq,
    LevelEqArray,
    ConstType,
    ConstValue,
    Admitted,
    Imported,
    Address,
    ExprHash,
    LevelHash,
    LevelsHash,
    LevelChain,
    AbstractionScope,
    AxiomSet,
    AxiomPrefix,
    AxiomMember,
    AxiomSubset,
    AxiomUnion,
    AxiomSingleton,
    RecChain,
    ImportCore,
    VerifiedImport,
    Power,
    ExportTree,
    ExportCore,
    IndMember,
    Occurs,
    LevelParams,
    LamPrefix,
    BvarApp,
    DirectPrefix,
    DirectBlock,
    CtorName,
    CtorField,
    BlockHash,
    BlockIndex,
    BlockSpecPrefix,
    IndArgs,
    IndApp,
    AdmissionSpan,
    Concat,
    Apps,
    ClosePi,
    CloseLam,
    LocalsAfter,
    FamilyType,
    FamilyFields,
    BlockDone,
    Contains,
    FamilyHyps,
    FamilyContext,
    FamilyChain,
    FamilyGroup,
    FamilyGroupChain,
    FamilyTarget,
    FamilyName,
    OpenTele,
    Uniform,
    BlockAxioms,
    Annotation,
    ArrayOccurs,
    RecData,
    RecItem,
    RecK,
    IndData,
    CtorData,
    CtorOf,
    ProjCursor,
    ProjResult,
    EtaFields,
    EtaMajor,
    EtaData,
    LiteralCommit,
    LiteralChunks,
    LiteralValid,
    NatDigit,
    NatAdd,
    NatProduct,
    NatLogic,
    NatShift,
    NatPower,
    NatWords,
    NatBounded,
    NatProductPrefix,
    NatProductInner,
    BlockType,
    PiTail,
    LamTail,
    NestedCopy,
    NestedSite,
    NestedMiss,
    NestedExpand,
    NestedTypeGroup,
    TemplateAbsent,
    NestedCtorCopies,
    NestedCtorList,
    NestedVisit,
    NestedScan,
    NestedCompiled,
    NestedRestore,
    NestedRestored,
    FamilySeal,
    NestedMaps,
    ArrayReverse,
    NestedTemplatesChecked,
    ScopeClear,
    NestedRecType,
    NestedRecRule,
    LInstS,
    LInstLS,
    LInstAS,
    LOffset,
    LMaxS,
    LIMaxS,
    NestedCtorSpec,
    NestedBlockSpec,
    NestedRoot,
    NestedOuter,
    NestedInner,
    StringScalar,
    StringList,
    StringExpansion,
    OpenExprHash,
    JudgmentImport,
    JudgmentExport,
    BatchMode,
    DeclarationImportOccurrence,
    DeclarationExportOccurrence,
    Range12,
    NamePrefix,
    NameChunks,
    NestedNameChunks,
    NestedNameChild,
    NestedSelectedSpec,
    NestedSelectedBlock,
    SlotPrivate,
    ExprPrivate,
    PrivateRecItem,
    NestedStageSlot,
    InterfaceAdmission,
    InterfaceCoordinate,
    InterfaceFields,
    InterfaceRule,
    InterfaceRecFold,
    InterfaceExpr,
    InterfaceItem,
    InterfaceFold,
    InterfaceRoot,
    LLt,
    LFlat,
    LNorm,
    LArg,
    LNList,
    LDom,
    LDomN,
    NatOp,
    Stuck,
    NatSafe,
    RecursorRuleCheck,
    DirectRuleCheck,
    PublicSlotName,
    PrivateFamilyUse,
    Shape,
    Normal,
}

impl Bus {
    pub fn index(self) -> BusIndex {
        self as BusIndex
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
enum Cell {
    Local(usize),
    Next(usize),
    Public(usize),
}

#[derive(Clone, Debug, Eq, PartialEq, Hash)]
pub(crate) struct E {
    offset: F,
    terms: Vec<(Cell, F)>,
}

pub(crate) fn c(n: u32) -> E {
    E::constant(F::from_u32(n))
}

impl E {
    pub fn constant(offset: F) -> Self {
        Self {
            offset,
            terms: Vec::new(),
        }
    }

    fn normalized(&self) -> Self {
        let mut terms = BTreeMap::<Cell, F>::new();
        for &(cell, coefficient) in &self.terms {
            *terms.entry(cell).or_default() += coefficient;
        }
        Self {
            offset: self.offset,
            terms: terms
                .into_iter()
                .filter(|(_, coefficient)| *coefficient != F::ZERO)
                .collect(),
        }
    }

    fn cell(cell: Cell) -> Self {
        Self {
            offset: F::ZERO,
            terms: vec![(cell, F::ONE)],
        }
    }

    pub fn next(&self) -> Self {
        let mut result = self.clone();
        for (cell, _) in &mut result.terms {
            let Cell::Local(index) = *cell else {
                panic!("expected a local expression")
            };
            *cell = Cell::Next(index);
        }
        result
    }

    pub fn scale(mut self, factor: u32) -> Self {
        let factor = F::from_u32(factor);
        self.offset *= factor;
        for (_, coefficient) in &mut self.terms {
            *coefficient *= factor;
        }
        self
    }

    fn eval(&self, get_cell: impl Fn(Cell) -> F) -> F {
        self.terms.iter().fold(self.offset, |sum, &(cell, coeff)| {
            sum + coeff * get_cell(cell)
        })
    }

    // Variable-multiplicity provider gates in K read only the current row.
    fn enabled_on(&self, row: &[F]) -> bool {
        self.eval(|cell| match cell {
            Cell::Local(i) => row[i],
            _ => unreachable!("provider enable flag must be row-local"),
        }) == F::ONE
    }

    fn symbolic<AB: AirBuilder<F = F>>(
        &self,
        local: &[AB::Var],
        next: &[AB::Var],
        public: &[AB::Expr],
    ) -> AB::Expr {
        self.terms
            .iter()
            .fold(AB::Expr::from(self.offset), |sum, &(cell, coefficient)| {
                let value = match cell {
                    Cell::Local(i) => local[i].clone().into(),
                    Cell::Next(i) => next[i].clone().into(),
                    Cell::Public(i) => public[i].clone(),
                };
                sum + value * AB::Expr::from(coefficient)
            })
    }
}

impl Add for E {
    type Output = E;
    fn add(mut self, rhs: Self) -> Self {
        self.offset += rhs.offset;
        self.terms.extend(rhs.terms);
        self
    }
}

impl Sub for E {
    type Output = E;
    fn sub(mut self, rhs: Self) -> Self {
        self.offset -= rhs.offset;
        self.terms
            .extend(rhs.terms.into_iter().map(|(atom, coeff)| (atom, -coeff)));
        self
    }
}

pub(crate) type D = [E; 8];
pub(crate) fn header(tag: u32, scalars: &[E]) -> D {
    let mut out = zeros();
    out[0] = c(tag);
    out[1..1 + scalars.len()].clone_from_slice(scalars);
    out
}

pub(crate) fn zeros() -> D {
    std::array::from_fn(|_| c(0))
}

#[derive(Clone, Debug)]
enum Column {
    Input(String),
    Record(Bus, E, usize),
    Product(E, E),
    Zero(E),
    Inverse(E),
    Bit(E, u8),
    Low(E),
    High(E),
    Smaller(E, E),
    NextRow(E),
    Compress(Arc<(D, D)>, usize),
    Mult,
}

#[derive(Clone, Copy, Debug)]
pub(crate) enum Row {
    Every,
    First,
    Last,
    Transition,
}

#[derive(Clone, Debug)]
struct Constraint {
    row: Row,
    gate: E,
    left: E,
    right: E,
    target: E,
}

#[derive(Clone, Debug)]
struct Interaction {
    bus: Bus,
    message: Vec<E>,
    count: E,
    // CPU witness metadata. AIR evaluation uses the existing multiplicity constraint.
    witness_gate: Option<E>,
    kind: InteractionKind,
}

#[derive(Clone, Copy, Debug)]
enum InteractionKind {
    Lookup,
    Provider,
    FixedProvider,
}

/// One instance per AIR. Each interaction always occupies its own slot.
#[derive(Clone, Debug)]
pub(crate) struct Spec {
    pub name: String,
    pub public: usize,
    columns: Vec<Column>,
    constraints: Vec<Constraint>,
    interactions: Vec<Interaction>,
    pub valid: E,
    // Construction only. The value is the first column of this contiguous payload.
    record_cache: Option<FxHashMap<(Bus, E, E, usize), usize>>,
}

pub(crate) type Inputs = FxHashMap<String, F>;
pub(crate) type Records = FxHashMap<(Bus, F), Vec<F>>;

impl Spec {
    pub fn new(name: impl Into<String>, public: usize) -> Self {
        let mut spec = Self {
            name: name.into(),
            public,
            columns: Vec::new(),
            constraints: Vec::new(),
            interactions: Vec::new(),
            valid: c(0),
            record_cache: None,
        };
        spec.valid = spec.input("valid");
        assert_eq!(spec.input_column("valid"), Some(0));
        spec.boolean(c(1), spec.valid.clone());
        spec
    }

    pub fn new_rule(name: &str) -> Self {
        Self {
            record_cache: Some(FxHashMap::default()),
            ..Self::new(name, 0)
        }
    }

    pub fn finish_rule(mut self) -> Self {
        self.record_cache = None;
        self
    }

    fn push(&mut self, column: Column) -> E {
        let cell = E::cell(Cell::Local(self.columns.len()));
        self.columns.push(column);
        cell
    }

    pub(crate) fn input_column(&self, name: &str) -> Option<usize> {
        self.columns
            .iter()
            .position(|col| matches!(col, Column::Input(s) if s == name))
    }

    pub fn input(&mut self, name: &str) -> E {
        if let Some(i) = self.input_column(name) {
            return E::cell(Cell::Local(i));
        }
        self.push(Column::Input(name.into()))
    }

    pub fn digest(&mut self, name: &str) -> D {
        std::array::from_fn(|i| self.input(&format!("{name}.{i}")))
    }

    pub fn pv(&self, index: usize) -> E {
        assert!(index < self.public);
        E::cell(Cell::Public(index))
    }

    pub fn polynomial(&mut self, row: Row, gate: E, left: E, right: E, target: E) {
        self.constraints.push(Constraint {
            row,
            gate,
            left,
            right,
            target,
        });
    }

    pub fn eq_at(&mut self, row: Row, gate: E, left: E, right: E) {
        self.polynomial(row, gate, left, c(1), right);
    }

    pub fn eq(&mut self, gate: E, left: E, right: E) {
        self.eq_at(Row::Every, gate, left, right);
    }

    pub fn digest_eq(&mut self, gate: &E, left: &D, right: &D) {
        for (l, r) in left.iter().zip(right) {
            self.eq(gate.clone(), l.clone(), r.clone());
        }
    }

    pub fn boolean(&mut self, gate: E, value: E) {
        self.polynomial(Row::Every, gate, value.clone(), value.clone() - c(1), c(0));
    }

    pub fn flag(&mut self, gate: &E, name: &str) -> E {
        let flag = self.input(name);
        self.boolean(gate.clone(), flag.clone());
        flag
    }

    pub fn and(&mut self, left: E, right: E) -> E {
        let out = self.push(Column::Product(left.clone(), right.clone()));
        self.polynomial(Row::Every, c(1), left, right, out.clone());
        out
    }

    pub fn bit_or(&mut self, left: E, right: E) -> E {
        left.clone() + right.clone() - self.and(left, right)
    }

    pub fn is_zero(&mut self, gate: &E, diff: E) -> E {
        let zero = self.push(Column::Zero(diff.clone()));
        let inverse = self.push(Column::Inverse(diff.clone()));
        self.polynomial(Row::Every, gate.clone(), diff.clone(), zero.clone(), c(0));
        self.polynomial(Row::Every, gate.clone(), diff, inverse, c(1) - zero.clone());
        zero
    }

    pub fn lookup(&mut self, bus: Bus, message: impl IntoIterator<Item = E>, count: E) {
        self.boolean(c(1), count.clone());
        self.interactions.push(Interaction {
            bus,
            message: message.into_iter().collect(),
            count,
            witness_gate: None,
            kind: InteractionKind::Lookup,
        });
    }

    pub fn provide(&mut self, bus: Bus, message: impl IntoIterator<Item = E>, active: E) {
        assert!(
            active
                .terms
                .iter()
                .all(|(cell, _)| matches!(cell, Cell::Local(_))),
            "provider enable flag must be row-local"
        );
        let mult = self.push(Column::Mult);
        self.eq(c(1) - active.clone(), mult.clone(), c(0));
        self.interactions.push(Interaction {
            bus,
            message: message.into_iter().collect(),
            count: mult,
            witness_gate: Some(active),
            kind: InteractionKind::Provider,
        });
    }

    /// Pair each enabled row with exactly one consuming row on a permutation bus.
    pub fn provide_once(&mut self, bus: Bus, message: impl IntoIterator<Item = E>, active: E) {
        self.boolean(c(1), active.clone());
        self.interactions.push(Interaction {
            bus,
            message: message.into_iter().collect(),
            count: active,
            witness_gate: None,
            kind: InteractionKind::FixedProvider,
        });
    }

    pub fn record<const N: usize>(&mut self, bus: Bus, id: E, gate: &E) -> [E; N] {
        if let Some(cache) = &mut self.record_cache {
            // Projection uses store-id uniqueness. Extension adds each restored
            // lookup to the free multiplicity of its existing provider.
            if matches!(
                bus,
                Bus::Expr
                    | Bus::Level
                    | Bus::ExprArray
                    | Bus::LevelArray
                    | Bus::Slot
                    | Bus::AxiomSet
            ) {
                let key = (bus, id.normalized(), gate.clone(), N);
                match cache.entry(key) {
                    std::collections::hash_map::Entry::Occupied(entry) => {
                        return std::array::from_fn(|i| E::cell(Cell::Local(*entry.get() + i)));
                    }
                    std::collections::hash_map::Entry::Vacant(entry) => {
                        entry.insert(self.columns.len());
                    }
                }
            }
        }
        let payload = std::array::from_fn(|i| self.push(Column::Record(bus, id.clone(), i)));
        self.lookup(
            bus,
            std::iter::once(id).chain(payload.iter().cloned()),
            gate.clone(),
        );
        payload
    }

    pub fn bits<const N: usize>(&mut self, gate: &E, value: E) -> [E; N] {
        assert!(N <= 28);
        let bits = std::array::from_fn(|i| {
            let bit = self.push(Column::Bit(value.clone(), i as u8));
            self.boolean(gate.clone(), bit.clone());
            bit
        });
        self.eq(
            gate.clone(),
            value,
            bits.iter()
                .enumerate()
                .fold(c(0), |acc, (i, b)| acc + b.clone().scale(1 << i)),
        );
        bits
    }

    // The two authenticated limbs reconstruct exactly the integers below 2^28.
    pub fn range(&mut self, gate: &E, value: E) {
        let (lo, hi) = self.split(gate, value);
        self.lookup(Bus::Range, [lo], gate.clone());
        self.lookup(Bus::Range12, [hi], gate.clone());
    }

    fn split(&mut self, gate: &E, value: E) -> (E, E) {
        let low = self.push(Column::Low(value.clone()));
        let high = self.push(Column::High(value.clone()));
        self.eq(
            gate.clone(),
            value,
            low.clone() + high.clone().scale(1 << 16),
        );
        (low, high)
    }

    pub fn le(&mut self, gate: &E, left: E, right: E) {
        self.range(gate, right - left);
    }

    pub fn lt(&mut self, gate: &E, left: E, right: E) {
        self.range(gate, right - left - c(1));
    }

    pub fn less_than(&mut self, gate: &E, left: E, right: E) -> E {
        let lt = self.push(Column::Smaller(left.clone(), right.clone()));
        self.boolean(gate.clone(), lt.clone());
        let less = self.and(gate.clone(), lt.clone());
        self.lt(&less, left.clone(), right.clone());
        self.le(&(gate.clone() - less), right, left);
        lt
    }

    pub fn max(&mut self, gate: &E, a: E, b: E, out: E) {
        let largest = self.maximum(gate, a, b);
        self.eq(gate.clone(), out, largest);
    }

    /// For bounded keys select a on ties. The strict branch checks kb - ka - 1.
    pub fn max_by(&mut self, gate: &E, ka: E, kb: E, a: E, b: E, out: E) {
        let choose_a = self.push(Column::Smaller(kb.clone(), ka.clone() + c(1)));
        self.boolean(gate.clone(), choose_a.clone());
        let diff = ka - kb;
        let product = self.and(choose_a.clone(), diff.clone());
        self.range(gate, product.scale(2) - diff - (c(1) - choose_a.clone()));
        self.polynomial(Row::Every, gate.clone(), choose_a, a - b.clone(), out - b);
    }

    /// Integer maximum of two 28-bit operands. Consume the result only under this gate.
    pub fn maximum(&mut self, gate: &E, a: E, b: E) -> E {
        let choose_a = self.push(Column::Smaller(b.clone(), a.clone() + c(1)));
        self.boolean(gate.clone(), choose_a.clone());
        let diff = a - b.clone();
        let product = self.and(choose_a, diff.clone());
        self.range(gate, product.clone().scale(2) - diff);
        b + product
    }

    /// Keep the two-branch encoding for product-step, whose nu + 1 may reach 2^28.
    pub fn product_step_maximum(&mut self, gate: &E, a: E, b: E) -> E {
        let choose_a = self.push(Column::Smaller(b.clone(), a.clone() + c(1)));
        self.boolean(gate.clone(), choose_a.clone());
        let left = self.and(gate.clone(), choose_a);
        self.le(&left, b.clone(), a.clone());
        let right = gate.clone() - left.clone();
        self.le(&right, a.clone(), b.clone());
        a.clone() + self.and(right, b - a)
    }

    pub fn pred(&mut self, gate: &E, value: E) -> E {
        let zero = self.is_zero(gate, value.clone());
        value - (c(1) - zero)
    }

    /// Check ordering of bounded identifiers and restrict valid rows to a prefix.
    pub fn sequence(&mut self, seq: E) {
        let valid = self.valid.clone();
        let has_next = self.next_valid();
        self.range(&valid, seq.clone());
        self.lt(&has_next, seq.clone(), seq.next());
    }

    pub fn next_valid(&mut self) -> E {
        let valid = self.valid.clone();
        let has_next = self.push(Column::NextRow(valid.next()));
        self.eq_at(Row::Transition, c(1), has_next.clone(), valid.next());
        self.eq_at(Row::Last, c(1), has_next.clone(), c(0));
        self.eq(c(1) - valid.clone(), has_next.clone(), c(0));
        has_next
    }

    pub fn pair_sequence(&mut self, id: E, index: E) {
        let valid = self.valid.clone();
        let next = self.push(Column::NextRow(valid.next()));
        self.eq_at(Row::Transition, c(1), next.clone(), valid.next());
        self.eq_at(Row::Last, c(1), next.clone(), c(0));
        self.eq(c(1) - valid.clone(), next.clone(), c(0));
        self.range(&valid, id.clone());
        self.range(&valid, index.clone());
        let equal = self.is_zero(&next, id.clone() - id.next());
        let same = self.and(next.clone(), equal);
        self.lt(&same, index.clone(), index.next());
        self.lt(&(next - same), id.clone(), id.next());
    }

    pub fn digest_key_sequence(&mut self, id: E, name: &D) {
        let valid = self.valid.clone();
        let next = self.push(Column::NextRow(valid.next()));
        self.eq_at(Row::Transition, c(1), next.clone(), valid.next());
        self.eq_at(Row::Last, c(1), next.clone(), c(0));
        self.eq(c(1) - valid.clone(), next.clone(), c(0));
        self.range(&valid, id.clone());
        let equal = self.is_zero(&next, id.clone() - id.next());
        let same = self.and(next.clone(), equal);
        self.lt(&(next - same.clone()), id.clone(), id.next());
        self.digest_lt(&same, name, &name.each_ref().map(E::next));
    }

    pub fn digest_equal(&mut self, gate: &E, left: &D, right: &D) -> E {
        let mut same = gate.clone();
        for (l, r) in left.iter().zip(right) {
            let equal = self.is_zero(&same, l.clone() - r.clone());
            same = self.and(same, equal);
        }
        same
    }

    pub fn compress(&mut self, gate: &E, left: D, right: D) -> D {
        let inputs = Arc::new((left.clone(), right.clone()));
        let out = std::array::from_fn(|i| self.push(Column::Compress(inputs.clone(), i)));
        self.lookup(
            Bus::Compress,
            left.iter().cloned().chain(right).chain(
                out.iter()
                    .zip(&left)
                    .map(|(digest, input)| digest.clone() - input.clone()),
            ),
            gate.clone(),
        );
        out
    }

    pub fn hash_start(&mut self, gate: &E, header: D) -> D {
        if header.iter().all(|limb| limb.terms.is_empty()) {
            return vlean_hash::compress(&vlean_hash::ZERO, &header.map(|limb| limb.offset))
                .map(E::constant);
        }
        self.compress(gate, zeros(), header)
    }

    pub fn tagged(&mut self, gate: &E, tag: u32, scalars: &[E], payload: &[D]) -> D {
        let initial = self.hash_start(gate, header(tag, scalars));
        payload.iter().fold(initial, |state, child| {
            self.compress(gate, state, child.clone())
        })
    }

    /// Canonical 31-bit decomposition of a field element for lexicographic digest order.
    fn canonical_split(&mut self, gate: &E, x: E) -> (E, E) {
        let (lo, hi) = self.split(gate, x);
        self.lookup(Bus::Range, [lo.clone()], gate.clone());
        self.lookup(Bus::Range, [hi.clone()], gate.clone());
        let max_hi = (F::ORDER_U32 - 1) >> 16;
        self.lookup(Bus::Range, [c(max_hi) - hi.clone()], gate.clone());
        let at_top = self.is_zero(gate, hi.clone() - c(max_hi));
        let top = self.and(gate.clone(), at_top);
        self.eq(top, lo.clone(), c(0));
        (lo, hi)
    }

    pub fn digest_lt(&mut self, gate: &E, left: &D, right: &D) {
        let mut searching = gate.clone();
        for (l, r) in left.iter().zip(right) {
            let equal = self.is_zero(&searching, l.clone() - r.clone());
            let different = self.and(searching.clone(), c(1) - equal);
            let (ll, lh) = self.canonical_split(&different, l.clone());
            let (rl, rh) = self.canonical_split(&different, r.clone());
            let eq_hi = self.is_zero(&different, lh.clone() - rh.clone());
            let compare_lo = self.and(different.clone(), eq_hi);
            let compare_hi = different.clone() - compare_lo.clone();
            self.lookup(Bus::Range, [rh - lh - c(1)], compare_hi);
            self.lookup(Bus::Range, [rl - ll - c(1)], compare_lo);
            searching = searching - different;
        }
        self.eq(c(1), searching, c(0));
    }

    pub fn width(&self) -> usize {
        self.columns.len()
    }

    /// The buses this AIR provides on (`true`) or looks up on (`false`), one entry per
    /// interaction. Fixed providers count as providers.
    #[cfg(test)]
    pub(crate) fn bus_roles(&self) -> impl Iterator<Item = (Bus, bool)> + '_ {
        self.interactions
            .iter()
            .map(|i| (i.bus, !matches!(i.kind, InteractionKind::Lookup)))
    }

    pub(crate) fn provider_enabled(&self, k: usize, row: &[F]) -> bool {
        row[0] == F::ONE
            && self.interactions[k]
                .witness_gate
                .as_ref()
                .unwrap()
                .enabled_on(row)
    }

    pub fn witness(
        &self,
        input: &Inputs,
        next_input: &Inputs,
        records: &Records,
        public: &[F],
        last: bool,
    ) -> Vec<F> {
        let mut values = F::zero_vec(self.width());
        self.witness_into(input, next_input, records, public, last, &mut values);
        values
    }

    pub(crate) fn witness_into(
        &self,
        input: &Inputs,
        next_input: &Inputs,
        records: &Records,
        public: &[F],
        last: bool,
        values: &mut [F],
    ) {
        debug_assert_eq!(values.len(), self.width());
        let mut last_hash = None;
        for (index, col) in self.columns.iter().enumerate() {
            let eval = |e: &E| {
                e.eval(|cell| match cell {
                    Cell::Local(i) => values[..index][i],
                    Cell::Public(i) => public[i],
                    Cell::Next(i) => {
                        if let Column::Input(name) = &self.columns[i] {
                            next_input.get(name).copied().unwrap_or(F::ZERO)
                        } else {
                            panic!("next-row witness expression must refer to an input column")
                        }
                    }
                })
            };
            let value = match col {
                Column::Input(key) => input.get(key).copied().unwrap_or(F::ZERO),
                Column::Record(bus, id, i) => records
                    .get(&(*bus, eval(id)))
                    .map_or(F::ZERO, |fields| fields[*i]),
                Column::Product(x, y) => eval(x) * eval(y),
                Column::Zero(x) => F::from_bool(eval(x) == F::ZERO),
                Column::Inverse(x) => eval(x).try_inverse().unwrap_or(F::ZERO),
                Column::Bit(x, i) => F::from_u32((eval(x).as_canonical_u32() >> i) & 1),
                Column::Low(x) => F::from_u32(eval(x).as_canonical_u32() & 0xffff),
                Column::High(x) => F::from_u32(eval(x).as_canonical_u32() >> 16),
                Column::Smaller(x, y) => {
                    F::from_bool(eval(x).as_canonical_u32() < eval(y).as_canonical_u32())
                }
                Column::NextRow(x) => {
                    if last {
                        F::ZERO
                    } else {
                        eval(x)
                    }
                }
                Column::Compress(inputs, i) => {
                    let (left, right) = inputs.as_ref();
                    if *i == 0 {
                        last_hash = Some(vlean_hash::compress(
                            &std::array::from_fn(|i| eval(&left[i])),
                            &std::array::from_fn(|i| eval(&right[i])),
                        ));
                    }
                    last_hash.unwrap()[*i]
                }
                Column::Mult => F::ZERO,
            };
            values[index] = value;
        }
    }
}

#[cfg(test)]
impl Spec {
    /// A short label for every column, for test reports.
    pub(crate) fn column_labels(&self) -> Vec<String> {
        self.columns
            .iter()
            .map(|c| match c {
                Column::Input(n) => format!("in:{n}"),
                Column::Record(bus, _, i) => format!("rec:{bus:?}.{i}"),
                Column::Product(..) => "product".into(),
                Column::Zero(_) => "zero".into(),
                Column::Inverse(_) => "inverse".into(),
                Column::Bit(_, i) => format!("bit{i}"),
                Column::Low(_) => "low".into(),
                Column::High(_) => "high".into(),
                Column::Smaller(..) => "smaller".into(),
                Column::NextRow(_) => "nextrow".into(),
                Column::Compress(_, i) => format!("compress.{i}"),
                Column::Mult => "mult".into(),
            })
            .collect()
    }
}

impl BaseAir<F> for Spec {
    fn width(&self) -> usize {
        self.width()
    }
}

impl BaseAirWithPublicValues<F> for Spec {
    fn num_public_values(&self) -> usize {
        self.public
    }
}

impl PartitionedBaseAir<F> for Spec {}

impl<AB: AirBuilder<F = F> + InteractionBuilder + AirBuilderWithPublicValues> Air<AB> for Spec {
    fn eval(&self, builder: &mut AB) {
        let main = builder.main();
        let local = main.row_slice(0).unwrap();
        let next = main.row_slice(1).unwrap();
        let public: Vec<_> = builder.public_values().iter().map(|&p| p.into()).collect();
        let eval = |e: &E| e.symbolic::<AB>(&local, &next, &public);
        for constraint in &self.constraints {
            let eq = eval(&constraint.gate)
                * (eval(&constraint.left) * eval(&constraint.right) - eval(&constraint.target));
            match constraint.row {
                Row::Every => builder.assert_zero(eq),
                Row::First => builder.when_first_row().assert_zero(eq),
                Row::Last => builder.when_last_row().assert_zero(eq),
                Row::Transition => builder.when_transition().assert_zero(eq),
            }
        }
        for interaction in &self.interactions {
            let index = interaction.bus.index();
            let bus = LookupBus::new(index);
            let message = interaction.message.iter().map(eval);
            let count = eval(&interaction.count);
            match interaction.kind {
                InteractionKind::Provider => bus.add_key_with_lookups(builder, message, count),
                InteractionKind::Lookup => bus.lookup_key(builder, message, count),
                InteractionKind::FixedProvider => {
                    PermutationCheckBus::new(index).receive(builder, message, count);
                }
            }
        }
    }
}
