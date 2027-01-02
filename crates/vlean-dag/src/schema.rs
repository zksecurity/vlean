//! Names for the tables, their fields and the small codes stored in them.
use eyre::{bail, Result};

macro_rules! tables {
    ($($(#[$doc:meta])* $name:ident [$($field:literal),+],)*) => {
        #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
        #[repr(usize)]
        pub enum Table { $($(#[$doc])* $name,)* }

        impl Table {
            pub const ALL: &'static [Table] = &[$(Table::$name,)*];
            /// Field names in record order.
            pub fn fields(self) -> &'static [&'static str] {
                match self { $(Self::$name => &[$($field),+],)* }
            }
        }
    };
}

tables! {
    /// Byte strings: names, literals. Entry `i` spans `start[i]..start[i + 1]`.
    Texts ["start"],
    TextBytes ["byte"],
    /// Integer lists, delimited like `Texts`.
    Lists ["start"],
    ListItems ["value"],
    /// Eight field elements, in canonical form.
    Digests ["0", "1", "2", "3", "4", "5", "6", "7"],
    /// `opening` is one plus a list of digests, or zero if the set is not opened.
    AxiomSets ["digest", "opening", "copy"],
    /// What a constant refers to. A public symbol has a name digest in `name`.
    /// A private one has the unit there, and its position among that unit's
    /// private slots.
    Symbols ["private", "name", "ordinal", "copy"],
    /// One plus the unit that admits the symbol, or zero. Parallel to `Symbols`.
    SymbolUnits ["unit"],
    Levels ["tag", "a", "b", "params", "copy"],
    /// `prefix` is one plus an array, or zero for the empty array.
    LevelArrays ["prefix", "entry", "len", "params", "copy"],
    Expressions ["tag", "a", "b", "c", "loose", "fvars", "params", "axioms", "copy"],
    ExpressionArrays ["prefix", "entry", "len", "loose", "fvars", "copy"],
    /// The part of a slot that a unit opens. `value` is one plus an expression,
    /// or zero.
    Openings ["symbol", "kind", "universes", "type", "value", "name", "components", "axioms", "role", "rank"],
    /// A declaration interface that a unit assumes.
    Imports ["symbol", "address", "info", "axioms", "fields", "rules", "bind_type", "bind_value"],
    /// The layout of the rows of one rule. Row IDs are contiguous by shape.
    Shapes ["rule", "first_row", "first_field"],
    /// `premise` is the premise index for a premise rank, and zero otherwise.
    ShapeFields ["name", "kind", "premise"],
    /// `premise` is the first of the node's premises.
    Nodes ["row", "premise"],
    /// `slot` is zero for a structural premise and one plus the index of a
    /// ranked one. `origin` is an `Origin`.
    Premises ["slot", "origin", "source"],
    /// Consecutive nodes that depend on each other, by increasing `first`.
    Groups ["first", "count"],
    /// Starts of each unit's part of the tables below.
    Units ["name", "node", "root", "import", "export"],
    UnitNames ["text"],
    /// Nodes in recorded order, repetitions included.
    UnitNodes ["node"],
    UnitRoots ["node"],
    UnitImports ["import"],
    UnitExports ["symbol"],
    /// Six records per unit, one for each `StoreKind`.
    UnitStores ["providers", "run", "object"],
    /// Consecutive local IDs `(seq + i) * providers + tag`.
    UnitRuns ["seq", "tag", "len"],
    /// Graph IDs in the order given by the runs.
    UnitObjects ["object"],
}

pub const FIXED_TABLES: usize = Table::ALL.len();

/// A table of the file: a fixed one, or the row matrix of a shape. The fields
/// of a row are one plus its rank, or zero, and then its operands.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum TableId {
    Fixed(Table),
    Rows(usize),
}

impl From<Table> for TableId {
    fn from(table: Table) -> Self {
        Self::Fixed(table)
    }
}

impl TableId {
    pub fn index(self) -> usize {
        match self {
            Self::Fixed(table) => table as usize,
            Self::Rows(shape) => FIXED_TABLES + shape,
        }
    }
}

macro_rules! codes {
    ($($(#[$doc:meta])* $name:ident { $($(#[$vdoc:meta])* $variant:ident),+ $(,)? })*) => {
        #[cfg(test)]
        fn append_codes(layout: &mut String) {
            use std::fmt::Write;
            $(
                for code in $name::ALL {
                    writeln!(layout, "{} {code:?} {}", stringify!($name), code.code()).unwrap();
                }
            )*
        }

        $(
            $(#[$doc])*
            #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
            #[repr(u8)]
            pub enum $name { $($(#[$vdoc])* $variant),+ }

            impl $name {
                pub const ALL: &'static [Self] = &[$(Self::$variant),+];
                pub fn code(self) -> u64 {
                    self as u64
                }
                pub fn from_code(code: u64) -> Result<Self> {
                    match usize::try_from(code).ok().and_then(|i| Self::ALL.get(i)) {
                        Some(&value) => Ok(value),
                        None => bail!(concat!("invalid ", stringify!($name), " code {}"), code),
                    }
                }
            }
        )*
    };
}

codes! {
    /// The kind of declaration in an opening.
    OpeningKind {
        Axiom, Definition, Theorem, Opaque, Inductive, Constructor,
        Recursor, Quot, QuotMk, QuotLift, QuotInd,
    }
    /// The role of the slot in the unit that opens it.
    OpeningRole { Imported, Admitted, Private }
    /// The first word of each pair in an opening's name component list.
    NameTag { Str, Num }
    /// What an operand of a row means: a graph ID or a number.
    Kind {
        Expression, Level, ExpressionArray, LevelArray,
        /// A row of `Symbols`. The unit's store has the opening.
        Slot,
        AxiomSet,
        /// A number that does not depend on where the row is used.
        Natural,
        Digest,
        /// A list of digests.
        Digests,
        /// The rank of a premise of this row, zero if it is imported.
        PremiseRank,
        /// A rank of an admission in the row's unit, stored as an operand.
        AdmissionRank,
    }
    /// What `source` is in a premise.
    Origin {
        /// A node with a smaller ID.
        Node,
        /// A symbol from another unit.
        Import,
        /// A node of the same group, in any order.
        Group,
    }
    /// The local stores of a unit, in file order. Objects of `Slots` are
    /// openings, whose `symbol` is what rows and expressions refer to.
    StoreKind { AxiomSets, Levels, LevelArrays, Expressions, ExpressionArrays, Slots }
    /// Operands in `a` and `b`.
    LevelTag {
        Zero,
        /// Level.
        Succ,
        /// Level, level.
        Max,
        /// Level, level.
        Imax,
        /// Parameter index.
        Param,
    }
    /// Operands in `a`, `b` and `c`.
    ExpressionTag {
        /// De Bruijn index.
        Bvar,
        /// Level of the variable, type.
        Fvar,
        /// Universe level.
        Sort,
        /// Symbol, level array.
        Const,
        /// Function, argument.
        App,
        /// Domain, body.
        Lam,
        /// Domain, body.
        Pi,
        /// Type, value, body.
        Let,
        /// Symbol, field index, target.
        Proj,
        /// Text of little-endian u32 digits.
        Nat,
        /// UTF-8 text.
        Str,
    }
}

impl StoreKind {
    /// The table of the store's objects.
    pub fn table(self) -> Table {
        match self {
            Self::AxiomSets => Table::AxiomSets,
            Self::Levels => Table::Levels,
            Self::LevelArrays => Table::LevelArrays,
            Self::Expressions => Table::Expressions,
            Self::ExpressionArrays => Table::ExpressionArrays,
            Self::Slots => Table::Openings,
        }
    }
}

impl Kind {
    /// The table an operand refers to.
    pub fn table(self) -> Option<Table> {
        Some(match self {
            Self::Expression => Table::Expressions,
            Self::Level => Table::Levels,
            Self::ExpressionArray => Table::ExpressionArrays,
            Self::LevelArray => Table::LevelArrays,
            Self::Slot => Table::Symbols,
            Self::AxiomSet => Table::AxiomSets,
            Self::Natural | Self::PremiseRank | Self::AdmissionRank => return None,
            Self::Digest => Table::Digests,
            Self::Digests => Table::Lists,
        })
    }
}

/// Which premise of a row an edge discharges.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Slot {
    /// The premise whose rank is in the row's `Kind::PremiseRank` field of
    /// this index.
    Ranked(u32),
    Structural,
}

impl Slot {
    pub fn code(self) -> u64 {
        match self {
            Self::Structural => 0,
            Self::Ranked(k) => u64::from(k) + 1,
        }
    }
    pub fn from_code(code: u64) -> Result<Self> {
        Ok(match code {
            0 => Self::Structural,
            k => Self::Ranked((k - 1).try_into()?),
        })
    }
}

#[test]
fn graph_magic_identifies_the_table_and_code_layout() {
    use sha2::{Digest, Sha256};
    use std::fmt::Write;

    let mut layout = String::new();
    for &table in Table::ALL {
        writeln!(
            layout,
            "{} {table:?} {}",
            table as usize,
            table.fields().join(" ")
        )
        .unwrap();
    }
    append_codes(&mut layout);
    let digest = format!("{:x}", Sha256::digest(layout.as_bytes()));
    assert_eq!(
        (crate::MAGIC, digest.as_str()),
        (
            b"VLEANDG1",
            "e70f50ad27deb90bf1aa835421ed088c10d29ae1120f9347de88d4baf5b3e5fe"
        ),
        "A changed layout needs a new graph magic.\n{layout}"
    );
}
