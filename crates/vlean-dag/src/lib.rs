//! The derivation graph of one library as flat tables in one file.
//!
//! A *node* is one derivation step: an exact rule row together with the
//! ordered providers of the premises it used. Nodes, rows and the objects they
//! mention each occur once per recording partition. The file does
//! not depend on how the graph is later divided into proofs.
//!
//! A node's ID exceeds the IDs of its providers, except in a *group*: a run of
//! nodes that use one another's conclusions, as the steps that publish a nested
//! inductive block do. A proof needs all of a group or none of it.
//!
//! This crate knows the layout and nothing about recording, certificates or
//! checking. `README.md` specifies the format for readers in other languages.
//! A file is untrusted: reading one gives in-range IDs and no cycles outside
//! groups, and says nothing about the truth of any step.
mod check;
mod directory;
mod library;
mod read;
mod schema;
mod write;

pub use directory::{Directory, TableInfo};
pub use library::{
    begin_standalone, export_reader, write_library, write_standalone, FollowingLibrary, Library,
    PARTITIONED_MAGIC,
};
pub use read::{Dag, Data, Field, Node, Premise, Reader, Row, Shape, Source, Store, Unit};
pub use schema::{
    ExpressionTag, Kind, LevelTag, NameTag, OpeningKind, OpeningRole, Origin, Slot, StoreKind,
    Table, TableId, FIXED_TABLES,
};
pub use write::{Section, TableSpec, Writer};

/// Eight bytes, including the format version.
pub const MAGIC: &[u8; 8] = b"VLEANDG1";

#[cfg(doctest)]
#[doc = include_str!("../README.md")]
struct Readme;
