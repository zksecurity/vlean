//! A minimal derivation search: builds the trees the checker reads, following the executable Lean
//! producers of `fv/Proof/Families/` (`NestedDefinitionChain.lean` `headReduce`,
//! `NestedPublicCompareCertificate.lean`, `NestedPublicInferCertificate.lean` `inferAtTypeG`, …).
//!
//! This module is the producer side only. Nothing in `judgment` or `check` calls it, and whatever
//! it returns is accepted only after the checker has checked it. A search that fails returns
//! `None`; it never decides a premise.

pub mod cert;
pub mod core;
pub mod readings;
pub mod select;
pub mod walk;
