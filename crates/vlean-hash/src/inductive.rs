//! Hashes of inductive block interfaces, with symbolic references to local members.
use crate::{hash_tagged, tag, Digest, Result};

/// The position of a declaration in its block, including auxiliary recursors.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct Member {
    pub role: u64,
    pub i: u64,
    pub j: u64,
}

impl Member {
    pub fn fields(self) -> [u64; 3] {
        [self.role, self.i, self.j]
    }

    /// Used in place of the ordinary declaration address inside a relative interface.
    pub fn reference(self) -> Result<Digest> {
        hash_tagged(tag::MEMBER_REFERENCE, &self.fields(), &[])
    }

    pub fn interface(self, info: Digest) -> Result<Digest> {
        hash_tagged(tag::MEMBER_INTERFACE, &self.fields(), &[info])
    }
}

pub fn interface_root(interfaces: &[Digest]) -> Result<Digest> {
    hash_tagged(
        tag::MEMBER_INTERFACES,
        &[interfaces.len() as u64],
        interfaces,
    )
}

/// Bind the structural specification and separately openable interface commitment.
pub fn bind_block(structure: Digest, interfaces: Digest) -> Digest {
    hash_tagged(tag::BLOCK_INTERFACE, &[], &[structure, interfaces]).unwrap()
}
