//! Checks shared by the standalone address reader and VLean declaration openings.
use super::error::{Error, Result};
use vlean_hash::{self as h, role, tag};

/// Check a declaration address preimage and return the parameters after its domain.
/// Payload entries are opaque digests. The caller hashes them only after these
/// checks establish the tag, header bounds and exact arity.
pub fn address_parameters(tag: u32, fields: &[u64], payload_len: usize) -> Result<&[u64]> {
    let params = fields
        .strip_prefix(&h::ADDRESS_FIELDS)
        .ok_or_else(|| domain_error(fields))?;
    let valid = match (tag, params, payload_len) {
        (tag::ADDR_AXIOM | tag::ADDR_THM, [_], 2)
        | (tag::ADDR_DEF | tag::ADDR_OPAQUE, [_], 3)
        | (tag::ADDR_MEMBER, [role::INDUCTIVE | role::RECURSOR, _, 0], 1)
        | (tag::ADDR_MEMBER, [role::CONSTRUCTOR, _, _], 1) => true,
        (tag::ADDR_QUOT, [kind], 1) => *kind < 4,
        _ => false,
    };
    if !valid || params.iter().any(|&p| p >= u64::from(h::SMALL_LIMIT)) {
        return Err(Error::invalid("invalid declaration address preimage"));
    }
    Ok(params)
}

fn domain_error(fields: &[u64]) -> Error {
    let expected = format!(
        "expected {:?} scheme {} for Lean {}",
        h::ADDRESS_SCOPE,
        h::ADDRESS_VERSION,
        h::LEAN_VERSION
    );
    let Some(&[a, b, c, version]) = fields.first_chunk::<4>() else {
        return Error::invalid(format!("missing declaration address domain, {expected}"));
    };
    if [a, b, c].iter().any(|&w| w >= 1 << 24) || version >= u64::from(h::SMALL_LIMIT) {
        return Error::invalid(format!("malformed declaration address domain, {expected}"));
    }
    let scope: Vec<_> = [a, b, c]
        .into_iter()
        .flat_map(|w| w.to_be_bytes().into_iter().skip(5))
        .collect();
    let [scheme, major, minor, patch] = (version as u32).to_be_bytes();
    Error::invalid(format!(
        "wrong declaration address domain, found \"{}\" scheme {scheme} for Lean {major}.{minor}.{patch}, {expected}",
        scope.escape_ascii()
    ))
}
