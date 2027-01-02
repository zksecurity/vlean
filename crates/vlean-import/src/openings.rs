//! Optional retention of the inputs to the final two hashes of each declaration.
//! These are producer data. A consumer must authenticate both digests.
use super::{vh, Digest, Kind};
use vh::tag;

#[derive(Debug)]
pub struct Preimage(pub u32, pub Vec<u64>, pub Vec<Digest>);
pub type Opening = [Preimage; 2];

pub(super) fn simple(
    kind: Kind,
    u: u64,
    name: Digest,
    ty: Digest,
    value: Option<Digest>,
) -> Opening {
    let (a, i) = match kind {
        Kind::Axiom => (tag::ADDR_AXIOM, tag::INFO_AXIOM),
        Kind::Definition => (tag::ADDR_DEF, tag::INFO_DEF),
        Kind::Theorem => (tag::ADDR_THM, tag::INFO_THM),
        Kind::Opaque => (tag::ADDR_OPAQUE, tag::INFO_OPAQUE),
        _ => unreachable!(),
    };
    let mut payload = vec![name, ty];
    payload.extend(value);
    let public = if kind == Kind::Opaque {
        &payload[..2]
    } else {
        &payload[1..]
    };
    let info = Preimage(i, vec![u], public.to_vec());
    [Preimage(a, vh::address_fields(&[u]), payload), info]
}

pub(super) fn recursor(r: &vh::RecursorInfo) -> Preimage {
    let mut payload = vec![r.name, r.ty];
    payload.extend(r.rules.iter().map(|rule| vh::rec_rule(rule).unwrap()));
    Preimage(
        tag::INFO_REC,
        vec![
            r.u,
            r.num_params,
            r.num_indices,
            r.num_motives,
            r.num_minors,
            r.k as u64,
            r.rules.len() as u64,
        ],
        payload,
    )
}
