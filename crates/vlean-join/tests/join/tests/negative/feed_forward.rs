//! Both absorptions of the Rearrange item node, with the raw permutation half and with the
//! feed-forward of the wrong operand in place of the digest.
use super::*;

fn raw(left: &Digest, right: &Digest) -> Digest {
    hash::permute([*left, *right].concat().try_into().unwrap())[..8]
        .try_into()
        .unwrap()
}

fn plus(a: &Digest, b: &Digest) -> Digest {
    from_fn(|i| a[i] + b[i])
}

// ItemRow: x at 11..19, left at 27..35, right at 35..43, mid at 43..51.
#[test]
fn join_item_absorptions_reject_raw_and_wrong_operand_outputs() {
    let honest = rearrange();
    honest.check(&[]);
    let branch = &honest.rows[1].1.row;
    assert_eq!(branch[2], F::ONE);
    let digest = |at: usize| -> Digest { branch[at..at + 8].try_into().unwrap() };
    let (x, left, right, mid) = (digest(11), digest(27), digest(35), digest(43));
    let seed = hash::hash_tagged(hash::tag::NODE, &[], &[]).unwrap();
    assert_eq!(mid, plus(&raw(&seed, &left), &seed));
    assert_eq!(x, plus(&raw(&mid, &right), &mid));
    assert_ne!(seed, left);
    assert_ne!(mid, right);

    // Second absorption. The changed root travels through the public statement, so the item bus
    // stays balanced and only the compression lookup is unsupplied.
    for wrong in [raw(&mid, &right), plus(&raw(&mid, &right), &right)] {
        let mut f = rearrange();
        f.rows[1].1.row[11..19].copy_from_slice(&wrong);
        f.rows[0].1.pv[8..16].copy_from_slice(&wrong);
        f.check(&[Failure::Bus(HASH)]);
    }
    // First absorption. The second one continues honestly from the changed state.
    for wrong in [raw(&seed, &left), plus(&raw(&seed, &left), &left)] {
        let mut f = rearrange();
        let root = hash::compress(&wrong, &right);
        f.rows[1].1.row[43..51].copy_from_slice(&wrong);
        f.rows[1].1.row[11..19].copy_from_slice(&root);
        f.rows[0].1.pv[8..16].copy_from_slice(&root);
        f.check(&[Failure::Bus(HASH)]);
    }
    // The bare tag header is no longer a usable first state.
    let mut bare = hash::ZERO;
    bare[0] = F::from_u32(hash::tag::NODE);
    let mut f = rearrange();
    let state = hash::compress(&bare, &left);
    let root = hash::compress(&state, &right);
    f.rows[1].1.row[43..51].copy_from_slice(&state);
    f.rows[1].1.row[11..19].copy_from_slice(&root);
    f.rows[0].1.pv[8..16].copy_from_slice(&root);
    f.check(&[Failure::Bus(HASH)]);
}
