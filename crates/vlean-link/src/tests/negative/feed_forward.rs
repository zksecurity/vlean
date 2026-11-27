//! Every compression lookup of the six link AIRs, with the raw permutation half and with the
//! feed-forward of the wrong operand in place of the digest. The stock table may supply any
//! `(input, left8(P(input)))`, so the lookup tables are rebuilt from the changed witness.
use super::*;
use std::array::from_fn;

fn raw(message: &[F]) -> Digest {
    hash::permute(message[..16].try_into().unwrap())[..8]
        .try_into()
        .unwrap()
}

// Compression lookups of one row with a nonzero count.
fn hashes(f: &Fixture, table: usize, row: usize) -> Vec<Vec<F>> {
    let messages = local::row_messages(f, table, row).at_bus.remove(&HASH);
    messages.into_iter().flatten().map(|(m, _)| m).collect()
}

// Every place of the row that holds this digest.
fn cells(f: &Fixture, table: usize, row: usize, digest: &Digest) -> Vec<usize> {
    let m = &f.traces[table].common_main;
    let values = &m.values[row * m.width..(row + 1) * m.width];
    (0..=m.width - 8)
        .filter(|&c| values[c..c + 8] == digest[..])
        .collect()
}

#[test]
fn every_link_compression_rejects_raw_and_wrong_operand_outputs() {
    type Build = fn() -> Fixture;
    let builds: [(Build, bool); 2] = [
        (Fixture::standard, true),
        (|| Fixture::new(0, &payloads(), export_root()), false),
    ];
    let mut lookups = [0usize; 6];
    let mut from_zero = [0usize; 6];
    let mut refused = 0;
    for (build, complete) in builds {
        let honest = build();
        if complete {
            for table in 0..6 {
                honest.check_row(table);
            }
            honest.balances(None);
        }
        honest.balances(Some(HASH));
        for table in 0..6 {
            for row in 0..honest.traces[table].common_main.height() {
                for m in hashes(&honest, table, row) {
                    let permuted = raw(&m);
                    assert_eq!(m[16..], permuted);
                    let left: Digest = m[..8].try_into().unwrap();
                    let right: Digest = m[8..16].try_into().unwrap();
                    let digest = hash::compress(&left, &right);
                    let held = cells(&honest, table, row, &digest);
                    assert!(!held.is_empty(), "table {table} row {row} holds its digest");
                    lookups[table] += 1;
                    from_zero[table] += usize::from(left == ZERO);
                    let wrong: [Digest; 2] = [permuted, from_fn(|i| permuted[i] + right[i])];
                    for (kind, value) in wrong.into_iter().enumerate() {
                        let mut f = build();
                        let matrix = &mut f.traces[table].common_main;
                        for &c in &held {
                            matrix.values[row * matrix.width + c..][..8].copy_from_slice(&value);
                        }
                        let sent = [left, right, from_fn(|i| value[i] - left[i])].concat();
                        assert!(hashes(&f, table, row).contains(&sent));
                        let supplied = sent[16..] == raw(&sent);
                        // The raw half is the digest exactly when the left input is ZERO.
                        let same = if kind == 0 {
                            left == ZERO
                        } else {
                            left == right
                        };
                        assert_eq!(supplied, same, "table {table} row {row} kind {kind}");
                        if !same {
                            f.refresh_lookup_tables();
                            rejected(
                                || f.balances(Some(HASH)),
                                "LogUp multiset equality check failed",
                            );
                            refused += 1;
                        }
                    }
                }
            }
        }
    }
    eprintln!("lookups per table {lookups:?}, from ZERO {from_zero:?}, {refused} refused");
    assert!(lookups.iter().all(|&n| n > 0), "{lookups:?}");
    // Only the import fold absorbs a header in the AIR. Every other header is a folded constant.
    assert_eq!(from_zero, [0, 2, 0, 0, 0, 0]);
}

// The folded constants are the absorbed bare tag headers.
#[test]
fn folded_link_headers_are_the_absorbed_tags() {
    for tag in [tag::CORE, tag::LEAF, tag::NODE, tag::EXPORT_NODE] {
        let mut bare = ZERO;
        bare[0] = F::from_u32(tag);
        let folded: Digest = hash_start(tag);
        assert_eq!(folded, raw(&[ZERO, bare].concat()));
        assert_eq!(folded, hash::compress(&ZERO, &bare));
    }
}
