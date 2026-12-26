//! Compare Link boundary tables and lookup order with the independent CPU prover.
use eyre::Result;
use vlean_gpu_witness::link::{self, Boundary, Opening};
use vlean_hash::{self as hash, tag, ZERO};

fn compare(boundary: &Boundary<'_>) -> Result<()> {
    let imports = boundary
        .imports
        .iter()
        .map(|o| vlean_prove::Opening {
            core: o.core,
            path: o.path.clone(),
        })
        .collect::<Vec<_>>();
    let reference = vlean_prove::Boundary {
        before: boundary.before,
        anchor: boundary.anchor,
        anchor_path: boundary.anchor_path,
        append: boundary.append,
        imports: &imports,
        export_payloads: boundary.export_payloads,
    };
    let start = std::time::Instant::now();
    let (a, t, r) = vlean_prove::link::traces(&reference)?;
    let serial = start.elapsed();
    let start = std::time::Instant::now();
    let (b, u, s) = link::traces(boundary)?;
    eprintln!(
        "{} imports, CPU {:?}, GPU host {:?}",
        imports.len(),
        serial,
        start.elapsed()
    );
    for (x, y) in std::iter::once((&a, &b)).chain(t.iter().zip(&u)) {
        assert_eq!(x.public_values, y.public_values);
        assert_eq!(x.common_main.width, y.common_main.width);
        assert!(x.common_main.values == y.common_main.values);
    }
    assert!(r.compress == s.compress);
    assert!(r.bytes == s.bytes);
    assert!(r.powers == s.powers);
    Ok(())
}

#[test]
fn link_imports_in_order() -> Result<()> {
    let other = hash::compress(&ZERO, &ZERO);
    let leaf_start = hash::hash_tagged(tag::LEAF, &[], &[])?;
    let left = hash::compress(&leaf_start, &ZERO);
    let right = hash::compress(&leaf_start, &other);
    let initial = hash::hash_tagged(tag::NODE, &[], &[])?;
    let pair = hash::compress(&hash::compress(&initial, &left), &right);
    let before = hash::compress(&hash::compress(&initial, &pair), &left);
    let imports = (0..4101)
        .map(|i| {
            let mut path = vec![link::Level {
                current_on_right: false,
                sibling: left,
            }];
            if i % 3 == 0 {
                path[0] = link::Level {
                    current_on_right: true,
                    sibling: pair,
                };
            } else {
                path.insert(
                    0,
                    link::Level {
                        current_on_right: i % 3 == 2,
                        sibling: if i % 3 == 2 { left } else { right },
                    },
                );
            }
            Opening {
                core: if i % 3 == 2 { other } else { ZERO },
                path,
            }
        })
        .collect::<Vec<_>>();
    let boundary = |imports| Boundary {
        before,
        anchor: before,
        anchor_path: &[],
        append: true,
        imports,
        export_payloads: &[[ZERO; 3]; 3],
    };
    for n in [0, 1, 63, 64, 65, 4101] {
        let b = boundary(&imports[..n]);
        compare(&b)?;
        compare(&Boundary {
            append: false,
            export_payloads: &[],
            ..b
        })?;
    }
    let mut bad = imports.clone();
    bad[4097].path[0].sibling = ZERO;
    assert!(link::traces(&boundary(&bad)).is_err());
    Ok(())
}

#[test]
#[ignore = "set VLEAN_LINK_PLAN to a sealed plan and VLEAN_LINK_BATCHES to comma-separated indices"]
fn recorded_boundaries() -> Result<()> {
    let dir = std::path::PathBuf::from(std::env::var("VLEAN_LINK_PLAN")?);
    let plan = vlean_gpu_plan::Plan::load(&dir)?;
    for index in std::env::var("VLEAN_LINK_BATCHES")?.split(',') {
        plan.batches[index.parse::<usize>()?].with_boundary(&dir, compare)?;
    }
    Ok(())
}
