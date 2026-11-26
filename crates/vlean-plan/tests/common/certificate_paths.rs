use eyre::Result;

pub fn ordinary_certificates(
    run: &std::path::Path,
    plan: &vlean_plan::Plan,
) -> Result<Vec<(usize, std::path::PathBuf)>> {
    use vlean_hash as h;

    plan.batches
        .iter()
        .enumerate()
        .filter(|(i, _)| !plan.pieces.contains_key(i))
        .map(|(i, b)| {
            let imports = b
                .imports
                .iter()
                .map(|item| h::from_u32s(item.core))
                .collect::<Vec<_>>();
            let exports = b
                .export_payloads
                .iter()
                .map(|&[address, info, axioms]| {
                    h::core(
                        &h::from_u32s(address),
                        &h::from_u32s(info),
                        &h::from_u32s(axioms),
                    )
                })
                .collect::<Vec<_>>();
            let key = h::to_u32s(&h::compress(
                &h::import_fold(&imports)?,
                &h::export_tree(&exports),
            ))
            .map(|x| format!("{x:08x}"))
            .concat();
            Ok((i, run.join("certificates").join(format!("{key}.bin"))))
        })
        .collect()
}
