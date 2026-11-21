use super::*;
use std::sync::{Mutex, OnceLock};
use vlean_cert::{ArrayNode, ExpressionArray, Fields, Format};
use vlean_refcheck::{CheckedBatch, Error};

#[path = "../../../vlean-refcheck/tests/replay/judgment_boundary.rs"]
mod judgment_boundary;
#[path = "../../../vlean-refcheck/tests/replay/judgment_boundary_projection.rs"]
mod judgment_boundary_projection;

fn check(cert: &Certificate) -> Result<CheckedBatch, Error> {
    let native = vlean_refcheck::check(cert);
    static CIRCUIT: OnceLock<
        Mutex<(
            KernelCircuit,
            openvm_stark_backend::keygen::types::MultiStarkVerifyingKey<vlean_spike::SC>,
        )>,
    > = OnceLock::new();
    let guard = CIRCUIT
        .get_or_init(|| {
            let circuit = KernelCircuit::new();
            let (_, vk) = circuit.keygen(&engine());
            Mutex::new((circuit, vk))
        })
        .lock()
        .unwrap_or_else(|e| e.into_inner());
    let (circuit, vk) = &*guard;
    match circuit.traces(cert, vk) {
        Ok(traces) => match &native {
            Ok(batch) => {
                engine().debug(&circuit.airs(), &proving_ctx(&traces));
                for (index, digest) in [
                    (IMPORTS_AIR, batch.import_chain),
                    (EXPORTS_AIR, batch.export_root),
                ] {
                    assert_eq!(
                        traces[index].as_ref().unwrap().public_values,
                        hash::from_u32s(digest)
                    );
                }
            }
            Err(e) => reject_trace(&engine(), circuit, &traces, &e.to_string()),
        },
        Err(e) => assert!(
            native.is_err(),
            "native accepted, kernel witness failed: {e}"
        ),
    }
    native
}

fn emit(text: &str, names: &[&str]) -> (Certificate, vlean_import::Import) {
    let mut source = vlean_import::Import::new();
    source.read(Cursor::new(text)).unwrap();
    let (env, ds) = env::load(Cursor::new(text)).unwrap();
    let boundary = Boundary::from_export(&env, &ds, &mut source).unwrap();
    let names = names.iter().map(|s| s.to_string()).collect::<Vec<_>>();
    let cert = emit_selected(env, ds, boundary, &names).unwrap();
    (cert, source)
}

fn n(row: &RuleInstance, name: &str) -> u64 {
    let Field::Integer(value) = row.fields[name] else {
        panic!("expected integer {name}")
    };
    value
}

fn row_mut<'a>(cert: &'a mut Certificate, rule: &str) -> &'a mut RuleInstance {
    cert.rules.iter_mut().find(|row| row.rule == rule).unwrap()
}

fn set(row: &mut RuleInstance, field: &str, value: u64) {
    *row.fields.get_mut(field).unwrap() = Field::Integer(value);
}

fn reject(cert: &Certificate, reason: &str) {
    let error = check(cert).unwrap_err().to_string();
    assert!(error.contains(reason), "expected {reason:?}, got {error:?}");
}
fn zero_row(rule: &str, rank: u64) -> RuleInstance {
    use vlean_cert::schema::{catalog, FieldType};
    let schema = catalog().rule(rule).unwrap();
    let mut fields: Fields = schema
        .fields
        .iter()
        .map(|(name, kind)| {
            let value = match kind {
                FieldType::Digest => Field::Digest([0; 8]),
                FieldType::Digests => Field::Digests(vec![]),
                _ => Field::Integer(0),
            };
            (name.clone(), value)
        })
        .collect();
    for (index, premise) in schema.premises.iter().enumerate() {
        if premise.optional_equal.is_none() {
            fields.insert(format!("premise_{index}_rank"), Field::Integer(0));
        }
    }
    let row = RuleInstance {
        rule: rule.into(),
        fields,
        rank: Some(rank),
    };
    catalog().validate_rule_shape(&row).unwrap();
    row
}

#[test]
#[ignore = "production kernel proofs"]
fn judgment_piece_proof() {
    use openvm_stark_sdk::config::app_params_with_100_bits_security;
    use p3_matrix::Matrix;
    use std::time::Instant;
    use vlean_spike::kernel::circuit::prove;

    let (p, c) = judgment_boundary::sort_split();
    let mut mixed = emit(PHASE, &["baseP"]).0;
    let opening = p.boundary.as_ref().unwrap().exports[0].clone();
    judgment_boundary::mixed(&mut mixed).exports.push(opening);
    let circuit = KernelCircuit::new();
    let engine = Engine::new(app_params_with_100_bits_security(24));
    let (pk, vk) = circuit.keygen(&engine);
    for (label, cert) in [("producer", p), ("consumer", c), ("mixed", mixed)] {
        let reference = vlean_refcheck::check(&cert).unwrap();
        let traces = circuit.traces(&cert, &vk).unwrap();
        let mut cells = 0;
        for (i, t) in traces.iter().enumerate() {
            if let Some(t) = t {
                let air = circuit.air_name(i).unwrap();
                let rows = t.matrix.height();
                cells += rows * t.matrix.width;
                if air.starts_with("judgment-")
                    || air.starts_with("open-expression")
                    || air.starts_with("digest-")
                    || air == "poseidon2"
                {
                    eprintln!(
                        "{label} {air} padded_rows={rows} cells={}",
                        rows * t.matrix.width
                    );
                }
            }
        }
        let start = Instant::now();
        let proof = prove(&engine, &pk, &traces).unwrap();
        eprintln!("{label} cells={cells} prove_time={:?}", start.elapsed());
        engine.verify(&vk, &proof).unwrap();
        assert_eq!(
            proof.public_values[IMPORTS_AIR],
            hash::from_u32s(reference.import_chain)
        );
        assert_eq!(
            proof.public_values[EXPORTS_AIR],
            hash::from_u32s(reference.export_root)
        );
    }
}
