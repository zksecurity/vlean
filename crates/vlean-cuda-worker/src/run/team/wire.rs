//! Private parent/child connection. Only short table metadata uses JSON.
//! Keep bulk columns packed as canonical field elements, without exposing
//! their in-memory representation or requiring a second full-size buffer.
use super::*;
use p3_field::{PrimeCharacteristicRing, PrimeField32};
use vlean_hash::F;
const BLOCK: usize = 64 * 1024;
const MAX_HEADER: usize = 16 << 20;
fn words<T: Copy>(out: &mut impl Write, values: &[T], encode: impl Fn(T) -> u32) -> Result<()> {
    let mut buffer = vec![0; BLOCK];
    for chunk in values.chunks(BLOCK / 4) {
        for (src, dest) in chunk.iter().zip(buffer.as_chunks_mut::<4>().0) {
            dest.copy_from_slice(&encode(*src).to_le_bytes());
        }
        out.write_all(&buffer[..chunk.len() * 4])?;
    }
    Ok(())
}

fn read_words<T>(input: &mut impl Read, len: usize, decode: impl Fn(u32) -> T) -> Result<Vec<T>> {
    let mut values = Vec::new();
    values.try_reserve_exact(len)?;
    let mut buffer = vec![0; BLOCK];
    while values.len() < len {
        let n = (len - values.len()).min(BLOCK / 4) * 4;
        input.read_exact(&mut buffer[..n])?;
        values.extend(
            buffer[..n]
                .as_chunks::<4>()
                .0
                .iter()
                .map(|w| decode(u32::from_le_bytes(*w))),
        );
    }
    Ok(values)
}

pub fn bytes(k: &KernelInputs) -> u64 {
    4 * (k.inputs.len() + k.index.len() + k.records.len()) as u64
}

pub fn send(out: &mut impl Write, index: usize, b: &Batch, k: &KernelInputs) -> Result<()> {
    let header = serde_json::to_vec(&(
        index,
        b,
        &k.tables,
        &k.spans,
        &k.buses,
        &k.public,
        [k.inputs.len(), k.index.len(), k.records.len()],
    ))?;
    ensure!(header.len() <= MAX_HEADER, "oversized worker header");
    out.write_all(&(header.len() as u32).to_le_bytes())?;
    out.write_all(&header)?;
    words(out, &k.inputs, |v| v.as_canonical_u32())?;
    words(out, &k.index, |v| v)?;
    words(out, &k.records, |v| v.as_canonical_u32())?;
    Ok(())
}
pub fn receive(input: &mut impl Read) -> Result<Option<(usize, Batch, KernelInputs)>> {
    let mut size = [0; 4];
    input.read_exact(&mut size)?;
    let len = u32::from_le_bytes(size) as usize;
    if len == 0 {
        return Ok(None);
    }
    ensure!(len <= MAX_HEADER, "oversized worker header");
    let mut header = vec![0; len];
    input.read_exact(&mut header)?;
    let (index, b, tables, spans, buses, public, [ni, nx, nr]) =
        serde_json::from_slice::<(_, _, _, _, _, _, [usize; 3])>(&header)?;
    Ok(Some((
        index,
        b,
        KernelInputs {
            tables,
            spans,
            buses,
            public,
            inputs: read_words(input, ni, F::from_u32)?,
            index: read_words(input, nx, |v| v)?,
            records: read_words(input, nr, F::from_u32)?,
            declarations: None,
        },
    )))
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn block_edges_and_truncation() {
        for len in [0, 1, BLOCK / 4 - 1, BLOCK / 4, BLOCK / 4 + 1] {
            let input: Vec<_> = (0..len as u32)
                .map(|i| F::from_u32(F::ORDER_U32 - 1 - i))
                .collect();
            let mut buf = vec![];
            words(&mut buf, &input, |v| v.as_canonical_u32()).unwrap();
            assert_eq!(
                read_words(&mut buf.as_slice(), len, F::from_u32).unwrap(),
                input
            );
            assert!(read_words(&mut buf.as_slice(), len + 1, F::from_u32).is_err());
        }
    }
}
