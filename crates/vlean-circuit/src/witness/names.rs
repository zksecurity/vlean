use super::*;
use vlean_cert::NameComponent;

impl Witness {
    pub(super) fn name_components(&mut self, components: &[NameComponent]) -> Result<()> {
        let mut previous = hash::name_anon();
        for (i, part) in components.iter().enumerate() {
            let (tag, words) = match part {
                NameComponent::Str(s) => (hash::tag::NAME_STR, hash::code_points(s)),
                NameComponent::Num(n) => (hash::tag::NAME_NUM, hash::nat_digits(n)?),
            };
            let mut offset = 0;
            loop {
                let first = offset == 0;
                let width = if first { hash::INLINE } else { 8 };
                let end = (offset + width).min(words.len());
                let mut row = valid();
                field(&mut row, "depth", i as u64 + 1)?;
                field(&mut row, "remaining", (words.len() - offset) as u64)?;
                field(&mut row, "numeric", u64::from(tag == hash::tag::NAME_NUM))?;
                limbs(&mut row, "previous", previous);
                let mut block = if first {
                    hash::header(tag, &[words.len() as u64])?
                } else {
                    hash::ZERO
                };
                for (j, &word) in words[offset..end].iter().enumerate() {
                    field(&mut row, &format!("word{j}"), u64::from(word))?;
                    block[j + if first { 2 } else { 0 }] = F::from_u32(word);
                }
                previous = if first {
                    hash::compress(&block, &previous)
                } else {
                    hash::compress(&previous, &block)
                };
                self.row(
                    if first {
                        "name-component"
                    } else {
                        "name-chunk"
                    },
                    row,
                );
                if end == words.len() {
                    break;
                }
                offset = end;
            }
        }
        Ok(())
    }
}
