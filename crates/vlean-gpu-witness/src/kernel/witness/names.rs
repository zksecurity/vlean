use super::*;
use vlean_cert::NameComponent;

impl Witness {
    pub(super) fn name_components(&mut self, components: &[NameComponent]) -> Result<bool> {
        let mut previous = hash::name_anon();
        let mut scoped = false;
        for (i, part) in components.iter().enumerate() {
            previous = self.name_part(previous, i as u64 + 1, part, scoped)?;
            scoped = part.macro_scoped(scoped);
        }
        Ok(scoped)
    }

    pub(super) fn name_part(
        &mut self,
        parent: Digest,
        depth: u64,
        part: &NameComponent,
        parent_scoped: bool,
    ) -> Result<Digest> {
        let key = (parent, depth, part.clone());
        if let Some(&digest) = self.name_parts.get(&key) {
            return Ok(digest);
        }
        let mut previous = parent;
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
            field(&mut row, "depth", depth)?;
            field(&mut row, "remaining", (words.len() - offset) as u64)?;
            field(&mut row, "numeric", u64::from(tag == hash::tag::NAME_NUM))?;
            limbs(&mut row, "previous", previous);
            field(
                &mut row,
                "macro-scoped",
                u64::from(part.macro_scoped(parent_scoped)),
            )?;
            if first {
                field(&mut row, "parent-scoped", u64::from(parent_scoped))?;
            }
            let mut block = if first {
                hash::header(tag, &[words.len() as u64])?
            } else {
                hash::ZERO
            };
            for (j, &word) in words[offset..end].iter().enumerate() {
                field(&mut row, Key::from("word").index(j), u64::from(word))?;
                block[j + if first { 2 } else { 0 }] = F::from_u32(word);
            }
            previous = if first {
                hash::hash(&block, &[previous])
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
        self.name_parts.insert(key, previous);
        Ok(previous)
    }
}
