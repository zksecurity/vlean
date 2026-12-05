use super::*;
use vlean_cert::NameComponent;

impl Witness {
    pub(super) fn name_components(&mut self, components: &[NameComponent]) -> Result<bool> {
        let mut previous = hash::name_anon();
        let mut scoped = false;
        for (i, part) in components.iter().enumerate() {
            previous = self.name_part(previous, i as u64 + 1, part, false, scoped)?;
            scoped = part.macro_scoped(scoped);
        }
        Ok(scoped)
    }

    pub(super) fn name_part(
        &mut self,
        parent: Digest,
        depth: u64,
        part: &NameComponent,
        suffix: bool,
        parent_scoped: bool,
    ) -> Result<Digest> {
        let key = (parent, depth, part.clone(), suffix);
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
            if !suffix {
                field(
                    &mut row,
                    "macro-scoped",
                    u64::from(part.macro_scoped(parent_scoped)),
                )?;
                if first {
                    field(&mut row, "parent-scoped", u64::from(parent_scoped))?;
                }
            }
            if suffix {
                limbs(&mut row, "parent", parent);
                field(
                    &mut row,
                    "no-underscore",
                    u64::from(matches!(part, NameComponent::Str(s) if !s.contains('_'))),
                )?;
            }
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
                hash::hash(&block, &[previous])
            } else {
                hash::compress(&previous, &block)
            };
            self.row(
                if suffix && first {
                    "nested-name-component"
                } else if suffix {
                    "nested-name-chunk"
                } else if first {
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

impl Witness {
    pub(super) fn nested_constructor(
        &mut self,
        cert: &Certificate,
        rule: &vlean_cert::RuleInstance,
        row: &mut Inputs,
    ) -> Result<()> {
        let src = |key| &cert.slots.rows[read_id(rule, key) as usize].node;
        let owner = digest(src("c").name)?;
        let ctor = src("k");
        if let Some(suffix) = ctor.name_components.last() {
            let _ = self.name_part(owner, 1, suffix, true, false)?;
        }
        let (Field::Digests(member), Field::Digests(specs)) =
            (&rule.fields["member"], &rule.fields["specs"])
        else {
            return Err(eyre!("missing nested container opening"));
        };
        let Some((ty, pairs)) = member.split_first() else {
            return Ok(());
        };
        let (pairs, extra) = pairs.as_chunks::<2>();
        ensure!(extra.is_empty(), "incomplete constructor opening");
        let n = pairs.len() as u64;
        field(row, "ctor-count", n)?;
        let mut base = valid();
        field(&mut base, "count", n)?;
        field(&mut base, "selected", read_id(rule, "j"))?;
        limbs(&mut base, "owner", owner);
        limbs(&mut base, "wanted", digest(ctor.name)?);
        limbs(&mut base, "type", digest(*ty)?);
        let mut chain = hash::hash_tagged(hash::tag::IND_SPEC, &[n], &[owner, digest(*ty)?])?;
        limbs(&mut base, "state", chain);
        self.row("nested-selected-member", base.clone());
        for (i, [name, ty]) in pairs.iter().enumerate() {
            field(&mut base, "index", i as u64 + 1)?;
            limbs(&mut base, "previous", chain);
            limbs(&mut base, "item", digest(*name)?);
            limbs(&mut base, "type", digest(*ty)?);
            chain = hash::compress(&hash::compress(&chain, &digest(*name)?), &digest(*ty)?);
            limbs(&mut base, "state", chain);
            self.row("nested-selected-member", base.clone());
        }
        limbs(row, "selected-spec", chain);
        let fields = ["u", "np", "count"].map(|key| read_id(rule, key));
        let mut base = valid();
        for (key, x) in ["u", "params", "count"].into_iter().zip(fields) {
            field(&mut base, key, x)?;
        }
        field(&mut base, "selected", read_id(rule, "i"))?;
        limbs(&mut base, "wanted", chain);
        chain = hash::hash_tagged(hash::tag::ADDR_BLOCK, &fields, &[])?;
        limbs(&mut base, "state", chain);
        self.row("nested-selected-block", base.clone());
        for (i, spec) in specs.iter().enumerate() {
            field(&mut base, "index", i as u64 + 1)?;
            limbs(&mut base, "previous", chain);
            limbs(&mut base, "item", digest(*spec)?);
            chain = hash::compress(&chain, &digest(*spec)?);
            limbs(&mut base, "state", chain);
            self.row("nested-selected-block", base.clone());
        }
        Ok(())
    }
}
