//! Statement addresses and the two outer hash inputs of each declaration.
use super::error::{Error, ErrorKind, Result};
use super::terms::{Memos, Own, Terms};
use super::{Decl, Export, Member, NameId};
use crate::{CtorVal, DeclRecord, IndVal, InductiveDecl, RecVal};
use rustc_hash::{FxHashMap, FxHashSet};
use vlean_hash::inductive::{bind_block, interface_root};
use vlean_hash::{self as h, tag, Digest, NamePart};

/// The inputs of one object hash, with its digest.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Preimage {
    pub tag: u32,
    pub fields: Vec<u64>,
    pub payload: Vec<Digest>,
    digest: Digest,
}
impl Preimage {
    fn new(tag: u32, fields: &[u64], payload: &[Digest]) -> Result<Self> {
        Ok(Self {
            tag,
            fields: fields.to_vec(),
            payload: payload.to_vec(),
            digest: h::hash_tagged(tag, fields, payload)?,
        })
    }
    /// An address carries the scope, version and Lean release before its own fields.
    fn address(tag: u32, fields: &[u64], payload: &[Digest]) -> Result<Self> {
        Self::new(tag, &h::address_fields(fields), payload)
    }
    pub fn digest(&self) -> Digest {
        self.digest
    }
}

/// A member of an inductive block.
#[derive(Clone, Copy)]
enum MemberRecord<'a> {
    Type(&'a IndVal),
    Ctor(&'a CtorVal),
    Rec(&'a RecVal),
}
impl MemberRecord<'_> {
    fn name(self) -> NameId {
        match self {
            Self::Type(t) => t.name,
            Self::Ctor(c) => c.name,
            Self::Rec(r) => r.name,
        }
    }
}
fn members_of(block: &InductiveDecl) -> impl Iterator<Item = MemberRecord<'_>> {
    let types = block.types.iter().map(MemberRecord::Type);
    let ctors = block.ctors.iter().map(MemberRecord::Ctor);
    let recs = block.recs.iter().map(MemberRecord::Rec);
    types.chain(ctors).chain(recs)
}

/// Something a statement needs before it can be hashed.
#[derive(Clone, Copy)]
enum Needed {
    Name(NameId),
    /// The equality type that the quotient primitives refer to.
    Eq,
}

fn unaddressable(cause: &'static str) -> Error {
    Error::new(ErrorKind::Unaddressable, cause)
}

impl Export {
    /// The constants that the address of a declaration binds, except its own block's members
    /// where the address names them by position. Unsafe declarations have no address.
    fn address_dependencies(&self, i: usize) -> Result<Vec<Needed>> {
        let names = |found: Vec<NameId>| found.into_iter().map(Needed::Name).collect();
        Ok(match &self.rows[i].record {
            DeclRecord::Thm(d) => names(self.constants([d.ty], &d.level_params)?),
            DeclRecord::Axiom(d) => {
                if d.is_unsafe {
                    return Err(unaddressable("unsafe axiom"));
                }
                names(self.constants([d.ty], &d.level_params)?)
            }
            DeclRecord::Def(d) => {
                if d.safety != "safe" {
                    return Err(unaddressable("unsafe or partial definition"));
                }
                names(self.constants([d.ty, d.value], &d.level_params)?)
            }
            DeclRecord::Opaque(d) => {
                if d.is_unsafe {
                    return Err(unaddressable("unsafe opaque"));
                }
                names(self.constants([d.ty, d.value], &d.level_params)?)
            }
            DeclRecord::Quot(d) => {
                let mut found: Vec<_> = names(self.constants([d.ty], &d.level_params)?);
                found.push(Needed::Eq);
                found
            }
            DeclRecord::Inductive(block) => {
                if block.types.iter().any(|t| t.is_unsafe) {
                    return Err(unaddressable("unsafe inductive"));
                }
                let mut found = self.block_constants(block)?;
                let members: FxHashSet<_> = block.member_names().collect();
                for r in &block.recs {
                    let roots = r.rules.iter().map(|rule| rule.rhs).chain([r.ty]);
                    let mut outside = self.constants(roots, &r.level_params)?;
                    outside.extend(r.rules.iter().map(|rule| rule.ctor));
                    found.extend(outside.into_iter().filter(|n| !members.contains(n)));
                }
                names(found)
            }
        })
    }

    /// The members of a block with their positions and names.
    fn positions<'a>(
        &self,
        block: &'a InductiveDecl,
    ) -> Result<Vec<(Member, NameId, MemberRecord<'a>)>> {
        members_of(block)
            .map(|record| {
                let name = record.name();
                let member = self
                    .member(name)
                    .ok_or_else(|| Error::invalid("expected block member"))?;
                Ok((member, name, record))
            })
            .collect()
    }

    /// The name that an error is about.
    fn subject(&self, error: Error, name: NameId) -> Error {
        error.about(self.parts(name))
    }
}

fn eq_name() -> Vec<NamePart> {
    vec![NamePart::Str("Eq".into())]
}

/// Computes addresses. A declaration is hashed after everything its address binds, so hashing
/// only looks addresses up.
pub struct Resolver<'a> {
    export: &'a Export,
    addresses: FxHashMap<NameId, Digest>,
    blocks: FxHashMap<usize, Digest>,
    memos: Memos,
}

impl<'a> Resolver<'a> {
    pub fn new(export: &'a Export) -> Self {
        Self {
            export,
            addresses: FxHashMap::default(),
            blocks: FxHashMap::default(),
            memos: Memos::default(),
        }
    }
    pub fn export(&self) -> &'a Export {
        self.export
    }

    /// The address of a declared name. A missing or cyclic statement dependency is reported
    /// without a line, every other failure on the line of the declaration it is in.
    pub fn address(&mut self, name: NameId) -> Result<Digest> {
        if let Some(&address) = self.addresses.get(&name) {
            return Ok(address);
        }
        let export = self.export;
        let missing = || {
            Error::new(
                ErrorKind::Missing,
                "missing declaration in statement closure",
            )
        };
        let eq = || h::name_str(&h::name_anon(), "Eq").map(|eq| export.lookup(&eq));
        let mut stack = vec![(Needed::Name(name), false)];
        let mut active = FxHashSet::default();
        while let Some((needed, dependencies_done)) = stack.pop() {
            let n = match needed {
                Needed::Name(n) => n,
                Needed::Eq => eq()?.ok_or_else(|| missing().about(eq_name()))?,
            };
            if self.addresses.contains_key(&n) {
                continue;
            }
            let i = export
                .row_index(n)
                .ok_or_else(|| export.subject(missing(), n))?;
            let line = export.rows[i].line;
            if dependencies_done {
                self.define(i)
                    .map_err(|e| export.subject(e, n).in_declaration(line))?;
                active.remove(&i);
                continue;
            }
            if !active.insert(i) {
                let cycle = format!("cyclic declaration address at {:?}", export.hint(n));
                return Err(export.subject(Error::new(ErrorKind::Cycle, cycle), n));
            }
            let dependencies = export
                .address_dependencies(i)
                .map_err(|e| export.subject(e, n).in_declaration(line))?;
            stack.push((Needed::Name(n), true));
            stack.extend(dependencies.into_iter().rev().map(|d| (d, false)));
        }
        Ok(self.addresses[&name])
    }

    /// Record the addresses of a declaration whose dependencies have theirs.
    fn define(&mut self, i: usize) -> Result<()> {
        let export = self.export;
        let DeclRecord::Inductive(block) = &export.rows[i].record else {
            let (name, [address, _]) = self.simple_preimages(i)?;
            self.addresses.insert(name, address.digest);
            return Ok(());
        };
        let digest = self.block(block)?;
        let mut addresses = Vec::new();
        for (member, name, _) in export.positions(block)? {
            let address = h::member_address(&digest, member.role, member.i, member.j)?;
            addresses.push((name, address));
        }
        self.blocks.insert(i, digest);
        self.addresses.extend(addresses);
        Ok(())
    }

    /// The name of a declaration outside inductive blocks, with the preimages of its hashes.
    fn simple_preimages(&mut self, i: usize) -> Result<(NameId, [Preimage; 2])> {
        let export = self.export;
        let record = &export.rows[i].record;
        let (id, params, ty, value) = match record {
            DeclRecord::Axiom(d) => (d.name, &d.level_params, d.ty, None),
            DeclRecord::Thm(d) => (d.name, &d.level_params, d.ty, None),
            DeclRecord::Def(d) => (d.name, &d.level_params, d.ty, Some(d.value)),
            DeclRecord::Opaque(d) => (d.name, &d.level_params, d.ty, Some(d.value)),
            DeclRecord::Quot(d) => (d.name, &d.level_params, d.ty, None),
            DeclRecord::Inductive(_) => {
                return Err(Error::invalid(
                    "expected a declaration outside inductive blocks",
                ))
            }
        };
        let name = export.name(id)?;
        let u = params.len() as u64;
        let mut terms = Terms::new(export, &self.addresses, Own::None, params, &mut self.memos);
        let ty = terms.expr(ty)?;
        let value = value.map(|value| terms.expr(value)).transpose()?;
        let pair = |a, i| -> Result<[Preimage; 2]> {
            let mut ap = vec![name, ty];
            ap.extend(value);
            let mut ip = if a == tag::ADDR_OPAQUE {
                vec![name, ty]
            } else {
                vec![ty]
            };
            if a == tag::ADDR_DEF {
                ip.extend(value)
            }
            Ok([
                Preimage::address(a, &[u], &ap)?,
                Preimage::new(i, &[u], &ip)?,
            ])
        };
        let preimages = match record {
            DeclRecord::Thm(_) => pair(tag::ADDR_THM, tag::INFO_THM)?,
            DeclRecord::Axiom(_) => pair(tag::ADDR_AXIOM, tag::INFO_AXIOM)?,
            DeclRecord::Def(_) => pair(tag::ADDR_DEF, tag::INFO_DEF)?,
            DeclRecord::Opaque(_) => pair(tag::ADDR_OPAQUE, tag::INFO_OPAQUE)?,
            DeclRecord::Quot(d) => {
                let pin = |cause| Error::new(ErrorKind::QuotientPin, cause);
                let pkg = h::quotient::package();
                let eq = export
                    .lookup(&h::name_str(&h::name_anon(), "Eq")?)
                    .ok_or_else(|| Error::invalid("unresolved declaration dependency"))?;
                if terms.reference(eq)? != pkg.eq {
                    return Err(pin("quotient Eq"));
                }
                let k = match d.kind.as_str() {
                    "type" => 0,
                    "ctor" => 1,
                    "lift" => 2,
                    "ind" => 3,
                    _ => return Err(Error::invalid("quotient kind")),
                };
                let m = &pkg.members[k];
                if name != m.name || u != m.universes || ty != m.ty {
                    return Err(pin("quotient signature"));
                }
                [
                    Preimage::address(tag::ADDR_QUOT, &[k as u64], &[h::quot_package(&pkg.eq)])?,
                    Preimage::new(tag::INFO_QUOT, &[u], &[ty])?,
                ]
            }
            DeclRecord::Inductive(_) => unreachable!(),
        };
        Ok((id, preimages))
    }

    fn block(&mut self, block: &InductiveDecl) -> Result<Digest> {
        let export = self.export;
        let mut types = FxHashMap::default();
        for (k, t) in block.types.iter().enumerate() {
            types.insert(t.name, k as u64);
        }
        let ctors: FxHashMap<_, _> = block.ctors.iter().map(|c| (c.name, c)).collect();
        let first = &block.types[0];
        let mut terms = Terms::new(
            export,
            &self.addresses,
            Own::Types(&types),
            &first.level_params,
            &mut self.memos,
        );
        let mut specs = Vec::new();
        for t in &block.types {
            let mut spec = h::IndSpec {
                name: export.name(t.name)?,
                ty: terms.expr(t.ty)?,
                ctors: Vec::new(),
            };
            for c in &t.ctors {
                let ctor = ctors
                    .get(c)
                    .ok_or_else(|| Error::invalid("missing constructor"))?;
                spec.ctors.push((export.name(*c)?, terms.expr(ctor.ty)?));
            }
            specs.push(spec);
        }
        let u = first.level_params.len() as u64;
        let structure = h::block_address(u, first.num_params, &specs)?;

        let mut members = export.positions(block)?;
        members.sort_unstable_by_key(|&(member, ..)| member);
        let references = members
            .iter()
            .map(|&(member, name, _)| Ok((name, member.reference()?)))
            .collect::<Result<FxHashMap<_, _>>>()?;
        let mut interfaces = Vec::with_capacity(members.len());
        for (member, _, record) in members {
            let own = Own::Members(&references);
            let info = self.member_info(own, block, record)?;
            interfaces.push(member.interface(info.digest)?);
        }
        Ok(bind_block(structure, interface_root(&interfaces)?))
    }

    /// The preimages of the address and of the info of a declared name, in that order.
    /// Both come from one resolution, so they succeed or fail together.
    pub fn preimages(&mut self, name: NameId) -> Result<[Preimage; 2]> {
        let export = self.export;
        let _ = self.address(name)?;
        let decl = export.bound[&name];
        let i = decl.index();
        self.decl_preimages(name, decl)
            .map_err(|e| export.subject(e, name).in_declaration(export.rows[i].line))
    }

    /// The preimages of a declaration whose address is known.
    fn decl_preimages(&mut self, name: NameId, decl: Decl) -> Result<[Preimage; 2]> {
        let export = self.export;
        let i = decl.index();
        let (Decl::Member(_, member), DeclRecord::Inductive(block)) =
            (decl, &export.rows[i].record)
        else {
            return Ok(self.simple_preimages(i)?.1);
        };
        let address = Preimage::address(tag::ADDR_MEMBER, &member.fields(), &[self.blocks[&i]])?;
        let record = members_of(block)
            .find(|m| m.name() == name)
            .ok_or_else(|| Error::invalid("missing assumed block member"))?;
        Ok([address, self.member_info(Own::None, block, record)?])
    }

    fn member_info(
        &mut self,
        own: Own<'_>,
        block: &InductiveDecl,
        record: MemberRecord<'_>,
    ) -> Result<Preimage> {
        let export = self.export;
        let params = match record {
            MemberRecord::Rec(r) => &r.level_params,
            _ => &block.types[0].level_params,
        };
        let u = params.len() as u64;
        let name = export.name(record.name())?;
        let mut terms = Terms::new(export, &self.addresses, own, params, &mut self.memos);
        match record {
            MemberRecord::Type(t) => Preimage::new(
                tag::INFO_IND,
                &[
                    u,
                    t.num_params,
                    t.num_indices,
                    t.ctors.len() as u64,
                    t.is_rec as u64,
                ],
                &[name, terms.expr(t.ty)?],
            ),
            MemberRecord::Ctor(c) => Preimage::new(
                tag::INFO_CTOR,
                &[u, c.num_params, c.num_fields],
                &[name, terms.expr(c.ty)?],
            ),
            MemberRecord::Rec(r) => {
                let mut payload = vec![name, terms.expr(r.ty)?];
                for rule in &r.rules {
                    payload.push(h::rec_rule(&h::RecRule {
                        ctor: terms.reference(rule.ctor)?,
                        nfields: rule.nfields,
                        rhs: terms.expr(rule.rhs)?,
                    })?);
                }
                Preimage::new(
                    tag::INFO_REC,
                    &[
                        u,
                        r.num_params,
                        r.num_indices,
                        r.num_motives,
                        r.num_minors,
                        r.k as u64,
                        r.rules.len() as u64,
                    ],
                    &payload,
                )
            }
        }
    }
}
