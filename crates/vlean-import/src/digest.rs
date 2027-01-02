//! Addresses and infos of the declarations that `resolve` accepted.
//!
//! A declaration is hashed after the declarations its hashed terms mention. A thread takes
//! several ready declarations at once, collects the expressions below them that have no digest
//! yet, and hashes expressions of equal height together in SIMD lanes. Threads share finished
//! digests. Two threads can hash the same expression at the same time, with the same result.
use super::*;
use crate::batch::{hash_nodes, Node};
use crate::parallel::{run_ordered, Dependencies};
use crate::resolve::{block_members, Job};
use openings::Preimage;
use p3_field::PrimeCharacteristicRing;
use std::sync::{
    atomic::{AtomicU32, AtomicU64, Ordering},
    Mutex, OnceLock,
};
use vlean_hash::inductive;

/// Declarations hashed together by one thread.
const GROUP: usize = 64;

/// A digest that one thread writes once and any thread can read.
#[derive(Default)]
struct Shared {
    /// `EMPTY`, `BUSY` or `READY` plus the context of the digest.
    state: AtomicU32,
    words: [AtomicU32; 8],
}
const EMPTY: u32 = 0;
const BUSY: u32 = 1;
const READY: u32 = 2;

impl Shared {
    fn get(&self, context: u32) -> Option<Digest> {
        (self.state.load(Ordering::Acquire) == READY + context).then(|| {
            std::array::from_fn(|i| vh::F::from_u32(self.words[i].load(Ordering::Relaxed)))
        })
    }

    /// Store the digest unless the entry is taken. Return whether it holds another context.
    fn set(&self, context: u32, digest: &Digest) -> bool {
        match self
            .state
            .compare_exchange(EMPTY, BUSY, Ordering::Acquire, Ordering::Acquire)
        {
            Ok(_) => {
                for (word, value) in self.words.iter().zip(vh::to_u32s(digest)) {
                    word.store(value, Ordering::Relaxed);
                }
                self.state.store(READY + context, Ordering::Release);
                false
            }
            Err(state) => state != BUSY && state != READY + context,
        }
    }
}

/// Digests of the expressions in hashed terms. An expression with universe parameters has one
/// digest per parameter list. Nearly all have only one, which is stored directly.
struct Expressions {
    /// The hashed rows, 64 at a time, with the number of hashed rows before them.
    rows: Vec<(u64, u32)>,
    /// Allocated on first use, so unused entries of a segment are the only waste.
    segments: Vec<OnceLock<Box<[Shared]>>>,
    others: Vec<Mutex<FxHashMap<(u32, u32), Digest>>>,
}
const SEGMENT: usize = 1 << 14;

impl Expressions {
    fn new(hashed: Vec<AtomicU64>) -> Self {
        let mut count = 0;
        let rows = hashed
            .into_iter()
            .map(|word| {
                let word = word.into_inner();
                let before = count;
                count += word.count_ones();
                (word, before)
            })
            .collect();
        Self {
            rows,
            segments: (0..(count as usize).div_ceil(SEGMENT))
                .map(|_| OnceLock::new())
                .collect(),
            others: (0..256).map(|_| Default::default()).collect(),
        }
    }

    fn entry(&self, x: u32) -> &Shared {
        let (word, before) = self.rows[x as usize / 64];
        let index = before as usize + (word & ((1 << (x % 64)) - 1)).count_ones() as usize;
        let segment = self.segments[index / SEGMENT]
            .get_or_init(|| (0..SEGMENT).map(|_| Shared::default()).collect());
        &segment[index % SEGMENT]
    }

    fn other(&self, x: u32) -> &Mutex<FxHashMap<(u32, u32), Digest>> {
        &self.others[x as usize % self.others.len()]
    }

    fn get(&self, x: u32, context: u32) -> Option<Digest> {
        let entry = self.entry(x);
        let found = entry.get(context);
        if found.is_some() || context == 0 || entry.state.load(Ordering::Relaxed) < READY {
            return found;
        }
        self.other(x).lock().unwrap().get(&(x, context)).copied()
    }

    fn set(&self, x: u32, context: u32, digest: &Digest) {
        if self.entry(x).set(context, digest) {
            self.other(x).lock().unwrap().insert((x, context), *digest);
        }
    }
}

/// How the terms of a block refer to its own members.
#[derive(Clone, Copy)]
enum Own<'s> {
    /// Constants of the block's inductives are positions.
    Structure(&'s FxHashMap<u32, u64>),
    /// Members have provisional references.
    Interface(&'s FxHashMap<u32, Digest>),
}

/// Terms to hash, and where they occur.
struct Terms<'s> {
    params: &'s [u32],
    own: Option<Own<'s>>,
    roots: Vec<u32>,
}

/// What hashing reads. Contexts are interned parameter lists, numbered from 1. Context 0 stands
/// for expressions without universe parameters.
pub(crate) struct Digests<'a> {
    pub capture: bool,
    pub tables: &'a Tables,
    pub names: &'a [NameNode],
    pub decl_of: &'a [u32],
    pub contexts: &'a FxHashMap<&'a [u32], u32>,
    /// The name `Eq`, if there is one.
    pub eq: Option<u32>,
}

/// The digests of one declaration.
pub(crate) enum Output {
    Simple(vh::AddrInfo),
    Block {
        address: Digest,
        interfaces: Digest,
        member_specs: Vec<Digest>,
        specifications: Vec<vh::IndSpec>,
        members: Vec<vh::AddrInfo>,
    },
}

/// The results of one thread, with the name digests it computed.
#[derive(Default)]
pub(crate) struct Computed {
    pub openings: Vec<(u32, openings::Opening)>,
    pub outputs: Vec<(u32, Output)>,
    pub names: FxHashMap<u32, Digest>,
}

impl<'a> Digests<'a> {
    /// Hash `jobs`. `hashed` marks the rows that their hashed terms contain.
    pub(crate) fn compute(
        &self,
        jobs: &[Job<'a>],
        dependencies: &Dependencies,
        hashed: Vec<AtomicU64>,
        decls: usize,
    ) -> Vec<Computed> {
        let expressions = Expressions::new(hashed);
        let addresses: Vec<_> = (0..decls).map(|_| Shared::default()).collect();
        run_ordered(
            dependencies,
            GROUP,
            || Hasher::new(self, &expressions, &addresses),
            |hasher, ready| hasher.run(jobs, ready),
        )
        .into_iter()
        .map(|hasher| hasher.computed)
        .collect()
    }
}

struct Hasher<'a> {
    input: &'a Digests<'a>,
    expressions: &'a Expressions,
    addresses: &'a [Shared],
    computed: Computed,
    /// Level and level list digests, by context.
    levels: FxHashMap<(u32, u32), Digest>,
    lists: FxHashMap<(u32, u32), Digest>,
    /// Hash states after the headers without fields, by tag.
    starts: [Digest; 32],
    projections: FxHashMap<u32, Digest>,
    pass: Pass,
}

/// The expressions of one `Hasher::hash` call.
#[derive(Default)]
struct Pass {
    digests: Vec<Digest>,
    /// Number of dependent hashes below each digest that the pass computes.
    heights: Vec<u32>,
    /// Whether the expression mentions a member of its own block.
    own: Vec<bool>,
    /// Expression and context -> index above. Expressions that mention their own block have a
    /// context of their own.
    known: FxHashMap<(u32, u32), u32>,
    pairs: Vec<(u32, Node<2>)>,
    lets: Vec<(u32, Node<3>)>,
    /// Expression, context and index of the digests to share.
    finished: Vec<(u32, u32, u32)>,
}

impl Pass {
    fn push(&mut self, digest: Digest, height: u32, own: bool) -> u32 {
        self.digests.push(digest);
        self.heights.push(height);
        self.own.push(own);
        (self.digests.len() - 1) as u32
    }

    fn clear(&mut self) {
        self.digests.clear();
        self.heights.clear();
        self.own.clear();
        self.known.clear();
        self.pairs.clear();
        self.lets.clear();
        self.finished.clear();
    }

    fn compute(&mut self) {
        fn split<const R: usize>(nodes: &mut Vec<(u32, Node<R>)>) -> (Vec<u32>, Vec<Node<R>>) {
            nodes.sort_unstable_by_key(|(height, _)| *height);
            nodes.drain(..).unzip()
        }
        let (pair_heights, pairs) = split(&mut self.pairs);
        let (let_heights, lets) = split(&mut self.lets);
        let (mut i, mut j) = (0, 0);
        while i < pairs.len() || j < lets.len() {
            let next = |heights: &[u32], at: usize| heights.get(at).copied().unwrap_or(u32::MAX);
            let height = next(&pair_heights, i).min(next(&let_heights, j));
            let end = |heights: &[u32], at: usize| {
                at + heights[at..].iter().take_while(|&&h| h == height).count()
            };
            let (pair_end, let_end) = (end(&pair_heights, i), end(&let_heights, j));
            hash_nodes(&pairs[i..pair_end], &mut self.digests);
            hash_nodes(&lets[j..let_end], &mut self.digests);
            (i, j) = (pair_end, let_end);
        }
    }
}

fn start(tag: u32, fields: &[u64]) -> Digest {
    vh::hash(&vh::header(tag, fields).unwrap(), &[])
}

impl<'a> Hasher<'a> {
    fn new(input: &'a Digests<'a>, expressions: &'a Expressions, addresses: &'a [Shared]) -> Self {
        Self {
            input,
            expressions,
            addresses,
            computed: Computed::default(),
            levels: FxHashMap::default(),
            lists: FxHashMap::default(),
            starts: std::array::from_fn(|tag| start(tag as u32, &[])),
            projections: FxHashMap::default(),
            pass: Pass::default(),
        }
    }

    fn name(&mut self, n: u32) -> Digest {
        name_digest(self.input.names, &mut self.computed.names, n)
    }

    fn address(&self, name: u32) -> Digest {
        let decl = self.input.decl_of[name as usize];
        self.addresses[decl as usize]
            .get(0)
            .expect("a dependency has its address")
    }

    /// The digest of a level whose parameters are all in `params`, which `context` numbers.
    fn level(&mut self, level: u32, params: &[u32], context: u32) -> Digest {
        let tables = self.input.tables;
        let key = |l: u32| {
            (
                l,
                if tables.level_has_param[l as usize] {
                    context
                } else {
                    0
                },
            )
        };
        let mut stack = vec![level];
        while let Some(&l) = stack.last() {
            if self.levels.contains_key(&key(l)) {
                stack.pop();
                continue;
            }
            let node = tables.levels[l as usize];
            let below = match node {
                LevelNode::Succ(a) => [Some(a), None],
                LevelNode::Max(a, b) | LevelNode::IMax(a, b) => [Some(a), Some(b)],
                _ => [None; 2],
            };
            let pending = stack.len();
            stack.extend(
                below
                    .into_iter()
                    .flatten()
                    .filter(|&a| !self.levels.contains_key(&key(a))),
            );
            if stack.len() > pending {
                continue;
            }
            let get = |a: u32| self.levels[&key(a)];
            let digest = match node {
                LevelNode::Zero => vh::level_zero(),
                LevelNode::Succ(a) => vh::level_succ(&get(a)),
                LevelNode::Max(a, b) => vh::level_max(&get(a), &get(b)),
                LevelNode::IMax(a, b) => vh::level_imax(&get(a), &get(b)),
                LevelNode::Param(name) => {
                    let position = params.iter().position(|&p| p == name);
                    vh::level_param(position.expect("bound universe parameter") as u64).unwrap()
                }
            };
            self.levels.insert(key(l), digest);
        }
        self.levels[&key(level)]
    }

    fn level_list(&mut self, list: u32, params: &[u32], context: u32) -> Digest {
        let tables = self.input.tables;
        let key = (
            list,
            if tables.list_has_param[list as usize] {
                context
            } else {
                0
            },
        );
        if let Some(d) = self.lists.get(&key) {
            return *d;
        }
        let levels: Vec<_> = tables.level_lists[list as usize]
            .iter()
            .map(|&u| self.level(u, params, context))
            .collect();
        let digest = vh::level_list(&levels).unwrap();
        self.lists.insert(key, digest);
        digest
    }

    /// The digests of all roots, in order. Every name in them resolves.
    fn hash(&mut self, terms: &[Terms<'_>]) -> Vec<Digest> {
        let tables = self.input.tables;
        let mut roots = Vec::new();
        let mut stack = Vec::new();
        for (i, scope) in terms.iter().enumerate() {
            let visit = Visit {
                params: scope.params,
                context: self.input.contexts[scope.params] + 1,
                own: scope.own,
                own_context: u32::MAX - i as u32,
            };
            for &root in &scope.roots {
                stack.push((root, false));
                while let Some((x, expanded)) = stack.pop() {
                    if self.find(x, &visit).is_some() {
                        continue;
                    }
                    if !expanded {
                        let pending = stack.len();
                        stack.push((x, true));
                        for child in tables.children(x) {
                            if self.find(child, &visit).is_none() {
                                stack.push((child, false));
                            }
                        }
                        if stack.len() > pending + 1 {
                            continue;
                        }
                        stack.pop();
                    }
                    self.add(x, &visit);
                }
                roots.push(self.find(root, &visit).unwrap());
            }
        }
        self.pass.compute();
        for &(x, context, i) in &self.pass.finished {
            self.expressions
                .set(x, context, &self.pass.digests[i as usize]);
        }
        let digests = roots
            .into_iter()
            .map(|i| self.pass.digests[i as usize])
            .collect();
        self.pass.clear();
        digests
    }

    /// The index in this pass of an expression that some thread has finished or this pass will.
    fn find(&mut self, x: u32, visit: &Visit) -> Option<u32> {
        if visit.own.is_some() {
            if let Some(&i) = self.pass.known.get(&(x, visit.own_context)) {
                return Some(i);
            }
        }
        // A shared digest never mentions an unfinished block, so it is right in that block too.
        let context = visit.context_of(self.input.tables, x);
        if let Some(&i) = self.pass.known.get(&(x, context)) {
            return Some(i);
        }
        let digest = self.expressions.get(x, context)?;
        let i = self.pass.push(digest, 0, false);
        self.pass.known.insert((x, context), i);
        Some(i)
    }

    /// Add an expression whose children are in the pass.
    fn add(&mut self, x: u32, visit: &Visit) {
        let tables = self.input.tables;
        let node = tables.exprs[x as usize];
        let mut own = false;
        let mut children = [0; 3];
        for (slot, child) in children.iter_mut().zip(tables.children(x)) {
            *slot = self.find(child, visit).unwrap();
            own |= self.pass.own[*slot as usize];
        }
        let i = match node {
            ExprNode::BVar(n) => {
                let digest = vh::expr_bvar(u64::from(n)).expect("bvar index too large");
                self.pass.push(digest, 0, false)
            }
            ExprNode::Sort(l) => {
                let level = self.level(l, visit.params, visit.context);
                self.pass.push(vh::expr_sort(&level), 0, false)
            }
            ExprNode::Const(n, us) => {
                let levels = self.level_list(us, visit.params, visit.context);
                let position = match visit.own {
                    Some(Own::Structure(positions)) => positions.get(&n),
                    _ => None,
                };
                if let Some(&position) = position {
                    own = true;
                    let digest = vh::expr_self(position, &levels).unwrap();
                    self.pass.push(digest, 0, true)
                } else {
                    let address = self.reference(n, visit.own, &mut own);
                    let payload = [address, levels].map(|d| self.pass.push(d, 0, false));
                    self.pair(self.starts[vh::tag::EXPR_CONST as usize], payload, own)
                }
            }
            ExprNode::App(..) | ExprNode::Lam(..) | ExprNode::Pi(..) => {
                let tag = match node {
                    ExprNode::App(..) => vh::tag::EXPR_APP,
                    ExprNode::Lam(..) => vh::tag::EXPR_LAM,
                    _ => vh::tag::EXPR_PI,
                };
                let payload = [children[0], children[1]];
                self.pair(self.starts[tag as usize], payload, own)
            }
            ExprNode::Proj(n, index, _) => {
                let address = self.reference(n, visit.own, &mut own);
                let start = *self
                    .projections
                    .entry(index)
                    .or_insert_with(|| start(vh::tag::EXPR_PROJ, &[u64::from(index)]));
                let address = self.pass.push(address, 0, false);
                self.pair(start, [address, children[0]], own)
            }
            ExprNode::Let(..) => {
                let height = self.height(&children);
                let out = self.pass.push(vh::ZERO, height, own);
                let node = Node {
                    out,
                    start: self.starts[vh::tag::EXPR_LET as usize],
                    payload: children,
                };
                self.pass.lets.push((height, node));
                out
            }
            ExprNode::Nat(s) => {
                let digest = vh::expr_nat(&tables.literals[s as usize]).expect("bad Nat literal");
                self.pass.push(digest, 0, false)
            }
            ExprNode::Str(s) => {
                let digest = vh::expr_str(&tables.literals[s as usize]).unwrap();
                self.pass.push(digest, 0, false)
            }
            ExprNode::MData(_) => children[0],
        };
        if own {
            self.pass.known.insert((x, visit.own_context), i);
        } else {
            let context = visit.context_of(tables, x);
            self.pass.known.insert((x, context), i);
            self.pass.finished.push((x, context, i));
        }
    }

    fn height(&self, payload: &[u32]) -> u32 {
        let below = payload.iter().map(|&i| self.pass.heights[i as usize]);
        below.max().unwrap() + 1
    }

    fn pair(&mut self, start: Digest, payload: [u32; 2], own: bool) -> u32 {
        let height = self.height(&payload);
        let out = self.pass.push(vh::ZERO, height, own);
        let node = Node {
            out,
            start,
            payload,
        };
        self.pass.pairs.push((height, node));
        out
    }

    /// The digest that stands for a declaration, noting whether it is a member's provisional one.
    fn reference(&self, name: u32, own: Option<Own<'_>>, mentions_own: &mut bool) -> Digest {
        if let Some(Own::Interface(references)) = own {
            if let Some(digest) = references.get(&name) {
                *mentions_own = true;
                return *digest;
            }
        }
        self.address(name)
    }

    /// Hash declarations whose dependencies have their addresses.
    fn run(&mut self, jobs: &[Job<'a>], ready: &[u32]) {
        let mut blocks = Vec::new();
        for &job in ready {
            if let Unit::Block(d) = jobs[job as usize].unit {
                blocks.push(Block::new(job, d));
            }
        }
        let mut terms = Vec::with_capacity(ready.len());
        for &job in ready {
            let (params, roots) = match jobs[job as usize].unit {
                Unit::Simple {
                    kind,
                    params,
                    ty,
                    value,
                    ..
                } => {
                    let value = value.filter(|_| *kind != Kind::Theorem);
                    (params, std::iter::once(*ty).chain(value).collect())
                }
                Unit::Quot(d) => (&d.level_params, vec![d.ty]),
                Unit::Block(_) | Unit::Dropped(..) => continue,
            };
            terms.push(Terms {
                params,
                own: None,
                roots,
            });
        }
        terms.extend(blocks.iter().map(Block::specification));
        let mut digests = self.hash(&terms).into_iter();
        drop(terms);
        for &job in ready {
            let Job { unit, first } = jobs[job as usize];
            let info = match unit {
                Unit::Simple {
                    kind, name, params, ..
                } => {
                    let u = params.len() as u64;
                    let name = self.name(*name);
                    let ty = digests.next().unwrap();
                    let value = matches!(kind, Kind::Definition | Kind::Opaque)
                        .then(|| digests.next().unwrap());
                    if self.input.capture {
                        self.computed
                            .openings
                            .push((first, openings::simple(*kind, u, name, ty, value)));
                    }
                    match kind {
                        Kind::Axiom => vh::axiom(u, &name, &ty),
                        Kind::Theorem => vh::theorem(u, &name, &ty),
                        Kind::Definition => vh::definition(u, &name, &ty, &value.unwrap()),
                        Kind::Opaque => vh::opaque(u, &name, &ty, &value.unwrap()),
                        _ => unreachable!(),
                    }
                }
                Unit::Quot(d) => {
                    // Kept for the readers of `name_digest`.
                    let _ = self.name(d.name);
                    let kind = match d.kind.as_str() {
                        "type" => vh::quot_kind::QUOT,
                        "ctor" => vh::quot_kind::MK,
                        "lift" => vh::quot_kind::LIFT,
                        _ => vh::quot_kind::IND,
                    };
                    let eq = self.address(self.input.eq.expect("a quotient needs Eq"));
                    let u = d.level_params.len() as u64;
                    let package = vh::quot_package(&eq);
                    let ty = digests.next().unwrap();
                    if self.input.capture {
                        self.computed.openings.push((
                            first,
                            [
                                Preimage(
                                    vh::tag::ADDR_QUOT,
                                    vh::address_fields(&[kind]),
                                    vec![package],
                                ),
                                Preimage(vh::tag::INFO_QUOT, vec![u], vec![ty]),
                            ],
                        ));
                    }
                    vh::quot_member(&package, kind, u, &ty)
                }
                Unit::Block(_) | Unit::Dropped(..) => continue,
            }
            .unwrap();
            self.addresses[first as usize].set(0, &info.address);
            self.computed.outputs.push((job, Output::Simple(info)));
        }
        if blocks.is_empty() {
            return;
        }

        // The export's terms can name a member before the block's address exists. The interfaces
        // use provisional references, and the infos use the addresses that follow from them.
        for block in &mut blocks {
            block.specify(self, &mut digests);
        }
        let terms: Vec<_> = blocks.iter().flat_map(Block::interfaces).collect();
        let mut digests = self.hash(&terms).into_iter();
        drop(terms);
        for block in &mut blocks {
            let infos = block.infos(
                self,
                &mut digests,
                Some(Own::Interface(&block.references)),
                None,
            );
            let items: Vec<_> = block_members(block.d)
                .zip(infos)
                .map(|((.., member), info)| member.interface(info).unwrap())
                .collect();
            block.interfaces = inductive::interface_root(&items).unwrap();
            let bound = inductive::bind_block(block.address, block.interfaces);
            let first = jobs[block.job as usize].first as usize;
            block.members = block_members(block.d)
                .map(|(.., m)| vh::member_address(&bound, m.role, m.i, m.j).unwrap())
                .collect();
            for (shared, address) in self.addresses[first..].iter().zip(&block.members) {
                shared.set(0, address);
            }
        }
        let terms: Vec<_> = blocks.iter().flat_map(|b| b.terms(None)).collect();
        let mut digests = self.hash(&terms).into_iter();
        drop(terms);
        for block in blocks {
            let mut captured = self.input.capture.then(Vec::new);
            let infos = block.infos(self, &mut digests, None, captured.as_mut());
            if let Some(captured) = captured {
                let first = jobs[block.job as usize].first;
                let bound = inductive::bind_block(block.address, block.interfaces);
                for (offset, ((_, _, m), info)) in block_members(block.d).zip(captured).enumerate()
                {
                    let addr = Preimage(
                        vh::tag::ADDR_MEMBER,
                        vh::address_fields(&[m.role, m.i, m.j]),
                        vec![bound],
                    );
                    self.computed
                        .openings
                        .push((first + offset as u32, [addr, info]));
                }
            }
            let members = block.members.iter().zip(infos);
            let output = Output::Block {
                address: block.address,
                interfaces: block.interfaces,
                members: members
                    .map(|(&address, info)| vh::AddrInfo { address, info })
                    .collect(),
                member_specs: block.member_specs,
                specifications: block.specifications,
            };
            self.computed.outputs.push((block.job, output));
        }
    }
}

/// `Terms` during their traversal.
struct Visit<'s> {
    params: &'s [u32],
    context: u32,
    own: Option<Own<'s>>,
    own_context: u32,
}
impl Visit<'_> {
    fn context_of(&self, tables: &Tables, x: u32) -> u32 {
        if tables.expr_has_param[x as usize] {
            self.context
        } else {
            0
        }
    }
}

/// An inductive block while it is hashed.
struct Block<'a> {
    job: u32,
    d: &'a InductiveDecl,
    /// The constructors in member order.
    ctors: Vec<&'a CtorVal>,
    positions: FxHashMap<u32, u64>,
    references: FxHashMap<u32, Digest>,
    specifications: Vec<vh::IndSpec>,
    member_specs: Vec<Digest>,
    address: Digest,
    interfaces: Digest,
    /// The final addresses.
    members: Vec<Digest>,
}

impl<'a> Block<'a> {
    fn new(job: u32, d: &'a InductiveDecl) -> Self {
        let ctors: FxHashMap<_, _> = d.ctors.iter().map(|c| (c.name, c)).collect();
        let types = d.types.iter().enumerate();
        Self {
            job,
            d,
            ctors: d
                .types
                .iter()
                .flat_map(|t| &t.ctors)
                .map(|c| ctors[c])
                .collect(),
            positions: types.map(|(i, t)| (t.name, i as u64)).collect(),
            references: block_members(d)
                .map(|(name, _, member)| (name, member.reference().unwrap()))
                .collect(),
            specifications: vec![],
            member_specs: vec![],
            address: vh::ZERO,
            interfaces: vh::ZERO,
            members: vec![],
        }
    }

    fn params(&self) -> &'a [u32] {
        &self.d.types[0].level_params
    }

    /// The types of the inductives, then the types of the constructors.
    fn specification(&self) -> Terms<'_> {
        let types = self.d.types.iter().map(|t| t.ty);
        Terms {
            params: self.params(),
            own: Some(Own::Structure(&self.positions)),
            roots: types.chain(self.ctors.iter().map(|c| c.ty)).collect(),
        }
    }

    fn interfaces(&self) -> Vec<Terms<'_>> {
        self.terms(Some(Own::Interface(&self.references)))
    }

    /// All terms: those of the specification, then the type and rules of each recursor.
    fn terms<'s>(&'s self, own: Option<Own<'s>>) -> Vec<Terms<'s>> {
        let types = Terms {
            own,
            ..self.specification()
        };
        let recs = self.d.recs.iter().map(|r| Terms {
            params: &r.level_params,
            own,
            roots: std::iter::once(r.ty)
                .chain(r.rules.iter().map(|rule| rule.rhs))
                .collect(),
        });
        std::iter::once(types).chain(recs).collect()
    }

    /// Set the structural address from the digests of `specification`.
    fn specify(&mut self, hasher: &mut Hasher, digests: &mut impl Iterator<Item = Digest>) {
        let d = self.d;
        self.specifications = d
            .types
            .iter()
            .map(|t| vh::IndSpec {
                name: hasher.name(t.name),
                ty: digests.next().unwrap(),
                ctors: vec![],
            })
            .collect();
        for (spec, t) in self.specifications.iter_mut().zip(&d.types) {
            spec.ctors = t
                .ctors
                .iter()
                .map(|&c| (hasher.name(c), digests.next().unwrap()))
                .collect();
        }
        self.member_specs = self
            .specifications
            .iter()
            .map(|s| vh::ind_spec(s).unwrap())
            .collect();
        let u = self.params().len() as u64;
        let num_params = d.types[0].num_params;
        self.address = vh::block_address_from_specs(u, num_params, &self.member_specs).unwrap();
    }

    /// The infos of the members from the digests of `terms(own)`.
    fn infos(
        &self,
        hasher: &mut Hasher,
        digests: &mut impl Iterator<Item = Digest>,
        own: Option<Own<'_>>,
        mut captured: Option<&mut Vec<Preimage>>,
    ) -> Vec<Digest> {
        let u = self.params().len() as u64;
        let mut next = || digests.next().unwrap();
        let mut infos = Vec::with_capacity(self.references.len());
        for t in &self.d.types {
            let name = hasher.name(t.name);
            let ctors = t.ctors.len() as u64;
            let ty = next();
            if let Some(list) = &mut captured {
                list.push(Preimage(
                    vh::tag::INFO_IND,
                    vec![u, t.num_params, t.num_indices, ctors, t.is_rec as u64],
                    vec![name, ty],
                ));
            }
            let info =
                vh::inductive_info(&name, u, t.num_params, t.num_indices, ctors, t.is_rec, &ty);
            infos.push(info.unwrap());
        }
        for c in &self.ctors {
            let name = hasher.name(c.name);
            let ty = next();
            if let Some(list) = &mut captured {
                list.push(Preimage(
                    vh::tag::INFO_CTOR,
                    vec![u, c.num_params, c.num_fields],
                    vec![name, ty],
                ));
            }
            let info = vh::constructor_info(&name, u, c.num_params, c.num_fields, &ty);
            infos.push(info.unwrap());
        }
        for r in &self.d.recs {
            let rec = vh::RecursorInfo {
                name: hasher.name(r.name),
                u: r.level_params.len() as u64,
                num_params: r.num_params,
                num_indices: r.num_indices,
                num_motives: r.num_motives,
                num_minors: r.num_minors,
                k: r.k,
                ty: next(),
                rules: r
                    .rules
                    .iter()
                    .map(|rule| vh::RecRule {
                        ctor: hasher.reference(rule.ctor, own, &mut false),
                        nfields: rule.nfields,
                        rhs: next(),
                    })
                    .collect(),
            };
            let info = vh::recursor_info(&rec);
            if let Some(list) = &mut captured {
                list.push(openings::recursor(&rec));
            }
            infos.push(info.unwrap());
        }
        infos
    }
}
