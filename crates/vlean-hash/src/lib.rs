//! The vlean hashing specification, `docs/hashing.md`, in plain Rust.
//!
//! Trusted: the verifier uses this crate to turn an exported Lean statement into an address
//! (`DESIGN.md` section 5.4). Section numbers below refer to `docs/hashing.md`.

use std::sync::OnceLock;

pub use p3_baby_bear::BabyBear as F;
use p3_baby_bear::{default_babybear_poseidon2_16, Poseidon2BabyBear};
use p3_field::{PrimeCharacteristicRing, PrimeField32};
use p3_symmetric::Permutation;

pub mod inductive;
pub mod quotient;
pub mod reserved;
mod reserved_pins;
#[cfg(feature = "setup-trace")]
pub mod setup_trace;
pub mod term;

pub type Digest = [F; 8];

/// Version of the complete object encoding, including proof-related hashes.
/// Each version fixes one declaration domain. Bump this whenever
/// [`ADDRESS_FIELDS`] changes, including for a new Lean release.
pub const HASH_VERSION: u32 = 7;

/// Domain shared by all VLean declaration addresses.
pub const ADDRESS_SCOPE: &str = "vleanaddr";
/// Version of the declaration address scheme.
pub const ADDRESS_VERSION: u32 = 1;
/// Lean release encoded in declaration address headers.
pub const LEAN_VERSION: &str = "4.36.0";
/// Git revision required in export metadata for this Lean release.
pub const LEAN_GITHASH: &str = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9";

/// Three big-endian ASCII triples followed by the address version and Lean
/// release (major, minor, patch), one byte each. These constants occupy
/// header words 1..=4 only for named declaration addresses.
pub const ADDRESS_FIELDS: [u64; 4] = [
    0x766c65,
    0x616e61,
    0x646472,
    u32::from_be_bytes([ADDRESS_VERSION as u8, 4, 36, 0]) as u64,
];

// Check the version before the byte cast and every word before the circuit
// embeds it as a field constant. Native headers require small fields.
const _: () = {
    assert!(ADDRESS_VERSION < 64);
    let mut i = 0;
    while i < ADDRESS_FIELDS.len() {
        assert!(ADDRESS_FIELDS[i] < SMALL_LIMIT as u64);
        i += 1;
    }
};

/// Fields of a declaration opening, without the kind tag or trailing padding.
pub fn address_fields(fields: &[u64]) -> Vec<u64> {
    [ADDRESS_FIELDS.as_slice(), fields].concat()
}

/// Avoid allocating an opening in the common case of hashing a declaration.
fn declaration_hash(tag: u32, fields: &[u64], payload: &[Digest]) -> Result<Digest> {
    let mut words = [0; 7];
    let (prefix, rest) = words.split_at_mut(ADDRESS_FIELDS.len());
    prefix.copy_from_slice(&ADDRESS_FIELDS);
    rest[..fields.len()].copy_from_slice(fields);
    hash_tagged(tag, &words, payload)
}

pub const ZERO: Digest = [F::ZERO; 8];

/// Exclusive upper bound of every small header field (section 2, rule 2).
pub const SMALL_LIMIT: u32 = 1 << 30;

/// Base of Nat digits (section 4).
pub const NAT_BASE_BITS: u32 = 24;
/// Default numeral budget of the pinned 64-bit Lean runtime, in 64-bit words.
pub const NAT_MAX_WORDS: u32 = 1 << 24;

/// Lean stores a scalar in one machine word and a large natural in GMP limbs.
pub fn nat_words(digits: &[u32]) -> u64 {
    digits.last().map_or(1, |top| {
        let bits = (digits.len() as u64 - 1) * u64::from(NAT_BASE_BITS)
            + u64::from(32 - top.leading_zeros());
        bits.div_ceil(64).max(1)
    })
}

/// Number of packed values held inline in a header (section 2).
pub const INLINE: usize = 6;

/// Tags (section 3).
pub mod tag {
    pub const LEVEL_ZERO: u32 = 1;
    pub const LEVEL_SUCC: u32 = 2;
    pub const LEVEL_MAX: u32 = 3;
    pub const LEVEL_IMAX: u32 = 4;
    pub const LEVEL_PARAM: u32 = 5;
    pub const LEVEL_LIST: u32 = 6;
    pub const EXPR_BVAR: u32 = 16;
    pub const EXPR_SORT: u32 = 17;
    pub const EXPR_CONST: u32 = 18;
    pub const EXPR_APP: u32 = 19;
    pub const EXPR_LAM: u32 = 20;
    pub const EXPR_PI: u32 = 21;
    pub const EXPR_LET: u32 = 22;
    pub const EXPR_PROJ: u32 = 23;
    pub const EXPR_NAT: u32 = 24;
    pub const EXPR_STR: u32 = 25;
    pub const EXPR_SELF: u32 = 26;
    pub const EXPR_FVAR: u32 = 27;
    pub const NAME_ANON: u32 = 32;
    pub const NAME_STR: u32 = 33;
    pub const NAME_NUM: u32 = 34;
    pub const ADDR_AXIOM: u32 = 48;
    pub const ADDR_DEF: u32 = 49;
    pub const ADDR_THM: u32 = 50;
    pub const ADDR_OPAQUE: u32 = 51;
    pub const ADDR_BLOCK: u32 = 52;
    pub const IND_SPEC: u32 = 53;
    pub const ADDR_MEMBER: u32 = 54;
    pub const ADDR_QUOT_PKG: u32 = 55;
    pub const ADDR_QUOT: u32 = 56;
    pub const ADDR_FACT: u32 = 57;
    pub const BLOCK_INTERFACE: u32 = 58;
    pub const MEMBER_INTERFACE: u32 = 59;
    pub const MEMBER_REFERENCE: u32 = 60;
    pub const MEMBER_INTERFACES: u32 = 61;
    pub const INFO_AXIOM: u32 = 64;
    pub const INFO_DEF: u32 = 65;
    pub const INFO_THM: u32 = 66;
    pub const INFO_OPAQUE: u32 = 67;
    pub const INFO_IND: u32 = 68;
    pub const INFO_CTOR: u32 = 69;
    pub const INFO_REC: u32 = 70;
    pub const REC_RULE: u32 = 71;
    pub const INFO_QUOT: u32 = 72;
    pub const INFO_FACT: u32 = 73;
    pub const AXSET: u32 = 80;
    pub const CORE: u32 = 81;
    pub const LEAF: u32 = 82;
    pub const NODE: u32 = 83;
    pub const EMPTY: u32 = 84;
    pub const EXPORT_NODE: u32 = 85;
    pub const EXPORT_EMPTY: u32 = 86;
    pub const IMPORTS: u32 = 87;
    pub const FACT: u32 = 90;
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum HashError {
    /// A small header field is `2^30` or more.
    SmallFieldTooLarge(u64),
    BadNatLiteral(String),
    FreeVariableInClosedHash,
    MemberInJudgment,
    InvalidJudgmentHeader,
}

impl std::fmt::Display for HashError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        if let Self::BadNatLiteral(value) = self {
            return write!(f, "invalid natural number literal {value:?}");
        }
        write!(f, "{self:?}")
    }
}
impl std::error::Error for HashError {}

pub type Result<T> = std::result::Result<T, HashError>;

// Section 1: permutation and compression

pub fn permutation() -> &'static Poseidon2BabyBear<16> {
    static PERM: OnceLock<Poseidon2BabyBear<16>> = OnceLock::new();
    PERM.get_or_init(default_babybear_poseidon2_16)
}

pub fn permute(state: [F; 16]) -> [F; 16] {
    let mut s = state;
    permutation().permute_mut(&mut s);
    s
}

/// Poseidon2 compression: the first 8 elements of `P(a || b) + (a || b)`.
pub fn compress(a: &Digest, b: &Digest) -> Digest {
    let mut s = [F::ZERO; 16];
    s[..8].copy_from_slice(a);
    s[8..].copy_from_slice(b);
    let output = permute(s);
    let digest = std::array::from_fn(|i| output[i] + a[i]);
    #[cfg(feature = "setup-trace")]
    setup_trace::record(setup_trace::Event::Compression {
        left: *a,
        right: *b,
        digest,
    });
    digest
}

// Section 2: the object hash

fn small(x: u64) -> Result<F> {
    if x >= SMALL_LIMIT as u64 {
        return Err(HashError::SmallFieldTooLarge(x));
    }
    Ok(F::from_u64(x))
}

pub fn header(tag: u32, fields: &[u64]) -> Result<Digest> {
    assert!(fields.len() <= 7, "a header holds at most 7 small fields");
    let mut h = ZERO;
    h[0] = F::from_u32(tag);
    for (i, &x) in fields.iter().enumerate() {
        h[1 + i] = small(x)?;
    }
    Ok(h)
}

/// Absorbs the header from a fixed initial state, then folds in the payload.
pub fn hash(header: &Digest, payload: &[Digest]) -> Digest {
    #[cfg(feature = "setup-trace")]
    setup_trace::literal(*header);
    payload.iter().fold(compress(&ZERO, header), |state, item| {
        compress(&state, item)
    })
}

pub fn hash_tagged(tag: u32, fields: &[u64], payload: &[Digest]) -> Result<Digest> {
    Ok(hash(&header(tag, fields)?, payload))
}

/// Hash of an object whose header holds `n` and a packed sequence (section 2), with `prefix`
/// payload digests before the blocks.
fn hash_packed(tag: u32, values: &[u32], prefix: &[Digest]) -> Result<Digest> {
    let mut h = header(tag, &[values.len() as u64])?;
    for (i, &v) in values.iter().take(INLINE).enumerate() {
        h[2 + i] = small(v as u64)?;
    }
    let mut payload = prefix.to_vec();
    for chunk in values.get(INLINE..).unwrap_or(&[]).chunks(8) {
        let mut block = ZERO;
        for (i, &v) in chunk.iter().enumerate() {
            block[i] = small(v as u64)?;
        }
        #[cfg(feature = "setup-trace")]
        setup_trace::literal(block);
        payload.push(block);
    }
    Ok(hash(&h, &payload))
}

// Section 4: levels, expressions, names

pub fn level_zero() -> Digest {
    hash_tagged(tag::LEVEL_ZERO, &[], &[]).unwrap()
}
pub fn level_succ(l: &Digest) -> Digest {
    hash_tagged(tag::LEVEL_SUCC, &[], &[*l]).unwrap()
}
pub fn level_max(a: &Digest, b: &Digest) -> Digest {
    hash_tagged(tag::LEVEL_MAX, &[], &[*a, *b]).unwrap()
}
pub fn level_imax(a: &Digest, b: &Digest) -> Digest {
    hash_tagged(tag::LEVEL_IMAX, &[], &[*a, *b]).unwrap()
}
pub fn level_param(i: u64) -> Result<Digest> {
    hash_tagged(tag::LEVEL_PARAM, &[i], &[])
}
pub fn level_list(levels: &[Digest]) -> Result<Digest> {
    hash_tagged(tag::LEVEL_LIST, &[levels.len() as u64], levels)
}

pub fn expr_fvar(level: u64, ty: &Digest) -> Result<Digest> {
    hash_tagged(tag::EXPR_FVAR, &[level], &[*ty])
}

/// Address and interface of a `DESIGN.md` section 8.14 judgment over checked operands.
pub fn judgment(kind: u64, kl: u64, kr: u64, left: &Digest, right: &Digest) -> Result<AddrInfo> {
    if !matches!((kind, kl, kr), (1..=4, 0, 0) | (5, _, _)) {
        return Err(HashError::InvalidJudgmentHeader);
    }
    let fact = hash_tagged(tag::FACT, &[kind, kl, kr], &[*left, *right])?;
    Ok(AddrInfo {
        address: hash_tagged(tag::ADDR_FACT, &[], &[fact])?,
        info: hash_tagged(tag::INFO_FACT, &[], &[])?,
    })
}

pub fn expr_bvar(i: u64) -> Result<Digest> {
    hash_tagged(tag::EXPR_BVAR, &[i], &[])
}
pub fn expr_sort(l: &Digest) -> Digest {
    hash_tagged(tag::EXPR_SORT, &[], &[*l]).unwrap()
}
pub fn expr_const(address: &Digest, levels: &Digest) -> Digest {
    hash_tagged(tag::EXPR_CONST, &[], &[*address, *levels]).unwrap()
}
pub fn expr_app(f: &Digest, a: &Digest) -> Digest {
    hash_tagged(tag::EXPR_APP, &[], &[*f, *a]).unwrap()
}
pub fn expr_lam(ty: &Digest, body: &Digest) -> Digest {
    hash_tagged(tag::EXPR_LAM, &[], &[*ty, *body]).unwrap()
}
pub fn expr_pi(ty: &Digest, body: &Digest) -> Digest {
    hash_tagged(tag::EXPR_PI, &[], &[*ty, *body]).unwrap()
}
pub fn expr_let(ty: &Digest, value: &Digest, body: &Digest) -> Digest {
    hash_tagged(tag::EXPR_LET, &[], &[*ty, *value, *body]).unwrap()
}
pub fn expr_proj(structure: &Digest, idx: u64, e: &Digest) -> Result<Digest> {
    hash_tagged(tag::EXPR_PROJ, &[idx], &[*structure, *e])
}
/// A Nat literal from its base-2^24 digits, least significant first, without trailing zeros.
pub fn expr_nat_digits(digits: &[u32]) -> Result<Digest> {
    assert!(digits.last() != Some(&0), "Nat digits must be minimal");
    assert!(digits.iter().all(|&d| d < 1 << NAT_BASE_BITS));
    hash_packed(tag::EXPR_NAT, digits, &[])
}
pub fn expr_nat(decimal: &str) -> Result<Digest> {
    expr_nat_digits(&nat_digits(decimal)?)
}
pub fn expr_str(s: &str) -> Result<Digest> {
    hash_packed(tag::EXPR_STR, &code_points(s), &[])
}
/// Block-relative self-reference to the inductive at position `i` of the block being hashed.
pub fn expr_self(i: u64, levels: &Digest) -> Result<Digest> {
    hash_tagged(tag::EXPR_SELF, &[i], &[*levels])
}

/// Base-2^24 digits of a decimal numeral, least significant first, without trailing zeros.
pub fn nat_digits(decimal: &str) -> Result<Vec<u32>> {
    if decimal.is_empty() || !decimal.bytes().all(|b| b.is_ascii_digit()) {
        return Err(HashError::BadNatLiteral(decimal.to_string()));
    }
    let mut digits: Vec<u32> = vec![];
    for b in decimal.bytes() {
        let mut carry = (b - b'0') as u64;
        for d in digits.iter_mut() {
            let v = *d as u64 * 10 + carry;
            *d = (v & ((1 << NAT_BASE_BITS) - 1)) as u32;
            carry = v >> NAT_BASE_BITS;
        }
        if carry > 0 {
            digits.push(carry as u32);
        }
    }
    Ok(digits)
}

pub fn code_points(s: &str) -> Vec<u32> {
    s.chars().map(|c| c as u32).collect()
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum NamePart {
    Str(String),
    Num(String),
}

pub fn name_anon() -> Digest {
    hash_tagged(tag::NAME_ANON, &[], &[]).unwrap()
}
pub fn name_str(prefix: &Digest, s: &str) -> Result<Digest> {
    hash_packed(tag::NAME_STR, &code_points(s), &[*prefix])
}
pub fn name_num(prefix: &Digest, decimal: &str) -> Result<Digest> {
    hash_packed(tag::NAME_NUM, &nat_digits(decimal)?, &[*prefix])
}

/// `name_digest` of a name given as its components, outermost prefix first (`Nat.add` is
/// `[Str("Nat"), Str("add")]`). `Num` holds a decimal numeral.
pub fn name_digest(parts: &[NamePart]) -> Result<Digest> {
    let mut d = hash_tagged(tag::NAME_ANON, &[], &[])?;
    for p in parts {
        d = match p {
            NamePart::Str(s) => hash_packed(tag::NAME_STR, &code_points(s), &[d])?,
            NamePart::Num(n) => hash_packed(tag::NAME_NUM, &nat_digits(n)?, &[d])?,
        };
    }
    Ok(d)
}

// Section 5: declarations

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AddrInfo {
    pub address: Digest,
    pub info: Digest,
}

pub fn axiom(u: u64, name: &Digest, ty: &Digest) -> Result<AddrInfo> {
    Ok(AddrInfo {
        address: declaration_hash(tag::ADDR_AXIOM, &[u], &[*name, *ty])?,
        info: hash_tagged(tag::INFO_AXIOM, &[u], &[*ty])?,
    })
}
pub fn definition(u: u64, name: &Digest, ty: &Digest, value: &Digest) -> Result<AddrInfo> {
    Ok(AddrInfo {
        address: declaration_hash(tag::ADDR_DEF, &[u], &[*name, *ty, *value])?,
        info: hash_tagged(tag::INFO_DEF, &[u], &[*ty, *value])?,
    })
}
pub fn theorem(u: u64, name: &Digest, ty: &Digest) -> Result<AddrInfo> {
    Ok(AddrInfo {
        address: declaration_hash(tag::ADDR_THM, &[u], &[*name, *ty])?,
        info: hash_tagged(tag::INFO_THM, &[u], &[*ty])?,
    })
}
pub fn opaque(u: u64, name: &Digest, ty: &Digest, value: &Digest) -> Result<AddrInfo> {
    Ok(AddrInfo {
        address: declaration_hash(tag::ADDR_OPAQUE, &[u], &[*name, *ty, *value])?,
        info: hash_tagged(tag::INFO_OPAQUE, &[u], &[*name, *ty])?,
    })
}

/// Roles of block members (section 5.2).
pub mod role {
    pub const INDUCTIVE: u64 = 0;
    pub const CONSTRUCTOR: u64 = 1;
    pub const RECURSOR: u64 = 2;
}

/// Types are block-relative digests; each constructor is `(name digest, type digest)`.
#[derive(Clone, Debug)]
pub struct IndSpec {
    pub name: Digest,
    pub ty: Digest,
    pub ctors: Vec<(Digest, Digest)>,
}

impl IndSpec {
    /// The block-relative type followed by ordered constructor name/type pairs.
    pub fn opening(&self) -> Vec<[u32; 8]> {
        std::iter::once(&self.ty)
            .chain(self.ctors.iter().flat_map(|(name, ty)| [name, ty]))
            .map(to_u32s)
            .collect()
    }
}

pub fn ind_spec(spec: &IndSpec) -> Result<Digest> {
    let mut payload = vec![spec.name, spec.ty];
    for (n, t) in &spec.ctors {
        payload.push(*n);
        payload.push(*t);
    }
    hash_tagged(tag::IND_SPEC, &[spec.ctors.len() as u64], &payload)
}

pub fn block_address_from_specs(u: u64, num_params: u64, specs: &[Digest]) -> Result<Digest> {
    hash_tagged(tag::ADDR_BLOCK, &[u, num_params, specs.len() as u64], specs)
}

pub fn block_address(u: u64, num_params: u64, specs: &[IndSpec]) -> Result<Digest> {
    let members = specs.iter().map(ind_spec).collect::<Result<Vec<_>>>()?;
    block_address_from_specs(u, num_params, &members)
}

pub fn member_address(block: &Digest, role: u64, i: u64, j: u64) -> Result<Digest> {
    declaration_hash(tag::ADDR_MEMBER, &[role, i, j], &[*block])
}

/// The primitive addresses are pinned to the Lean v4.36.0 Init export.
pub fn nat_address() -> Digest {
    reserved::pinned_address("Nat")
}

pub fn string_address() -> Digest {
    reserved::pinned_address("String")
}

pub fn char_address() -> Digest {
    reserved::pinned_address("Char")
}

pub fn char_of_nat_address() -> Digest {
    reserved::pinned_address("Char.ofNat")
}

pub fn list_nil_address() -> Digest {
    reserved::pinned_address("List.nil")
}

pub fn list_cons_address() -> Digest {
    reserved::pinned_address("List.cons")
}

pub fn string_of_list_address() -> Digest {
    reserved::pinned_address("String.ofList")
}

pub fn nat_ble_address() -> Digest {
    reserved::pinned_address("Nat.ble")
}

pub fn nat_beq_address() -> Digest {
    reserved::pinned_address("Nat.beq")
}

pub fn nat_sub_address() -> Digest {
    reserved::pinned_address("Nat.sub")
}

pub fn nat_mul_address() -> Digest {
    reserved::pinned_address("Nat.mul")
}

pub fn nat_div_address() -> Digest {
    reserved::pinned_address("Nat.div")
}

pub fn nat_mod_address() -> Digest {
    reserved::pinned_address("Nat.mod")
}

pub fn nat_gcd_address() -> Digest {
    reserved::pinned_address("Nat.gcd")
}

pub fn nat_land_address() -> Digest {
    reserved::pinned_address("Nat.land")
}

pub fn nat_lor_address() -> Digest {
    reserved::pinned_address("Nat.lor")
}

pub fn nat_xor_address() -> Digest {
    reserved::pinned_address("Nat.xor")
}

pub fn nat_pow_address() -> Digest {
    reserved::pinned_address("Nat.pow")
}

pub fn nat_shift_left_address() -> Digest {
    reserved::pinned_address("Nat.shiftLeft")
}

pub fn nat_shift_right_address() -> Digest {
    reserved::pinned_address("Nat.shiftRight")
}

pub fn nat_add_address() -> Digest {
    reserved::pinned_address("Nat.add")
}

pub fn nat_constructor_address(successor: bool) -> Digest {
    reserved::pinned_address(if successor { "Nat.succ" } else { "Nat.zero" })
}

pub fn bool_constructor_address(value: bool) -> Digest {
    reserved::pinned_address(if value { "Bool.true" } else { "Bool.false" })
}

pub fn inductive_info(
    name: &Digest,
    u: u64,
    num_params: u64,
    num_indices: u64,
    num_ctors: u64,
    is_rec: bool,
    ty: &Digest,
) -> Result<Digest> {
    hash_tagged(
        tag::INFO_IND,
        &[u, num_params, num_indices, num_ctors, is_rec as u64],
        &[*name, *ty],
    )
}

pub fn constructor_info(
    name: &Digest,
    u: u64,
    num_params: u64,
    num_fields: u64,
    ty: &Digest,
) -> Result<Digest> {
    hash_tagged(tag::INFO_CTOR, &[u, num_params, num_fields], &[*name, *ty])
}

#[derive(Clone, Copy, Debug)]
pub struct RecRule {
    pub ctor: Digest,
    pub nfields: u64,
    pub rhs: Digest,
}

pub fn rec_rule(rule: &RecRule) -> Result<Digest> {
    hash_tagged(tag::REC_RULE, &[rule.nfields], &[rule.ctor, rule.rhs])
}

#[derive(Clone, Debug)]
pub struct RecursorInfo {
    pub name: Digest,
    pub u: u64,
    pub num_params: u64,
    pub num_indices: u64,
    pub num_motives: u64,
    pub num_minors: u64,
    pub k: bool,
    pub ty: Digest,
    pub rules: Vec<RecRule>,
}

pub fn recursor_info(r: &RecursorInfo) -> Result<Digest> {
    let mut payload = vec![r.name, r.ty];
    for rule in &r.rules {
        payload.push(rec_rule(rule)?);
    }
    hash_tagged(
        tag::INFO_REC,
        &[
            r.u,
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

/// Quotient kinds (section 5.3).
pub mod quot_kind {
    pub const QUOT: u64 = 0;
    pub const MK: u64 = 1;
    pub const LIFT: u64 = 2;
    pub const IND: u64 = 3;
}

pub fn quot_package(eq_address: &Digest) -> Digest {
    hash_tagged(tag::ADDR_QUOT_PKG, &[], &[*eq_address]).unwrap()
}
pub fn quot_member(package: &Digest, kind: u64, u: u64, ty: &Digest) -> Result<AddrInfo> {
    Ok(AddrInfo {
        address: declaration_hash(tag::ADDR_QUOT, &[kind], &[*package])?,
        info: hash_tagged(tag::INFO_QUOT, &[u], &[*ty])?,
    })
}

// Sections 6 and 7: axiom sets, cores, leaves, trees

/// The order on addresses: element-wise on canonical integers, element 0 first.
pub fn cmp_digest(a: &Digest, b: &Digest) -> std::cmp::Ordering {
    let ka = a.map(|x| x.as_canonical_u32());
    let kb = b.map(|x| x.as_canonical_u32());
    ka.cmp(&kb)
}

pub fn canonical_axioms(addresses: &[Digest]) -> Vec<Digest> {
    let mut v = addresses.to_vec();
    v.sort_by(cmp_digest);
    v.dedup();
    v
}

/// Digest of the axiom set with these members (any order, duplicates allowed).
pub fn axiom_set(addresses: &[Digest]) -> Result<Digest> {
    let v = canonical_axioms(addresses);
    hash_tagged(tag::AXSET, &[v.len() as u64], &v)
}

/// The K import commitment includes the total count and preserves repeated occurrences.
pub fn import_fold(cores: &[Digest]) -> Result<Digest> {
    let initial = header(tag::IMPORTS, &[cores.len() as u64])?;
    Ok(hash(&initial, cores))
}

pub fn core(address: &Digest, info: &Digest, axioms: &Digest) -> Digest {
    hash_tagged(tag::CORE, &[], &[*address, *info, *axioms]).unwrap()
}

pub fn leaf(core: &Digest) -> Digest {
    hash_tagged(tag::LEAF, &[], &[*core]).unwrap()
}

pub fn node(left: &Digest, right: &Digest) -> Digest {
    hash_tagged(tag::NODE, &[], &[*left, *right]).unwrap()
}

pub fn empty() -> Digest {
    hash_tagged(tag::EMPTY, &[], &[]).unwrap()
}

pub fn export_node(left: &Digest, right: &Digest) -> Digest {
    hash_tagged(tag::EXPORT_NODE, &[], &[*left, *right]).unwrap()
}

pub fn export_empty() -> Digest {
    hash_tagged(tag::EXPORT_EMPTY, &[], &[]).unwrap()
}

/// The canonical tree shape of section 7.
pub fn canonical_tree(
    items: &[Digest],
    node: &impl Fn(&Digest, &Digest) -> Digest,
    empty: Digest,
) -> Digest {
    match items.len() {
        0 => empty,
        1 => items[0],
        n => {
            let m = largest_power_of_two_below(n);
            node(
                &canonical_tree(&items[..m], node, empty),
                &canonical_tree(&items[m..], node, empty),
            )
        }
    }
}

pub fn largest_power_of_two_below(n: usize) -> usize {
    assert!(n >= 2);
    let mut m = 1;
    while m * 2 < n {
        m *= 2;
    }
    m
}

/// The public value `exports` of a kernel proof: the canonical export tree over cores.
pub fn export_tree(cores: &[Digest]) -> Digest {
    canonical_tree(cores, &export_node, export_empty())
}

/// The subtree a link proof contributes: the canonical tree over leaves.
pub fn leaf_tree(leaves: &[Digest]) -> Digest {
    canonical_tree(leaves, &node, empty())
}

pub fn to_u32s(d: &Digest) -> [u32; 8] {
    d.map(|x| x.as_canonical_u32())
}

/// Digest from canonical integers. Panics on a value `>= p`.
pub fn from_u32s(v: [u32; 8]) -> Digest {
    v.map(|x| {
        assert!(x < F::ORDER_U32);
        F::from_u32(x)
    })
}
