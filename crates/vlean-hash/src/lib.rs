//! The vlean hashing specification, `docs/hashing.md`, in plain Rust.
//!
//! Trusted: the verifier uses this crate to turn an exported Lean statement into an address
//! (`DESIGN.md` section 5.4). Section numbers below refer to `docs/hashing.md`.
//!
//! The functions at the top level hash one object from the digests of its children, as the
//! circuits do (a Merkle-DAG digest per node). [`term`] adds recursive level and expression types
//! with block-relative hashing, for tests, vectors, and small tools.

use std::sync::OnceLock;

pub use p3_baby_bear::BabyBear as F;
use p3_baby_bear::{default_babybear_poseidon2_16, Poseidon2BabyBear};
use p3_field::{PrimeCharacteristicRing, PrimeField32};
use p3_symmetric::Permutation;

pub mod quotient;
pub mod term;

/// A digest: 8 field elements.
pub type Digest = [F; 8];

/// The all-zero digest.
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

/// Errors for inputs the specification does not encode.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum HashError {
    /// A small header field is `2^30` or more.
    SmallFieldTooLarge(u64),
    /// A Nat literal string is not a decimal numeral.
    BadNatLiteral(String),
    FreeVariableInClosedHash,
    MemberInJudgment,
    InvalidJudgmentHeader,
}

impl std::fmt::Display for HashError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{self:?}")
    }
}
impl std::error::Error for HashError {}

pub type Result<T> = std::result::Result<T, HashError>;

// ------------------------------------------------------------------------------------------------
// Section 1: permutation and compression
// ------------------------------------------------------------------------------------------------

/// The Poseidon2 permutation of section 1.
pub fn permutation() -> &'static Poseidon2BabyBear<16> {
    static PERM: OnceLock<Poseidon2BabyBear<16>> = OnceLock::new();
    PERM.get_or_init(default_babybear_poseidon2_16)
}

pub fn permute(state: [F; 16]) -> [F; 16] {
    let mut s = state;
    permutation().permute_mut(&mut s);
    s
}

/// `compress(a, b)`: the first 8 elements of `P(a || b)`.
pub fn compress(a: &Digest, b: &Digest) -> Digest {
    let mut s = [F::ZERO; 16];
    s[..8].copy_from_slice(a);
    s[8..].copy_from_slice(b);
    permute(s)[..8].try_into().unwrap()
}

// ------------------------------------------------------------------------------------------------
// Section 2: the object hash
// ------------------------------------------------------------------------------------------------

fn small(x: u64) -> Result<F> {
    if x >= SMALL_LIMIT as u64 {
        return Err(HashError::SmallFieldTooLarge(x));
    }
    Ok(F::from_u64(x))
}

/// A header from a tag and small fields. Panics if more than 7 fields are given.
pub fn header(tag: u32, fields: &[u64]) -> Result<Digest> {
    assert!(fields.len() <= 7, "a header holds at most 7 small fields");
    let mut h = ZERO;
    h[0] = F::from_u32(tag);
    for (i, &x) in fields.iter().enumerate() {
        h[1 + i] = small(x)?;
    }
    Ok(h)
}

/// Absorb a v3 payload from its complete object header (hashing specification §2).
pub fn hash(header: &Digest, payload: &[Digest]) -> Digest {
    if payload.is_empty() {
        return compress(header, &ZERO);
    }
    payload
        .iter()
        .fold(*header, |state, item| compress(&state, item))
}

/// Hash with a header built from a tag and small fields.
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
        payload.push(block);
    }
    Ok(hash(&h, &payload))
}

// ------------------------------------------------------------------------------------------------
// Section 4: levels, expressions, names
// ------------------------------------------------------------------------------------------------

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

/// Hash a structural variable using the open digest of its carried type.
pub fn expr_fvar(level: u64, ty: &Digest) -> Result<Digest> {
    hash_tagged(tag::EXPR_FVAR, &[level], &[*ty])
}

/// Address and interface of a section 8.14 judgment over checked operands.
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
/// A Nat literal from Lean's decimal representation.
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

/// Unicode scalar values of a string.
pub fn code_points(s: &str) -> Vec<u32> {
    s.chars().map(|c| c as u32).collect()
}

/// A Lean name component.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum NamePart {
    Str(String),
    Num(String),
}

/// `name_digest` of `anonymous`.
pub fn name_anon() -> Digest {
    hash_tagged(tag::NAME_ANON, &[], &[]).unwrap()
}
/// `name_digest` of `Name.str prefix s`, from the prefix's digest.
pub fn name_str(prefix: &Digest, s: &str) -> Result<Digest> {
    hash_packed(tag::NAME_STR, &code_points(s), &[*prefix])
}
/// `name_digest` of `Name.num prefix n`, from the prefix's digest; `n` is a decimal numeral.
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

// ------------------------------------------------------------------------------------------------
// Section 5: declarations
// ------------------------------------------------------------------------------------------------

/// Address and info digest of a declaration.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AddrInfo {
    pub address: Digest,
    pub info: Digest,
}

pub fn axiom(u: u64, name: &Digest, ty: &Digest) -> Result<AddrInfo> {
    Ok(AddrInfo {
        address: hash_tagged(tag::ADDR_AXIOM, &[u], &[*name, *ty])?,
        info: hash_tagged(tag::INFO_AXIOM, &[u], &[*ty])?,
    })
}
pub fn definition(u: u64, name: &Digest, ty: &Digest, value: &Digest) -> Result<AddrInfo> {
    Ok(AddrInfo {
        address: hash_tagged(tag::ADDR_DEF, &[u], &[*name, *ty, *value])?,
        info: hash_tagged(tag::INFO_DEF, &[u], &[*ty, *value])?,
    })
}
pub fn theorem(u: u64, name: &Digest, ty: &Digest) -> Result<AddrInfo> {
    Ok(AddrInfo {
        address: hash_tagged(tag::ADDR_THM, &[u], &[*name, *ty])?,
        info: hash_tagged(tag::INFO_THM, &[u], &[*ty])?,
    })
}
pub fn opaque(u: u64, name: &Digest, ty: &Digest, value: &Digest) -> Result<AddrInfo> {
    Ok(AddrInfo {
        address: hash_tagged(tag::ADDR_OPAQUE, &[u], &[*name, *ty, *value])?,
        info: hash_tagged(tag::INFO_OPAQUE, &[u], &[*ty])?,
    })
}

/// Roles of block members (section 5.2).
pub mod role {
    pub const INDUCTIVE: u64 = 0;
    pub const CONSTRUCTOR: u64 = 1;
    pub const RECURSOR: u64 = 2;
}

/// One inductive type of a block: its name digest and block-relative type digest, and for each
/// constructor its name digest and block-relative type digest.
#[derive(Clone, Debug)]
pub struct IndSpec {
    pub name: Digest,
    pub ty: Digest,
    pub ctors: Vec<(Digest, Digest)>,
}

pub fn ind_spec(spec: &IndSpec) -> Result<Digest> {
    let mut payload = vec![spec.name, spec.ty];
    for (n, t) in &spec.ctors {
        payload.push(*n);
        payload.push(*t);
    }
    hash_tagged(tag::IND_SPEC, &[spec.ctors.len() as u64], &payload)
}

/// Fold the ordered member specifications from the complete block header.
pub fn block_address_from_specs(u: u64, num_params: u64, specs: &[Digest]) -> Result<Digest> {
    hash_tagged(tag::ADDR_BLOCK, &[u, num_params, specs.len() as u64], specs)
}

pub fn block_address(u: u64, num_params: u64, specs: &[IndSpec]) -> Result<Digest> {
    let members = specs.iter().map(ind_spec).collect::<Result<Vec<_>>>()?;
    block_address_from_specs(u, num_params, &members)
}

pub fn member_address(block: &Digest, role: u64, i: u64, j: u64) -> Result<Digest> {
    hash_tagged(tag::ADDR_MEMBER, &[role, i, j], &[*block])
}

fn nat_block_address() -> Digest {
    let name = name_str(&name_anon(), "Nat").unwrap();
    let self_ty = expr_self(0, &level_list(&[]).unwrap()).unwrap();
    let sort = expr_sort(&level_succ(&level_zero()));
    let spec = IndSpec {
        name,
        ty: sort,
        ctors: vec![
            (name_str(&name, "zero").unwrap(), self_ty),
            (
                name_str(&name, "succ").unwrap(),
                expr_pi(&self_ty, &self_ty),
            ),
        ],
    };
    block_address(0, 0, &[spec]).unwrap()
}

/// Address of the inductive used by Lean's natural-number literal typing rule.
pub fn nat_address() -> Digest {
    member_address(&nat_block_address(), role::INDUCTIVE, 0, 0).unwrap()
}

/// Pinned member used when exposing the constructor of a natural literal.
pub fn nat_constructor_address(successor: bool) -> Digest {
    member_address(
        &nat_block_address(),
        role::CONSTRUCTOR,
        0,
        u64::from(successor),
    )
    .unwrap()
}

/// Address of the String type exported by the pinned Lean v4.36.0 Init.
/// `crates/vlean-import/tests/pinned_addresses.rs` derives it with the importer.
pub fn string_address() -> Digest {
    from_u32s([
        0x1eafea05, 0x2bdfb7e5, 0x756a4ea9, 0x658f9e10, 0x7138b42b, 0x6c6d6112, 0x641af601,
        0x353beebd,
    ])
}

/// Lean v4.36.0 Init address of Char.
pub fn char_address() -> Digest {
    from_u32s([
        0x3a687e14, 0x75d33955, 0x6396f56e, 0x2477920f, 0x5c0cb821, 0x1f6ae0a3, 0x5b073ce4,
        0x37b14f19,
    ])
}

/// Lean v4.36.0 Init address of Char.ofNat.
pub fn char_of_nat_address() -> Digest {
    from_u32s([
        0x2e6203e3, 0x5eaa7a7c, 0x63157fdf, 0x08c51297, 0x765352ba, 0x2f242e48, 0x52c24612,
        0x31626c16,
    ])
}

/// Lean v4.36.0 Init address of List.nil.
pub fn list_nil_address() -> Digest {
    from_u32s([
        0x74456b07, 0x73ef985e, 0x2bc9fee9, 0x3b5a3655, 0x469a4a0d, 0x5016c6e4, 0x56e65d3b,
        0x3d3ac039,
    ])
}

/// Lean v4.36.0 Init address of List.cons.
pub fn list_cons_address() -> Digest {
    from_u32s([
        0x6653277d, 0x38f39a8b, 0x4a46728a, 0x619d0235, 0x2e67ad99, 0x37e39ef7, 0x2f12376f,
        0x12bc714c,
    ])
}

/// Lean v4.36.0 Init address of String.ofList.
pub fn string_of_list_address() -> Digest {
    from_u32s([
        0x0039e921, 0x6d5aa7ec, 0x62f19e3d, 0x27b23da4, 0x3e2d5868, 0x0cac440d, 0x40398dd7,
        0x1577d491,
    ])
}

/// Address of Nat.ble, checked against Lean v4.36.0 Init in pinned_addresses.rs.
pub fn nat_ble_address() -> Digest {
    from_u32s([
        0x12087644, 0x080b2f6d, 0x36161609, 0x3fcb30af, 0x17cf28e0, 0x4c3f3c3d, 0x6a8a25cf,
        0x252a8b11,
    ])
}

/// Address of the result constructor of Nat.ble, checked in pinned_addresses.rs.
pub fn bool_constructor_address(value: bool) -> Digest {
    from_u32s(if value {
        [
            0x3149a055, 0x37c7d297, 0x6e790b55, 0x01e8a3e7, 0x0143c64d, 0x19921040, 0x568d76ba,
            0x48517150,
        ]
    } else {
        [
            0x563f96af, 0x66c2c19f, 0x32a2a5b9, 0x73571038, 0x6eff000f, 0x3d0b093f, 0x18dc18b5,
            0x399354ad,
        ]
    })
}

/// Pinned Lean v4.36.0 address of Nat.beq.
pub fn nat_beq_address() -> Digest {
    from_u32s([
        0x7790d524, 0x47780c36, 0x2d9e95e3, 0x36269ef8, 0x569c8988, 0x0282ac6c, 0x1578370a,
        0x0359f4fe,
    ])
}

/// Pinned Lean v4.36.0 address of Nat.sub.
pub fn nat_sub_address() -> Digest {
    from_u32s([
        0x67dd01b2, 0x23486960, 0x161592a4, 0x56a6b40b, 0x5e8d73bb, 0x7139fd22, 0x27fd7ccd,
        0x3ec35a9a,
    ])
}

/// Pinned Lean v4.36.0 address of Nat.mul.
pub fn nat_mul_address() -> Digest {
    from_u32s([
        0x3db2826c, 0x611f5282, 0x47dada4c, 0x604b0aa6, 0x56e0e2a5, 0x59a5029d, 0x42da3ada,
        0x22635582,
    ])
}

/// Pinned Lean v4.36.0 address of Nat.div.
pub fn nat_div_address() -> Digest {
    from_u32s([
        0x46931461, 0x08994101, 0x64c87c71, 0x379590a6, 0x5f903f22, 0x47e1a0a6, 0x4890c896,
        0x3b9dcc0c,
    ])
}

/// Pinned Lean v4.36.0 address of Nat.mod.
pub fn nat_mod_address() -> Digest {
    from_u32s([
        0x76790804, 0x416823ff, 0x164c860e, 0x777a33f5, 0x0522a6f6, 0x3d778057, 0x4e829394,
        0x4ba450a6,
    ])
}

/// Pinned Lean v4.36.0 address of Nat.gcd.
pub fn nat_gcd_address() -> Digest {
    from_u32s([
        0x413baa19, 0x246269cd, 0x5f7dde7d, 0x2cc874ee, 0x23b4581b, 0x512af91b, 0x71842405,
        0x0d7297ab,
    ])
}

/// Pinned Lean v4.36.0 address of Nat.land.
pub fn nat_land_address() -> Digest {
    from_u32s([
        0x62cc5478, 0x4a64310c, 0x627de04b, 0x54feae5f, 0x58c646d3, 0x05d3d157, 0x73cd0480,
        0x3d8074a9,
    ])
}

/// Pinned Lean v4.36.0 address of Nat.lor.
pub fn nat_lor_address() -> Digest {
    from_u32s([
        0x6aeb0d6f, 0x25b12299, 0x753f7dcc, 0x559f654c, 0x71d352c4, 0x21277e10, 0x111798d1,
        0x485f0bf4,
    ])
}

/// Pinned Lean v4.36.0 address of Nat.xor.
pub fn nat_xor_address() -> Digest {
    from_u32s([
        0x02e7376d, 0x07c89a2f, 0x3955b9fe, 0x1c47ff50, 0x193817ac, 0x2d23329e, 0x696d1fec,
        0x306913f9,
    ])
}

/// Pinned Lean v4.36.0 address of Nat.pow.
pub fn nat_pow_address() -> Digest {
    from_u32s([
        0x72dd3740, 0x0ab6f899, 0x3c97e076, 0x5660662f, 0x5716fe59, 0x06e2c95f, 0x2fbefb20,
        0x2953d7cf,
    ])
}

/// Pinned Lean v4.36.0 address of Nat.shiftLeft.
pub fn nat_shift_left_address() -> Digest {
    from_u32s([
        0x10230f27, 0x6aba1501, 0x2609eb5e, 0x4b4dd563, 0x3c9b865f, 0x6f53f716, 0x1dc97217,
        0x034bba7c,
    ])
}

/// Pinned Lean v4.36.0 address of Nat.shiftRight.
pub fn nat_shift_right_address() -> Digest {
    from_u32s([
        0x5adb1d32, 0x300ec29b, 0x680675e3, 0x3f6eef7d, 0x6ac8a602, 0x05bf4fe7, 0x281c6c5f,
        0x337fa9f3,
    ])
}

/// Address of Nat.add in the pinned Lean v4.36.0 Init export.
/// `crates/vlean-import/tests/pinned_addresses.rs` derives it with the importer.
pub fn nat_add_address() -> Digest {
    from_u32s([
        0x1ca95a79, 0x534dec43, 0x6644aea5, 0x2b396363, 0x19113816, 0x6541568e, 0x395708fa,
        0x142aa4e6,
    ])
}

/// Type and recursor addresses for a single constructor-free type with no parameters.
pub fn empty_inductive_addresses(u: u64, name: Digest, ty: Digest) -> Result<[Digest; 2]> {
    let block = block_address(
        u,
        0,
        &[IndSpec {
            name,
            ty,
            ctors: vec![],
        }],
    )?;
    Ok([
        member_address(&block, 0, 0, 0)?,
        member_address(&block, 2, 0, 0)?,
    ])
}

pub fn inductive_info(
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
        &[*ty],
    )
}

pub fn constructor_info(u: u64, num_params: u64, num_fields: u64, ty: &Digest) -> Result<Digest> {
    hash_tagged(tag::INFO_CTOR, &[u, num_params, num_fields], &[*ty])
}

/// A recursor rule: constructor address, number of fields, digest of the right-hand side.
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
    let mut payload = vec![r.ty];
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
        address: hash_tagged(tag::ADDR_QUOT, &[kind], &[*package])?,
        info: hash_tagged(tag::INFO_QUOT, &[u], &[*ty])?,
    })
}

// ------------------------------------------------------------------------------------------------
// Sections 6 and 7: axiom sets, cores, leaves, trees
// ------------------------------------------------------------------------------------------------

/// The order on addresses: element-wise on canonical integers, element 0 first.
pub fn cmp_digest(a: &Digest, b: &Digest) -> std::cmp::Ordering {
    let ka = a.map(|x| x.as_canonical_u32());
    let kb = b.map(|x| x.as_canonical_u32());
    ka.cmp(&kb)
}

/// The canonical list of an axiom set: sorted, without duplicates.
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
    compress(&header(tag::LEAF, &[]).unwrap(), core)
}

pub fn node(left: &Digest, right: &Digest) -> Digest {
    let inner = compress(&header(tag::NODE, &[]).unwrap(), left);
    compress(&inner, right)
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

/// Largest power of two strictly below `n`, for `n >= 2`.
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

/// Digest as canonical integers.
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
