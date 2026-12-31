//! Hashing numeric name components of any length. A claim states its names before its proof is
//! checked, so a long numeral must not cost much more than reading it. `vlean_hash::name_num`
//! defines the result, and converts one decimal digit at a time.
use vlean_hash as h;
use vlean_hash::{Digest, NAT_BASE_BITS};

/// Decimal digits that are converted one after another.
const PIECE: usize = 512;
/// Factors up to this many digits are multiplied digit by digit.
const SHORT: usize = 32;
const MASK: u64 = (1 << NAT_BASE_BITS) - 1;

/// `vlean_hash::name_num`.
pub(super) fn name_num(prefix: &Digest, decimal: &str) -> h::Result<Digest> {
    if decimal.is_empty() || !decimal.bytes().all(|b| b.is_ascii_digit()) {
        return h::name_num(prefix, decimal);
    }
    let digits = digits(decimal.as_bytes());
    let (inline, rest) = digits.split_at(digits.len().min(h::INLINE));
    let mut fields = vec![digits.len() as u64];
    fields.extend(inline.iter().map(|&d| u64::from(d)));
    let mut payload = vec![*prefix];
    for chunk in rest.chunks(8) {
        let mut block = [0; 8];
        block[..chunk.len()].copy_from_slice(chunk);
        payload.push(h::from_u32s(block));
    }
    Ok(h::hash(&h::header(h::tag::NAME_NUM, &fields)?, &payload))
}

/// The digits of a decimal numeral in base 2^24, the least significant first, without zeros at the
/// end. Pieces of the numeral are converted and then joined in pairs.
fn digits(decimal: &[u8]) -> Vec<u32> {
    let mut pieces: Vec<Vec<u32>> = decimal.rchunks(PIECE).map(convert).collect();
    let mut power = convert(format!("1{}", "0".repeat(PIECE)).as_bytes());
    while pieces.len() > 1 {
        pieces = pieces
            .chunks(2)
            .map(|pair| {
                let mut joined = pair.get(1).map_or(Vec::new(), |high| product(high, &power));
                add(&mut joined, 0, &pair[0]);
                joined
            })
            .collect();
        if pieces.len() > 1 {
            power = product(&power, &power);
        }
    }
    let mut digits = pieces.pop().unwrap_or_default();
    trim(&mut digits);
    digits
}

fn convert(decimal: &[u8]) -> Vec<u32> {
    let mut digits: Vec<u32> = Vec::new();
    for b in decimal {
        let mut carry = u64::from(b - b'0');
        for d in &mut digits {
            let v = u64::from(*d) * 10 + carry;
            *d = (v & MASK) as u32;
            carry = v >> NAT_BASE_BITS;
        }
        if carry > 0 {
            digits.push(carry as u32);
        }
    }
    digits
}

fn trim(digits: &mut Vec<u32>) {
    while digits.last() == Some(&0) {
        digits.pop();
    }
}

/// `to += b * 2^(24 * shift)`.
fn add(to: &mut Vec<u32>, shift: usize, b: &[u32]) {
    to.resize(to.len().max(shift + b.len()), 0);
    let mut carry = 0;
    for (i, d) in to[shift..].iter_mut().enumerate() {
        if i >= b.len() && carry == 0 {
            return;
        }
        let v = *d + b.get(i).copied().unwrap_or(0) + carry;
        *d = v & MASK as u32;
        carry = v >> NAT_BASE_BITS;
    }
    if carry > 0 {
        to.push(carry);
    }
}

/// `from -= b`, which is not larger.
fn subtract(from: &mut [u32], b: &[u32]) {
    let mut borrow = 0;
    for (i, d) in from.iter_mut().enumerate() {
        let v = i64::from(*d) - i64::from(b.get(i).copied().unwrap_or(0)) - borrow;
        borrow = i64::from(v < 0);
        *d = (v & MASK as i64) as u32;
    }
}

/// The product by Karatsuba's method, without zeros at the end.
fn product(a: &[u32], b: &[u32]) -> Vec<u32> {
    let (a, b) = if a.len() < b.len() { (b, a) } else { (a, b) };
    let mut out = Vec::new();
    if b.is_empty() {
        return out;
    }
    if b.len() <= SHORT {
        out.resize(a.len() + b.len(), 0);
        for (i, &x) in b.iter().enumerate() {
            let mut carry = 0;
            for (j, &y) in a.iter().enumerate() {
                let v = u64::from(out[i + j]) + u64::from(x) * u64::from(y) + carry;
                out[i + j] = (v & MASK) as u32;
                carry = v >> NAT_BASE_BITS;
            }
            out[i + a.len()] = carry as u32;
        }
    } else if 2 * b.len() <= a.len() {
        for (i, part) in a.chunks(b.len()).enumerate() {
            add(&mut out, i * b.len(), &product(part, b));
        }
    } else {
        let half = a.len().div_ceil(2);
        let ((a0, a1), (b0, b1)) = (a.split_at(half), b.split_at(half.min(b.len())));
        let (low, high) = (product(a0, b0), product(a1, b1));
        let sum = |x: &[u32], y: &[u32]| {
            let mut s = x.to_vec();
            add(&mut s, 0, y);
            s
        };
        let mut middle = product(&sum(a0, a1), &sum(b0, b1));
        subtract(&mut middle, &low);
        subtract(&mut middle, &high);
        out = low;
        add(&mut out, half, &middle);
        add(&mut out, 2 * half, &high);
    }
    trim(&mut out);
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Reproducible decimal digits.
    fn random(len: usize, seed: &mut u32) -> String {
        let digit = |_| {
            *seed = seed.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
            char::from(b'0' + (*seed >> 24) as u8 % 10)
        };
        (0..len).map(digit).collect()
    }

    #[test]
    fn numerals_hash_as_the_specification_says() {
        let (prefix, mut seed) = (h::name_str(&h::name_anon(), "A").unwrap(), 1);
        for len in [
            1, 2, 7, 8, 9, 43, 44, 100, 511, 512, 513, 1024, 1025, 1537, 5000, 20_000,
        ] {
            for decimal in [
                random(len, &mut seed),
                "0".repeat(len),
                "9".repeat(len),
                format!("1{}", "0".repeat(len)),
                format!("000{}", random(len, &mut seed)),
            ] {
                assert_eq!(
                    name_num(&prefix, &decimal).unwrap(),
                    h::name_num(&prefix, &decimal).unwrap(),
                    "{decimal}"
                );
            }
        }
        for bad in ["", "-1", "1a", "+1", " 1"] {
            assert!(name_num(&prefix, bad).is_err());
        }
    }

    #[test]
    fn a_million_digits_convert() {
        // Digit by digit this takes minutes.
        assert_eq!(digits("9".repeat(1_000_000).as_bytes()).len(), 138_414);
    }
}
