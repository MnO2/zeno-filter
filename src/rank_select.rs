//! Rank and select on 64-bit words.

/// `SELECT[k << 8 | b]` is the position of the `k`-th set bit of the byte `b`.
static SELECT: [u8; 2048] = {
    let mut t = [0; 2048];
    let mut b = 0;
    while b < 256 {
        let (mut bit, mut k) = (0, 0);
        while bit < 8 {
            if b >> bit & 1 == 1 {
                t[k << 8 | b] = bit as u8;
                k += 1;
            }
            bit += 1;
        }
        b += 1;
    }
    t
};

/// Position of the `k`-th set bit (from zero). `x` must have more than `k`.
#[inline]
pub(crate) fn select(x: u64, k: u32) -> u32 {
    debug_assert!(x.count_ones() > k);
    // Byte-wise prefix popcounts, then the first byte whose prefix exceeds k.
    const ONES: u64 = 0x0101_0101_0101_0101;
    const HIGH: u64 = 0x8080_8080_8080_8080;
    let s = x - (x >> 1 & 0x5555_5555_5555_5555);
    let s = (s & 0x3333_3333_3333_3333) + (s >> 2 & 0x3333_3333_3333_3333);
    let s = ((s + (s >> 4)) & 0x0f0f_0f0f_0f0f_0f0f).wrapping_mul(ONES);
    let over = ((s | HIGH) - u64::from(k + 1) * ONES) & HIGH;
    let byte = over.trailing_zeros() & 0x38;
    let before = ((s << 8) >> byte) as u32 & 0xff;
    let index = (k - before) << 8 | (x >> byte) as u32 & 0xff;
    byte + u32::from(SELECT[index as usize & 2047])
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn select_matches_a_bit_scan() {
        let mut z = 1u64;
        let mut words = vec![1, 1 << 63, u64::MAX, 0x8000_0000_0000_0001];
        for i in 0..4000 {
            z ^= z << 13;
            z ^= z >> 7;
            z ^= z << 17;
            words.push(match i % 3 {
                0 => z,
                1 => z & z.rotate_left(9) & z.rotate_left(23),
                _ => z | z.rotate_left(11),
            });
        }
        for x in words {
            let mut rank = 0;
            for bit in 0..64 {
                if x >> bit & 1 == 1 {
                    assert_eq!(select(x, rank), bit, "x={x:016x} k={rank}");
                    rank += 1;
                }
            }
        }
    }
}
