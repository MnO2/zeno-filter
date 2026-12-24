//! Removes of digests that were never inserted. Answers may be wrong after one,
//! but the structure stays sound and nothing panics.
#![no_main]
use libfuzzer_sys::fuzz_target;
use zeno_filter::{Config, Error, Regime, ZenoFilter};

fuzz_target!(|data: &[u8]| {
    let [shape, slots, ops @ ..] = data else {
        return;
    };
    let r = [1, 2, 3, 8][usize::from(shape % 4)];
    let regime = [Regime::Fixed, Regime::Widening][usize::from(shape / 4 % 2)];
    let cfg = Config::new(6, 4 + slots % 5, r)
        .with_regime(regime)
        .with_max_q(11);
    let mut f = ZenoFilter::new(cfg).unwrap();
    let mut len = 0;
    for (k, op) in ops.as_chunks::<3>().0.iter().take(600).enumerate() {
        let h = u64::from(op[1]) << 56 | u64::from(op[2]) << 48;
        match op[0] % 8 {
            0..=2 => len += u64::from(f.insert_hash(h).is_ok()),
            3..=5 => match f.remove_known_hash(h) {
                Ok(()) => len -= 1,
                Err(e) => assert_eq!(e, Error::NoMatch),
            },
            6 => drop(f.grow_one()),
            _ => _ = f.may_contain_hash(h),
        }
        assert_eq!(f.len(), len);
        if k % 32 == 31 {
            f.validate().unwrap();
        }
    }
    f.validate().unwrap();
});
