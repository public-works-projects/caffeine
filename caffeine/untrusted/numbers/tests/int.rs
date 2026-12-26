//! `Int` against num-bigint, which is used nowhere else.
use caffeine_numbers::int::Int;
use num_bigint::BigInt;

struct Random(u64);

impl Random {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }

    // Up to twelve words. Words of only zeros or ones are frequent, for carries.
    fn pair(&mut self) -> (Int, BigInt) {
        let (mut ours, mut theirs) = (Int::default(), BigInt::ZERO);
        for _ in 0..self.next() % 13 {
            let word = match self.next() % 4 {
                0 => 0,
                1 => u64::from(u32::MAX),
                _ => self.next() >> 32,
            };
            ours = ours
                .times(&Int::from(1 << 32))
                .plus(&Int::from(word as i64));
            theirs = (theirs << 32) + word;
        }
        match self.next() % 2 {
            0 => (ours, theirs),
            _ => (ours.negated(), -theirs),
        }
    }
}

fn same(ours: &Int, theirs: &BigInt) {
    assert_eq!(ours.to_string(), theirs.to_string());
    assert_eq!(ours.is_zero(), *theirs == BigInt::ZERO);
    assert_eq!(ours.is_negative(), *theirs < BigInt::ZERO);
    assert_eq!(ours.is_positive(), *theirs > BigInt::ZERO);
    assert_eq!(ours.length() as u64, theirs.bits().div_ceil(32));
}

#[test]
fn as_num_bigint() {
    let mut random = Random(0x9e37_79b9_7f4a_7c15);
    for _ in 0..20_000 {
        let ((a, x), (b, y)) = (random.pair(), random.pair());
        same(&a, &x);
        same(&a.negated(), &-&x);
        same(&a.plus(&b), &(&x + &y));
        same(&a.minus(&b), &(&x - &y));
        same(&a.times(&b), &(&x * &y));
        assert_eq!(a.less(&b), x < y);
        assert_eq!(a == b, x == y);
        assert_eq!(a.minus(&a), Int::default());
        let digits = x.magnitude().to_string();
        assert_eq!(Int::parse(&digits), Some(a.size()));
        assert_eq!(Int::parse(&format!("000{digits}")), Some(a.size()));
        // The remainder is never negative.
        let Some((q, r)) = a.divided(&b) else {
            assert!(b.is_zero());
            continue;
        };
        let size = BigInt::from(y.magnitude().clone());
        let rest = ((&x % &size) + &size) % &size;
        same(&r, &rest);
        same(&q, &((x - rest) / y));
    }
}

#[test]
fn small() {
    for n in [0, 1, -1, 999_999_999, 1_000_000_000, i64::MAX, i64::MIN] {
        assert_eq!(Int::from(n).to_string(), n.to_string());
    }
    assert!(Int::from(-1).is_unit() && Int::from(1).is_unit() && !Int::from(2).is_unit());
    for wrong in ["", "-1", "1a", " 1", "١"] {
        assert_eq!(Int::parse(wrong), None);
    }
}
