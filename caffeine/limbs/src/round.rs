// R-ARITH-01, AR-ROUND. Both normalized rows use the same symbolic atom.
// Input is a*x + b >= 0. Requested output is c*x + bound >= 0.
// q is the exact floor of b/d. The displayed bound may weaken it.
pub fn round(a: i32, b: i32, c: i32, bound: i32, d: i32, q: i32, r: i32) -> bool {
    let scaled = d as i64 * c as i64;
    let constant = d as i64 * q as i64 + r as i64;
    d > 0 && r >= 0 && r < d && scaled == a as i64 && constant == b as i64 && q <= bound
}
