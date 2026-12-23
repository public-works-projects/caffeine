/// Names reserved for the built-in Ordering type, its constructors and compare.
pub fn reserved(name: &str) -> bool {
    matches!(name, "Ordering" | "Less" | "Equal" | "Greater" | "compare")
}
