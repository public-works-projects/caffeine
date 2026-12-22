#![forbid(unsafe_code)]

fn main() -> Result<(), String> {
    println!("{}", caffeine_worker::specialization_example()?);
    Ok(())
}
