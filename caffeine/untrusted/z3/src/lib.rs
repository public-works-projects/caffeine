pub struct Observation {
    pub output: String,
    pub assertions: Vec<String>,
    pub events: Vec<String>,
}

#[cxx::bridge]
mod ffi {
    unsafe extern "C++" {
        include!("caffeine-z3/native/shim.h");
        fn solve_query(
            input: &str,
            assertions: &mut Vec<String>,
            events: &mut Vec<String>,
        ) -> Result<String>;
    }
}

pub fn solve(input: &str) -> Result<Observation, String> {
    let mut assertions = Vec::new();
    let mut events = Vec::new();
    let output =
        ffi::solve_query(input, &mut assertions, &mut events).map_err(|err| err.to_string())?;
    Ok(Observation {
        output,
        assertions,
        events,
    })
}
