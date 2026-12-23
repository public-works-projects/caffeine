// Lists the language's examples for the Steps checker, so that one added
// to `examples/steps` is in the menu after a rebuild and nothing else.
// The list is every `.caf` file there, by name, each under its file stem.
use std::{env, fmt::Write as _, fs, path::Path};

const STEPS: &str = "../../examples/steps";

fn main() {
    println!("cargo:rerun-if-changed=build.rs");
    // The directory changes when a file is added to it or taken away.
    println!("cargo:rerun-if-changed={STEPS}");
    let directory = Path::new(&env::var("CARGO_MANIFEST_DIR").unwrap()).join(STEPS);
    let files = fs::read_dir(&directory).expect("read the Steps examples");
    let mut stems: Vec<String> = files
        .filter_map(|entry| entry.ok()?.file_name().into_string().ok())
        .filter_map(|name| name.strip_suffix(".caf").map(str::to_owned))
        .collect();
    stems.sort();
    let mut list = String::from("&[\n");
    for stem in stems {
        let path = directory.join(format!("{stem}.caf"));
        println!("cargo:rerun-if-changed={}", path.display());
        let entry = format!("({stem:?}, \"steps/{stem}.caf\", include_str!({path:?})),");
        writeln!(list, "    {entry}").unwrap();
    }
    list.push_str("]\n");
    let out = Path::new(&env::var("OUT_DIR").unwrap()).join("steps_examples.rs");
    fs::write(out, list).expect("write the list of Steps examples");
}
