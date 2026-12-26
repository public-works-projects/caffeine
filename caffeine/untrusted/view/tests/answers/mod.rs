//! Examples with their answers. A text that is refused for another reason than
//! the one it was written for tests nothing, so the answer is compared whole.
use caffeine_view::check_source;
use serde_json::Value;
use std::path::Path;

/// Each line of `answers.txt` names a file with the first line of its answer.
pub fn answered(folder: &str, count: usize) {
    let tests = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests");
    let folder = tests.join(folder);
    let answers = std::fs::read_to_string(folder.join("answers.txt")).unwrap();
    assert_eq!(answers.lines().count(), count);
    let files = std::fs::read_dir(&folder).unwrap();
    let names = files.map(|file| file.unwrap().file_name().into_string().unwrap());
    assert_eq!(names.filter(|name| name.ends_with(".caf")).count(), count);
    for line in answers.lines() {
        let (name, wanted) = line.split_once(": ").unwrap();
        let source = std::fs::read_to_string(folder.join(name)).unwrap();
        let doc: Value = serde_json::from_str(&check_source(&source, 0)).unwrap();
        if wanted == "checked" {
            assert_eq!(doc["checked"], true, "{name}: {}", doc["error"]);
            continue;
        }
        let message = doc["error"]["message"].as_str();
        let message = message.unwrap_or_else(|| panic!("{name} is checked"));
        // The place and the status as the program prints them. A proof to copy
        // stands on lines of its own.
        let message = message.lines().next().unwrap();
        let above = &source[..doc["error"]["span"]["start"].as_u64().unwrap() as usize];
        let line = above.matches('\n').count() + 1;
        let column = above.rsplit('\n').next().unwrap().chars().count() + 1;
        let (place, said) = wanted.split_once(": ").unwrap();
        assert_eq!(place, format!("{line}:{column}"), "{name}: {message}");
        let (status, said) = said.split_once(": ").unwrap();
        assert_eq!(status.to_lowercase(), doc["status"], "{name}: {message}");
        assert_eq!(said, message, "{name}");
    }
}
