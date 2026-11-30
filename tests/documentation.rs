//! The guide's examples are only tested if `src/lib.rs` names the file they live in, and nothing
//! else notices an omission: a guide added without its `include_str!` line compiles nothing and
//! reports no failure.

use std::fs;
use std::path::Path;

/// Every file under `docs/guide/` is included by `src/lib.rs`, so its Rust examples are compiled.
#[test]
fn test_every_guide_document_is_compiled_as_a_doc_test() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let lib = fs::read_to_string(root.join("src/lib.rs")).expect("src/lib.rs is readable");

    let mut missing: Vec<String> = fs::read_dir(root.join("docs/guide"))
        .expect("docs/guide exists")
        .map(|entry| entry.expect("a readable directory entry").file_name())
        .map(|name| name.to_string_lossy().into_owned())
        .filter(|name| name.ends_with(".md"))
        .filter(|name| !lib.contains(&format!("include_str!(\"../docs/guide/{name}\")")))
        .collect();
    missing.sort();

    assert!(
        missing.is_empty(),
        "docs/guide files not included by src/lib.rs, so their examples are never compiled: {missing:?}"
    );
}

/// Every guide `src/lib.rs` names exists, so a renamed file fails here rather than at link time.
#[test]
fn test_every_included_guide_document_exists() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let lib = fs::read_to_string(root.join("src/lib.rs")).expect("src/lib.rs is readable");

    let mut missing: Vec<&str> = lib
        .split("include_str!(\"../docs/guide/")
        .skip(1)
        .filter_map(|tail| tail.split('"').next())
        .filter(|name| !root.join("docs/guide").join(name).exists())
        .collect();
    missing.sort_unstable();

    assert!(
        missing.is_empty(),
        "src/lib.rs includes guide files that do not exist: {missing:?}"
    );
    assert!(
        lib.contains("include_str!(\"../docs/guide/"),
        "src/lib.rs includes no guide documents at all, so this test asserts nothing"
    );
}

/// The root README stays a short landing page: bounded length, and no paragraph long enough to
/// have become a status log.
#[test]
fn test_the_readme_stays_a_landing_page() {
    const MAX_LINES: usize = 120;
    const MAX_PARAGRAPH_LINES: usize = 6;

    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let readme = fs::read_to_string(root.join("README.md")).expect("README.md is readable");

    let lines = readme.lines().count();
    assert!(
        lines <= MAX_LINES,
        "README.md is {lines} lines, over the {MAX_LINES}-line limit. It is a landing page: put \
         results in docs/research/ and status in docs/guide/status.md (see CLAUDE.md)."
    );

    let mut in_code = false;
    let mut run = 0;
    for (index, line) in readme.lines().enumerate() {
        let text = line.trim_start();
        if text.starts_with("```") {
            in_code = !in_code;
        }
        let prose = !in_code
            && !text.is_empty()
            && !["```", "#", "|", "- ", "[!["]
                .iter()
                .any(|p| text.starts_with(p));
        run = if prose { run + 1 } else { 0 };
        assert!(
            run <= MAX_PARAGRAPH_LINES,
            "README.md line {}: a paragraph runs past {MAX_PARAGRAPH_LINES} lines. Keep the \
             landing page scannable; detail belongs in docs/guide/.",
            index + 1
        );
    }
}

/// The value of a top-level `key: value` line in a YAML file, unquoted.
fn top_level_value(text: &str, key: &str) -> Option<String> {
    text.lines()
        .filter(|line| !line.starts_with([' ', '\t', '-', '#']))
        .filter_map(|line| line.split_once(':'))
        .find(|(name, _)| name.trim() == key)
        .map(|(_, value)| value.trim().trim_matches(['"', '\'']).to_owned())
}

/// `CITATION.cff` cites the version `Cargo.toml` declares, so a release cannot leave the citation
/// naming the previous one.
#[test]
fn test_the_citation_names_the_crate_version() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let citation = fs::read_to_string(root.join("CITATION.cff")).expect("CITATION.cff is readable");
    let crate_version = env!("CARGO_PKG_VERSION");

    let cited = top_level_value(&citation, "version")
        .expect("CITATION.cff has a top-level `version:` line");
    assert_eq!(
        cited, crate_version,
        "CITATION.cff cites version {cited}, but Cargo.toml is at {crate_version}. Update \
         `version` and `date-released` in CITATION.cff with the release (docs/guide/development.md, \
         Releasing)."
    );
}
