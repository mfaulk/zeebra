// Generates the module list and dispatch table of the multi-call `lab` example (#1300).
//
// Shared with `build.rs` by `#[path]`, like `build_profile/resolve.rs`, so the library's tests
// exercise the code the build script runs. An example joins the lab by declaring `pub fn main`;
// nothing else lists it, so adding a harness edits no shared file.

/// One example the lab binary carries, and the Cargo features it is compiled under.
#[derive(Debug, PartialEq, Eq)]
pub struct Harness {
    pub name: String,
    pub features: Vec<String>,
}

/// The `required-features` of each `[[example]]` table in a `Cargo.toml`.
fn required_features(manifest: &str) -> Vec<(String, Vec<String>)> {
    let quoted = |text: &str| -> Vec<String> {
        text.split('"')
            .skip(1)
            .step_by(2)
            .map(str::to_string)
            .collect()
    };
    let mut found = Vec::new();
    for table in manifest.split("[[example]]").skip(1) {
        let table = table.split("\n[").next().unwrap_or(table);
        let value = |key: &str| {
            table.lines().find_map(|line| {
                let (name, value) = line.split_once('=')?;
                (name.trim() == key).then(|| quoted(value))
            })
        };
        if let Some(name) = value("name").and_then(|names| names.into_iter().next()) {
            found.push((name, value("required-features").unwrap_or_default()));
        }
    }
    found
}

/// The harnesses among `sources`, which pairs each example's file stem with its text, by name.
///
/// An example is carried when it declares `pub fn main` and is a valid module name. One with a
/// `#[global_allocator]` is not: a binary has one allocator, and a counting allocator would time
/// every other harness under it.
pub fn harnesses(manifest: &str, sources: &[(String, String)]) -> Vec<Harness> {
    let features = required_features(manifest);
    let is_identifier = |name: &str| {
        !name.is_empty()
            && !name.starts_with(|c: char| c.is_ascii_digit())
            && name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
    };
    let mut carried: Vec<Harness> = sources
        .iter()
        .filter(|(name, text)| {
            name != "lab"
                && is_identifier(name)
                && text.lines().any(|line| line.starts_with("pub fn main("))
                && !text.contains("#[global_allocator]")
        })
        .map(|(name, _)| Harness {
            name: name.clone(),
            features: features
                .iter()
                .find(|(example, _)| example == name)
                .map(|(_, required)| required.clone())
                .unwrap_or_default(),
        })
        .collect();
    carried.sort_by(|a, b| a.name.cmp(&b.name));
    carried
}

/// Rust source declaring each harness as a module under `examples_dir` and a `HARNESSES` table.
///
/// The including file supplies `Run`, the row's function type, and `report`, which turns a
/// harness's `main` of any return type into one.
pub fn render(harnesses: &[Harness], examples_dir: &str) -> String {
    let gate = |harness: &Harness| match harness.features.as_slice() {
        [] => String::new(),
        features => {
            let all: Vec<String> = features
                .iter()
                .map(|feature| format!("feature = {feature:?}"))
                .collect();
            format!("#[cfg(all({}))] ", all.join(", "))
        }
    };
    let mut out = String::new();
    for harness in harnesses {
        let path = format!("{examples_dir}/{}.rs", harness.name);
        out += &format!(
            "{}#[path = {path:?}] mod {};\n",
            gate(harness),
            harness.name
        );
    }
    out += "const HARNESSES: &[(&str, Run)] = &[\n";
    for harness in harnesses {
        out += &format!(
            "    {}({:?}, || report({}::main)),\n",
            gate(harness),
            harness.name,
            harness.name
        );
    }
    out += "];\n";
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    fn source(name: &str, text: &str) -> (String, String) {
        (name.to_string(), text.to_string())
    }

    /// An example with `pub fn main` is carried; one with a private `main` is not.
    #[test]
    fn test_only_examples_declaring_pub_main_are_carried() {
        let sources = [
            source("b_study", "use x;\npub fn main() {}\n"),
            source("a_study", "pub fn main() -> ExitCode { todo!() }\n"),
            source("private", "fn main() {}\n"),
        ];
        let names: Vec<String> = harnesses("", &sources)
            .into_iter()
            .map(|h| h.name)
            .collect();
        assert_eq!(names, ["a_study", "b_study"]);
    }

    /// The lab itself, a custom allocator and a non-identifier file name are all left out.
    #[test]
    fn test_the_lab_an_allocator_and_a_bad_name_are_excluded() {
        let sources = [
            source("lab", "pub fn main() {}\n"),
            source(
                "counting",
                "#[global_allocator]\nstatic A: C = C;\npub fn main() {}\n",
            ),
            source("has-hyphen", "pub fn main() {}\n"),
        ];
        assert_eq!(harnesses("", &sources), []);
    }

    /// A harness inherits the `required-features` of its `[[example]]` table, and no other's.
    #[test]
    fn test_required_features_come_from_the_examples_own_table() {
        let manifest = "[[example]]\nname = \"gated\"\ntest = true\n\
                        required-features = [\"one\", \"two\"]\n\n\
                        [[example]]\nname = \"plain\"\ntest = true\n\n\
                        [dependencies]\nname = \"decoy\"\n";
        let sources = [
            source("gated", "pub fn main() {}\n"),
            source("plain", "pub fn main() {}\n"),
            source("unlisted", "pub fn main() {}\n"),
        ];
        let carried = harnesses(manifest, &sources);
        assert_eq!(carried[0].features, ["one", "two"]);
        assert!(carried[1].features.is_empty());
        assert!(carried[2].features.is_empty());
    }

    /// The rendered registry gates a featured harness in both its module and its table row.
    #[test]
    fn test_render_gates_module_and_row_on_the_features() {
        let carried = [Harness {
            name: "gated".to_string(),
            features: vec!["one".to_string(), "two".to_string()],
        }];
        let text = render(&carried, "/repo/examples");
        let gate = "#[cfg(all(feature = \"one\", feature = \"two\"))] ";
        assert!(text.contains(&format!(
            "{gate}#[path = \"/repo/examples/gated.rs\"] mod gated;"
        )));
        assert!(text.contains(&format!("{gate}(\"gated\", ||")));
    }
}
