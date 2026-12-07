//! The lenient switches of `vlean_trace::lenient` (`DESIGN.md` section 11.10, `PORT.md`) are
//! test-only: the scope that sets them exists only with the cargo feature `lenient-admission`,
//! only dev-dependencies enable that feature, and no non-test source enters a lenient scope.
//! The separate sound certificate-fixture feature is also restricted to dev-dependencies.
use std::{fs, path::Path};

fn sources(dir: &Path, out: &mut Vec<std::path::PathBuf>) {
    for entry in fs::read_dir(dir).unwrap() {
        let path = entry.unwrap().path();
        if path.is_dir() {
            sources(&path, out);
        } else if path.extension().is_some_and(|e| e == "rs" || e == "toml") {
            out.push(path);
        }
    }
}

#[test]
fn lenient_scopes_are_entered_only_by_tests() {
    let crates = Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap();
    let root = crates.parent().unwrap();
    let mut files = vec![root.join("Cargo.toml")];
    sources(crates, &mut files);
    let mut offenders = Vec::new();
    for file in &files {
        let relative = file
            .strip_prefix(crates)
            .or_else(|_| file.strip_prefix(root))
            .unwrap()
            .to_string_lossy()
            .into_owned();
        let text = fs::read_to_string(file).unwrap();
        let test_only = relative.contains("/tests/")
            || relative.ends_with("/tests.rs")
            || relative.starts_with("vlean-trace/src/lenient/");
        if relative.ends_with("Cargo.toml") {
            // Only `vlean-trace` declares the feature; others enable it as a dev-dependency.
            let mut section = "";
            for line in text.lines() {
                if line.starts_with('[') {
                    section = line;
                }
                for feature in ["lenient-admission", "certificate-test-support"] {
                    if line.contains(feature)
                        && section != "[dev-dependencies]"
                        && !(relative == "vlean-trace/Cargo.toml" && section == "[features]")
                    {
                        offenders.push(format!("{relative}: {line}"));
                    }
                }
            }
            continue;
        }
        if test_only {
            continue;
        }
        for needle in [
            "lenient::with",
            "lenient::generated",
            "lenient::export",
            "lenient::cases",
            "lenient-admission",
        ] {
            if text.contains(needle) && relative != "vlean-trace/src/lenient/mod.rs" {
                offenders.push(format!("{relative}: {needle}"));
            }
        }
    }
    assert!(offenders.is_empty(), "{offenders:#?}");
}
