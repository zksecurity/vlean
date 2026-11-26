#[test]
fn verifier_normal_dependencies_exclude_producer_libraries() {
    let output = std::process::Command::new(env!("CARGO"))
        .args([
            "tree",
            "--locked",
            "-p",
            "vlean-verify",
            "-e",
            "normal",
            "--prefix",
            "none",
        ])
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let tree = String::from_utf8(output.stdout).unwrap();
    for package in ["vlean-import", "vlean-refcheck", "vlean-plan"] {
        assert!(
            !tree
                .lines()
                .any(|line| line.split_whitespace().next() == Some(package)),
            "{tree}"
        );
    }
}
