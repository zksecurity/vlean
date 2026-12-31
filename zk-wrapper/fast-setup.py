"""Generate the pinned wrapper keys with a faster check for the large LogUp row."""
import hashlib
import io
import json
from pathlib import Path
import subprocess
import sys
import tarfile
import tempfile
import tomllib

if len(sys.argv) > 2:
    sys.exit("usage: python3 fast-setup.py [NEW_DIR]")
here = Path(__file__).resolve().parent
repo = here.parent
keys = ["--keys", Path(sys.argv[1]).absolute()] if len(sys.argv) == 2 else []
cargo = ["cargo", "metadata", "--locked", "--features", "vlean-cli/zk", "--format-version", "1"]
metadata = json.loads(subprocess.check_output(cargo, cwd=repo))
lock = tomllib.loads((repo / "Cargo.lock").read_text())
package, = [pkg for pkg in lock["package"] if pkg["name"] == "provekit-common"]
if package["version"] != "1.2.1":
    sys.exit("Review the duplicate check for this version of ProveKit")

# Start from the archive authenticated by Cargo.lock. Leave the registry,
# lock file and the ordinary proving and verifying binary untouched.
manifest, = [Path(p["manifest_path"]) for p in metadata["packages"]
             if p["name"] == package["name"]]
registry = manifest.parents[3]
name = manifest.parent.name
archive = registry / "cache" / manifest.parents[1].name / f"{name}.crate"
data = archive.read_bytes()
if hashlib.sha256(data).hexdigest() != package["checksum"]:
    sys.exit("Unexpected ProveKit source checksum")

with tempfile.TemporaryDirectory() as work:
    with tarfile.open(fileobj=io.BytesIO(data)) as tar:
        tar.extractall(work, filter="data")
    crate = Path(work) / name
    source = crate / "src/r1cs.rs"
    original = source.read_text()
    signature = "fn has_duplicate_witnesses(terms: &[(FieldElement, usize)]) -> bool {"
    if original.count(signature) != 1:
        sys.exit("Could not locate ProveKit duplicate check")
    source.write_text(original.replace(signature, signature + """
    if terms.len() > 64 {
        let mut seen = std::collections::HashSet::with_capacity(terms.len());
        return terms.iter().any(|&(_, index)| !seen.insert(index));
    }"""))
    subprocess.run([
        "cargo", "--config", f'paths = [{json.dumps(str(crate))}]',
        "--config", "profile.release.debug=0",
        "run", "--locked", "--release", "-p", "vlean-cli", "--features", "zk",
        "--target-dir", here / "target/fast-setup",
        "--", "zk", "setup", *keys,
    ], check=True, cwd=repo)
