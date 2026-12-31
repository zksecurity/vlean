"""Build the wrapper with a faster duplicate check for ProveKit's long LogUp row."""
from pathlib import Path
import json
import shutil
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
cargo = ["cargo", "metadata", "--locked", "--format-version", "1"]
metadata = json.loads(subprocess.check_output(cargo, cwd=here))
package, = [pkg for pkg in metadata["packages"] if pkg["name"] == "provekit-common"]
if package["version"] != "1.2.1":
    sys.exit("Review the duplicate check for this version of ProveKit")

# Use a Cargo path override so the registry and lock file are untouched.
with tempfile.TemporaryDirectory() as work:
    crate = Path(work) / "provekit-common"
    shutil.copytree(Path(package["manifest_path"]).parent, crate)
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
    subprocess.run(["cargo", "--config", f'paths = ["{crate}"]', "build",
                    "--locked", "--release"], check=True, cwd=here)
