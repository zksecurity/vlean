"""Install layout-only instrumentation into a fresh diagnostic source directory."""
import shutil
import subprocess
import sys
from pathlib import Path

here = Path(__file__).resolve().parent
out = Path(sys.argv[1]).resolve()
out.mkdir(parents=True, exist_ok=False)
# All prover and recorder binaries use the normal uninstrumented checkout.
with subprocess.Popen(["git", "archive", "5bcd48f"], stdout=subprocess.PIPE) as git:
    subprocess.run(["tar", "-xf", "-", "-C", out], stdin=git.stdout, check=True)
    if git.wait():
        raise RuntimeError("source archive failed")
witness = out / "crates/vlean-circuit/src/witness.rs"
s = witness.read_text()
s = s.replace("struct Witness {", "struct Witness {\n    sizing: Option<size::CountRows>,", 1)
s = s.replace("self.rows.entry(name.into()).or_default().push(row);", """
        if !size::ordinary(name) {
            if let Some(c) = &mut self.sizing {
                c.capture(name, row);
                return;
            }
        }
        self.rows.entry(name.into()).or_default().push(row);""", 1)
witness.write_text(s + "\nmod size;\npub use size::measure as measure_layout;\n")
lib = witness.with_name("lib.rs")
with lib.open("a") as f:
    f.write("\npub use witness::measure_layout;\n")
shutil.copyfile(here / "size.rs", witness.parent / "witness/size.rs")
shutil.copyfile(here / "main.rs", out / "crates/vlean-plan/examples/g8_size.rs")
