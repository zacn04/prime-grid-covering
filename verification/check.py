"""Run from the project root after lake build. Requires only Python's standard library."""
import json
import re
import subprocess
from collections import Counter
from pathlib import Path

allowed = {"propext", "Classical.choice", "Quot.sound"}
manifest = json.loads(Path("lake-manifest.json").read_text())
for dep in manifest["packages"]:
    directory = Path(manifest["packagesDir"]) / dep["name"]
    git = ["git", "-c", "core.fsmonitor=false", "-C", str(directory)]
    revision = subprocess.check_output(git + ["rev-parse", "HEAD"], text=True).strip()
    if revision != dep["rev"]:
        raise SystemExit(f"Wrong revision in {directory}")
    if subprocess.check_output(git + ["status", "--porcelain"]):
        raise SystemExit(f"Modified dependency in {directory}")
print(f"Matched {len(manifest['packages'])} clean checkouts to the manifest.")

# Source convention in these modules: one public declaration per line at column zero.
public = set()
files = [Path("PrimeGrid.lean"), *Path("PrimeGrid").rglob("*.lean")]
for file in files:
    src = file.read_text()
    if re.search(r"\b(sorry|sorryAx|axiom|admit|native_decide|unsafe|extern|implemented_by)\b", src):
        raise SystemExit(f"Review forbidden declaration or tactic in {file}")
    declared = re.findall(r"^(?:@\[.*?\] )?(?:theorem|lemma|def|abbrev|instance) ([^\s:]+)", src, re.M)
    namespace = ".".join(file.parent.parts) + "."
    public.update(namespace + name for name in declared)

report = subprocess.check_output(["lake", "env", "lean", "verification/Audit.lean"], text=True)
pattern = r"^'([^']+)' (?:depends on axioms: \[([^\]]+)\]|does not depend on any axioms)$"
rows = re.findall(pattern, report, re.M)
if "error:" in report or "warning:" in report:
    raise SystemExit("Unexpected diagnostic in the audit")
if len(rows) != len(public) or {name for name, _ in rows} != public:
    raise SystemExit(f"Audit coverage mismatch: {public ^ {name for name, _ in rows}}")
for name, axioms in rows:
    unexpected = set(filter(None, axioms.split(", "))) - allowed
    if unexpected:
        raise SystemExit(f"Unexpected axioms for {name}: {unexpected}")
print(f"Verified {len(rows)} axiom reports for all named public declarations.")
for deps, count in Counter(s for _, s in rows).most_common():
    print(f"{count:3}  {deps or 'no axioms'}")

if Path("verification/audit.txt").read_text() != report:
    raise SystemExit("Saved audit differs from the current Lean output.")
print("The saved report matches the current output.")

baseline = Path("verification/half-api.txt").read_text()
api = subprocess.check_output(["lake", "env", "lean", "verification/HalfAPI.lean"], text=True)
if api != baseline:
    raise SystemExit("An original half-radius signature changed. Compare with verification/half-api.txt.")
print("All 253 original half-radius signatures match the baseline.")
