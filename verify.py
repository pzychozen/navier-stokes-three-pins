"""Build the local statements and list their axioms as reported by Lean."""
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent


def main():
    subprocess.run(["lake", "build"], check=True, cwd=ROOT)
    names = []
    for path in sorted((ROOT / "ThreePins").glob("*.lean")):
        source = path.read_text(encoding="utf-8")
        ns = re.search(r"^namespace (\S+)$", source, re.M)[1]
        names.extend(ns + "." + key for key in re.findall(r"^theorem (\w+)", source, re.M))
    required = {"ThreePins.gradient_limit", "ThreePins.Spin.finite_energy_iff",
                "ThreePins.Spin.momentum_iff", "ThreePins.ReturnFlow.obstruction",
                "ThreePins.Twins.opposite_rates"}
    if not required.issubset(names) or len(set(names)) != len(names):
        raise SystemExit("Missing principal theorem or duplicate entries")
    with tempfile.TemporaryDirectory() as folder:
        audit = Path(folder) / "Audit.lean"
        audit.write_text("import ThreePins\n" + "".join(
            "#print axioms " + name + "\n" for name in names), encoding="utf-8")
        report = subprocess.run(["lake", "env", "lean", str(audit)], cwd=ROOT,
                                check=True, stdout=subprocess.PIPE, encoding="utf-8").stdout
    print(report)
    allowed = {"propext", "Quot.sound", "Classical.choice"}
    for name in names:
        m = re.search("'" + re.escape(name) + r"' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]+)\])", report)
        if not m:
            raise SystemExit("Missing axiom report for " + name)
        if m[1] and set(x.strip() for x in m[1].split(",")) - allowed:
            raise SystemExit("Unexpected axiom in " + name)
    print(f"{len(names)} local theorems checked.")


if __name__ == "__main__":
    main()
