"""Build and audit the Ehrenfest chain using C19Workspace's shared packages."""

import re
import subprocess
import sys
from pathlib import Path


def main() -> None:
    root = Path(__file__).resolve().parent
    options = sys.argv[1:]
    subprocess.run(["lake", *options, "build"], cwd=root, check=True)
    audit = subprocess.check_output(
        ["lake", *options, "env", "lean", "-DwarningAsError=true", "Audit.lean"],
        cwd=root,
        encoding="utf-8",
    )
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    reports = re.findall(r"depends on axioms: \[([^\]]*)\]", audit)
    if len(reports) + audit.count("does not depend on any axioms") != 17:
        raise SystemExit("Expected an axiom report for each theorem in Audit.lean.")
    for report in reports:
        unexpected = {name.strip() for name in report.split(",")} - allowed
        if unexpected:
            raise SystemExit(f"Unexpected axioms: {sorted(unexpected)}")
    print(audit, end="")


if __name__ == "__main__":
    main()
