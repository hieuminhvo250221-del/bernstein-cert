"""Check each project theorem and concrete replay against the Lean axiom allowlist."""

from pathlib import Path
import re
import subprocess
import tempfile

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def declarations():
    for path in sorted(Path("Bernstein").glob("*.lean")):
        namespaces = []
        for line in path.read_text(encoding="utf-8").splitlines():
            if line.startswith("namespace "):
                namespaces.append(line.split()[1])
            elif line.startswith("end "):
                if namespaces.pop() != line.split()[1]:
                    raise ValueError(path)
            elif match := re.match(r"(?:@\[simp\] )?theorem (\S+)", line):
                yield ".".join([*namespaces, match[1]])


def audit():
    replay = Path("examples/Replay.lean").read_text(encoding="utf-8")
    targets = [*declarations(), *("Replay." + name for name in
               re.findall(r"^theorem (case_\w+)", replay, re.M))]
    if "Bernstein.separation" not in targets or "Replay.case_grid_trap" not in targets:
        raise SystemExit("missing required targets")
    source = replay + "".join(f"\n#print axioms {name}" for name in targets)
    with tempfile.TemporaryDirectory() as tmp:
        file = Path(tmp) / "Audit.lean"
        file.write_text(source, encoding="utf-8")
        proc = subprocess.run(["lake", "env", "lean", str(file)], text=True,
                              encoding="utf-8", stdout=subprocess.PIPE)
    print(proc.stdout)
    proc.check_returncode()
    for target in targets:
        pattern = rf"'{re.escape(target)}' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)"
        found = re.search(pattern, proc.stdout)
        if not found:
            raise SystemExit(f"missing axiom report for {target}")
        used = {s.strip() for s in (found[1] or "").split(",") if s.strip()}
        if used - ALLOWED:
            raise SystemExit(f"{target}: unexpected axioms {used - ALLOWED}")
    print(f"Verified axiom dependencies of {len(targets)} theorems.")


if __name__ == "__main__":
    audit()
