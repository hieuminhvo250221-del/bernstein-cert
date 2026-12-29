"""Extract proof-completion exercises from this repository's reviewed Lean sources."""

import argparse
from pathlib import Path
import re
import subprocess
import tempfile


TASKS = {
    "split_iff": "Core",
    "sound": "Checker",
    "search_iff": "Checker",
    "contract": "Convergence",
    "depth_bound": "Convergence",
    "alternating": "Obstruction",
    "refute": "Witness",
    "cut_sound": "Cut",
}


def extract(name: str) -> tuple[str, str, str]:
    """Keep just the original imports, preceding context and exact theorem header."""
    source = Path("Bernstein", TASKS[name] + ".lean").read_text(encoding="utf-8")
    start = source.index(f"\ntheorem {name} ")
    end = source.index(":= by\n", start) + len(":= by\n")
    prompt = source[:end]
    body = source[end:].split("\n\n", 1)[0]
    if not body or not all(line.startswith("  ") for line in body.splitlines()):
        raise ValueError(f"unexpected proof layout in {name}")
    stack = []
    for kind, ns in re.findall(r"^(namespace|end) (\w+)$", prompt, re.M):
        if kind == "namespace":
            stack.append(ns)
        elif stack.pop() != ns:
            raise ValueError(f"namespace mismatch in {name}")
    footer = "".join(f"\nend {ns}" for ns in reversed(stack)) + "\n"
    return prompt, body + "\n", footer


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("name", choices=TASKS, nargs="?")
    cli.add_argument("--references", action="store_true")
    args = cli.parse_args()
    if args.references:
        with tempfile.TemporaryDirectory() as directory:
            for name in TASKS:
                target = Path(directory, name + ".lean")
                target.write_text("".join(extract(name)), encoding="utf-8")
                subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", str(target)],
                               check=True)
                print(f"passed {name}", flush=True)
    elif args.name:
        header, _, footer = extract(args.name)
        path = Path("scratch", args.name + ".lean")
        path.parent.mkdir(exist_ok=True)
        with path.open("x", encoding="utf-8", newline="\n") as f:
            f.write(header + "  -- Insert a proof here.\n  skip\n" + footer)
        print(path)
    else:
        print("\n".join(TASKS))


if __name__ == "__main__":
    main()
