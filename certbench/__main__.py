"""Generate a deterministic Lean replay file and a human-readable scorecard."""

import argparse
import json
from fractions import Fraction as Q
from pathlib import Path

from .emit import module, theorem
from .solver import Problem, solve


def rational(text: str) -> Q:
    if not isinstance(text, str):
        raise ValueError("write rationals as strings to avoid floating-point conversion")
    return Q(text)


def generate(rows: list[dict]) -> tuple[str, str]:
    ids = set()
    proofs = []
    table = [
        "# Certificate search results", "",
        "Depth counts bisections after any initial cut. Leaves include both sides of a cut.",
        "The grid column tests just 65 equally spaced points using exact arithmetic.",
        "Only proved and refuted rows generate Lean obligations.", "",
        "| Case | Budget | Cut | Grid | Search | Leaves | Witness x | Value |",
        "| --- | ---: | ---: | --- | --- | ---: | ---: | ---: |",
    ]
    for row in rows:
        name = row["id"]
        if name in ids:
            raise ValueError(f"duplicate case: {name}")
        ids.add(name)
        p = Problem(tuple(map(rational, row["power"])), tuple(map(rational, row["band"])))
        cut = rational(row["cut"]) if "cut" in row else None
        result = solve(p, row["depth"], cut)
        if "expected" in row and result.status != row["expected"]:
            raise ValueError(f"{name}: expected {row['expected']}, got {result.status}")
        if result.status != "unknown":
            proofs.append(theorem(name, p, result))
        lo, hi = p.band
        grid_ok = all(lo <= p.at(Q(i, 64)) <= hi for i in range(65))
        x = result.point
        leaves = result.tree.leaves() if result.tree else "–"
        table.append(f"| {name} | {row['depth']} | {cut or '–'} | "
                     f"{'pass' if grid_ok else 'fail'} | {result.status} | {leaves} | "
                     f"{x if x is not None else '–'} | {p.at(x) if x is not None else '–'} |")
    return module(proofs), "\n".join(table) + "\n"


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--cases", type=Path, default=Path("cases.json"))
    cli.add_argument("--out", type=Path, default=Path("examples"))
    cli.add_argument("--check", action="store_true", help="reject stale generated files")
    args = cli.parse_args()
    lean, report = generate(json.loads(args.cases.read_text(encoding="utf-8")))
    for file, content in [("Replay.lean", lean), ("Results.md", report)]:
        path = args.out / file
        if args.check:
            if path.read_text(encoding="utf-8") != content:
                raise SystemExit(f"stale output: {path}")
        else:
            path.parent.mkdir(exist_ok=True, parents=True)
            path.write_text(content, encoding="utf-8", newline="\n")
        print(path)


if __name__ == "__main__":
    main()
