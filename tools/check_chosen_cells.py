#!/usr/bin/env python3
"""List the rules of spec/kernel-summary.md that notes/chosen-cells.md does not mention.

Run from anywhere in the repository. Exit status 1 if a rule has no mention.
It compares names only: whether a row's argument is right is for a reader.
"""
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
RULE = re.compile(r"^\s*\(([^()\s]+)\)\s{2,}")
FENCE = re.compile(r"```(.*?)```", re.S)


def rule_names(text):
    names = set()
    for block in FENCE.findall(text):
        for line in block.splitlines():
            match = RULE.match(line)
            if match:
                names.add(match.group(1))
    return names


def main():
    summary = (ROOT / "spec" / "kernel-summary.md").read_text(encoding="utf-8")
    note = (ROOT / "notes" / "chosen-cells.md").read_text(encoding="utf-8")
    names = rule_names(summary)
    if not names:
        sys.exit("no rule names found in spec/kernel-summary.md")
    missing = sorted(name for name in names if f"({name})" not in note)
    for name in missing:
        print(f"no row for ({name})")
    print(f"{len(names)} rules, {len(missing)} without a row")
    return 1 if missing else 0


if __name__ == "__main__":
    sys.exit(main())
