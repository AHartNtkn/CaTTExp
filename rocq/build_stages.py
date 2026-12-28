#!/usr/bin/env python3
"""Read the build stages from the library manifest and check their dependencies."""

import argparse
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
STAGES = {
    "parts-ab": {"Kernel", "Checker", "Facts", "FreeStructure"},
    "parts-cd": {"Soundness", "Canonicity"},
    "part-e": {"Derived"},
}


def library_stages(project):
    stages = {name: [] for name in STAGES}
    seen = set()
    for line in map(str.strip, project.splitlines()):
        if not line.endswith(".v") or line.startswith("#"):
            continue
        if not re.fullmatch(r"(?:\w+/)*\w+\.v", line, re.ASCII):
            raise ValueError(f"invalid library source path in _RocqProject: {line!r}")
        if line in seen:
            raise ValueError(f"duplicate library source in _RocqProject: {line}")
        seen.add(line)
        if line == "Statements.v":
            stages["parts-ab"].append(line)
            continue
        directory = line.split("/", 1)[0]
        for stage, directories in STAGES.items():
            if directory in directories:
                stages[stage].append(line)
                break
        else:
            raise ValueError(f"library source has no build stage: {line}")
    if not stages["parts-ab"]:
        raise ValueError("_RocqProject lists no Part A or B sources")
    return stages


def object_files(sources):
    return [source.removesuffix(".v") + ".vo" for source in sources]


def check_dependencies(root, stages):
    order = {name: i for i, name in enumerate(STAGES)}
    assigned = {file: stage for stage, sources in stages.items() for file in object_files(sources)}
    output = subprocess.check_output(["rocq", "dep", "-f", "_RocqProject"], cwd=root, text=True)
    reported = set()
    for line in output.splitlines():
        targets, colon, dependencies = line.partition(":")
        if not colon:
            continue
        for target in targets.split():
            target = Path(target).as_posix()
            if target not in assigned:
                continue
            reported.add(target)
            for dependency in dependencies.split():
                dependency = Path(dependency)
                if dependency.suffix != ".vo":
                    continue
                if dependency.is_absolute():
                    try:
                        dependency = dependency.relative_to(root)
                    except ValueError:
                        continue
                dependency = dependency.as_posix()
                if dependency not in assigned:
                    raise ValueError(f"{target}: dependency is outside the library manifest: {dependency}")
                if order[assigned[target]] < order[assigned[dependency]]:
                    raise ValueError(
                        f"{target} ({assigned[target]}) depends on {dependency} ({assigned[dependency]})"
                    )
    if missing := set(assigned) - reported:
        raise ValueError(f"missing Rocq dependency data for: {', '.join(sorted(missing))}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stage", choices=(*STAGES, "check-dependencies"))
    args = parser.parse_args()
    try:
        stages = library_stages((ROOT / "_RocqProject").read_text(encoding="utf-8"))
        if args.stage == "check-dependencies":
            check_dependencies(ROOT, stages)
        else:
            print(" ".join(object_files(stages[args.stage])))
        return 0
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        print(error, file=sys.stderr)
        return 1


if __name__ == "__main__":
    sys.exit(main())
