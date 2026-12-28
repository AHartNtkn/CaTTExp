#!/usr/bin/env python3
"""Check source layout and restrictions, and audit the build with --audit.

  1. Every .v file is in _RocqProject (the default build), in Tests/ or Audit.v.
  2. No file of the default build requires a test, and no kernel file requires the checker.
  3. The default build has no Example, no Compute and no Print Assumptions.
  4. No file declares an axiom, leaves a proof unfinished or bypasses kernel checks.
  5. Audit.v supplies a proof and an assumption report for every statement.
  6. The compiled library has no axioms or disabled kernel checks.
"""
import argparse
from pathlib import Path
import re
import subprocess
import sys

from build_stages import library_stages

ROOT = Path(__file__).resolve().parent
AUDIT = "Audit.v"
STATEMENTS = "Statements.v"


def without_comments(text):
    """Blank out comments, which nest; strings are left alone."""
    out, depth, i, string = [], 0, 0, False
    while i < len(text):
        two = text[i:i + 2]
        if not string and two == "(*":
            depth += 1; i += 2; out.append("  "); continue
        if not string and depth and two == "*)":
            depth -= 1; i += 2; out.append("  "); continue
        if text[i] == '"' and not depth:
            string = not string
        out.append(text[i] if not depth or text[i] == "\n" else " ")
        i += 1
    return "".join(out)


def check_coverage(sources, problems):
    statements = sources.get(STATEMENTS, "")
    audit = sources.get(AUDIT, "")
    names = sorted(re.findall(r"\bDefinition\s+(\w+)", statements))
    typed = sorted(re.findall(r"\bDefinition\s+(\w+)\s*:\s*(?:Prop|Type)\s*:=", statements))
    if not names or names != typed:
        problems.append(f"{STATEMENTS}: declare each statement explicitly as Prop or Type")
    proofs = re.findall(r"\bDefinition\s+proof_(\w+)\s*:\s*Statements\.(\w+)\s*:=", audit)
    if sorted(proofs) != [(name, name) for name in names]:
        problems.append(f"{AUDIT}: define proof_<name> with type Statements.<name> for each statement")
    reports = re.findall(r"\bPrint\s+Assumptions\s+proof_(\w+)\s*\.", audit)
    if sorted(reports) != names:
        problems.append(f"{AUDIT}: print the assumptions of each statement's audited proof")
    return len(names)


def check_compiled(library, count):
    load_path = ["-Q", ".", "CaTTExp"]
    compiled = subprocess.run(
        ["rocq", "compile", "-q", "-native-compiler", "no", "-w", "-register-all", *load_path, AUDIT],
        cwd=ROOT, stdout=subprocess.PIPE, text=True,
    )
    print(compiled.stdout, end="", flush=True)
    if compiled.returncode:
        return compiled.returncode
    reports = [line.strip() for line in compiled.stdout.splitlines() if line.strip()]
    if reports != ["Closed under the global context"] * count:
        print(f"{AUDIT}: expected one closed assumption report per statement", file=sys.stderr)
        return 1

    modules = ["CaTTExp." + path.removesuffix(".v").replace("/", ".") for path in [*library, AUDIT]]
    checked = subprocess.run(
        ["rocq", "check", "-silent", "-o", *load_path, *modules],
        cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
    )
    print(checked.stdout, end="", flush=True)
    if checked.returncode:
        return checked.returncode
    summary = {line.strip() for line in checked.stdout.splitlines()}
    expected = {
        "CONTEXT SUMMARY",
        "* Theory: Set is predicative",
        "* Theory: Rewrite rules are not allowed",
        "* Axioms: <none>",
        "* Constants/Inductives relying on type-in-type: <none>",
        "* Constants/Inductives relying on unsafe (co)fixpoints: <none>",
        "* Inductives whose positivity is assumed: <none>",
    }
    if not expected.issubset(summary):
        print("rocq check: expected a library context with no axioms or disabled kernel checks", file=sys.stderr)
        return 1
    print(f"{AUDIT}: rocq check accepted the compiled library without axioms or disabled kernel checks.")
    return 0


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--audit", action="store_true")
    args = parser.parse_args()

    project = (ROOT / "_RocqProject").read_text(encoding="utf-8")
    try:
        library = [source for sources in library_stages(project).values() for source in sources]
    except ValueError as error:
        print(error, file=sys.stderr)
        return 1
    sources = {
        f.relative_to(ROOT).as_posix(): without_comments(f.read_text(encoding="utf-8"))
        for f in sorted(ROOT.rglob("*.v"))
    }
    tests = [f for f in sources if f.startswith("Tests/")]
    problems = [f"{f}: not in _RocqProject or Tests/" for f in sources if f not in [*library, *tests, AUDIT]]
    problems += [f"{f}: listed, but there is no such file" for f in library if f not in sources]
    problems += [f"{f}: a test or audit file in the default build" for f in library if f in tests or f == AUDIT]
    if STATEMENTS not in library:
        problems.append(f"{STATEMENTS}: missing from _RocqProject")
    for f, t in sources.items():
        if f in library:
            if "CaTTExp.Tests" in t:
                problems.append(f"{f}: requires a test")
            if f.startswith("Kernel/") and "CaTTExp.Checker" in t:
                problems.append(f"{f}: a kernel file requires the checker")
            for word in re.findall(r"(?:^|(?<=\.)\s+)\s*(?:Local\s+|Time\s+)?(Example|Compute|Eval|Print\s+Assumptions)\b", t, re.M):
                destination = AUDIT if word.startswith("Print") else "Tests/"
                problems.append(f"{f}: {word} belongs in {destination}")
        for word in re.findall(
            r"\b(?:Axioms?|Parameters?|Conjecture|Admitted|admit|bypass_check|"
            r"Unset\s+(?:Guard|Positivity|Universe)\s+Checking|Set\s+Type\s+In\s+Type|"
            r"Declare\s+ML\s+Module)\b", t,
        ):
            problems.append(f"{f}: {word}")
    count = check_coverage(sources, problems)
    print("\n".join(problems) or f"{len(library)} files in the default build, {len(tests)} test files, 0 problems")
    if problems:
        return 1
    return check_compiled(library, count) if args.audit else 0


if __name__ == "__main__":
    sys.exit(main())
