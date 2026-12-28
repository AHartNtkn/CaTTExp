#!/usr/bin/env python3
"""Checks rocq/ without building it. Run by premerge.sh; exits with 1 at a problem.

  1. every .v file is in _RocqProject (the default build) or in Tests/;
  2. no file of the default build requires a test, and no kernel file requires the checker;
  3. the default build has no Example, no Compute and no Print Assumptions;
  4. no file has an axiom or an unfinished proof.
"""
import os, re, sys

ROOT = os.path.dirname(os.path.abspath(__file__))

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

def main():
    library = [l.strip() for l in open(os.path.join(ROOT, "_RocqProject")) if l.strip().endswith(".v")]
    on_disk = sorted(os.path.relpath(os.path.join(d, f), ROOT) for d, _, fs in os.walk(ROOT) for f in fs if f.endswith(".v"))
    tests = [f for f in on_disk if f.startswith("Tests/")]
    problems = [f"{f}: not in _RocqProject and not in Tests/" for f in on_disk if f not in library + tests]
    problems += [f"{f}: listed, but there is no such file" for f in library if f not in on_disk]
    problems += [f"{f}: a test in the default build" for f in library if f in tests]
    for f in on_disk:
        t = without_comments(open(os.path.join(ROOT, f)).read())
        if f in library:
            if "CaTTExp.Tests" in t:
                problems.append(f"{f}: requires a test")
            if f.startswith("Kernel/") and "CaTTExp.Checker" in t:
                problems.append(f"{f}: a kernel file requires the checker")
            for word in re.findall(r"^\s*(?:Local\s+|Time\s+)?(Example|Compute|Eval|Print Assumptions)\b", t, re.M):
                problems.append(f"{f}: {word} belongs in Tests/")
        for word in re.findall(r"^\s*(?:Local\s+|Global\s+)?(Axioms?|Parameters?|Conjecture|Admitted)\b|\b(admit|Admitted)\b", t, re.M):
            problems.append(f"{f}: {word[0] or word[1]}")
    print("\n".join(problems) or f"{len(library)} files in the default build, {len(tests)} test files, 0 problems")
    return 1 if problems else 0

sys.exit(main())
