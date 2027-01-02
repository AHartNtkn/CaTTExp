#!/usr/bin/env python3
"""Check source layout and restrictions, and audit the build with --audit.

  1. Every .v file is in _RocqProject (the default build), in Tests/ or Audit.v.
  2. No file of the default build requires a test, and no kernel file requires the checker.
  3. The default build has no Example, no Compute and no Print Assumptions.
  4. No file declares an axiom, leaves a proof unfinished or bypasses kernel checks.
  5. Audit.v supplies a proof and an assumption report for every statement.
  6. The compiled library has no disabled kernel checks. Only Parts C and D
     may use the listed standard-library axioms permitted by Part H.2.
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


COMMENT_MARKERS = re.compile(r'"|\(\*|\*\)')
COMMENT_TEXT = re.compile(r"[^\n]+")


def without_comments(text):
    """Blank out comments, which nest; strings are left alone."""
    parts = []
    depth = 0
    quoted = False
    offset = 0
    for marker in COMMENT_MARKERS.finditer(text):
        token = marker[0]
        if token == '"' and depth == 0:
            quoted = not quoted
        elif token == "(*" and not quoted:
            if depth == 0:
                start = marker.start()
            depth += 1
        elif token == "*)" and depth:
            depth -= 1
            if depth == 0:
                parts.append(text[offset:start])
                offset = marker.end()
                parts.append(COMMENT_TEXT.sub(lambda line: " " * len(line[0]), text[start:offset]))
    if depth:
        parts.append(text[offset:start])
        parts.append(COMMENT_TEXT.sub(lambda line: " " * len(line[0]), text[start:]))
    else:
        parts.append(text[offset:])
    return "".join(parts)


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


# Exact library names used by Parts C and D. Part H.2 permits these
# principles here. Parts A, B and E must remain axiom-free.
CD_AXIOMS = {
    "Stdlib.Logic.ProofIrrelevance.proof_irrelevance",
    "Stdlib.Logic.FunctionalExtensionality.functional_extensionality_dep",
    "Stdlib.Logic.PropExtensionality.propositional_extensionality",
    "Stdlib.Logic.ClassicalEpsilon.constructive_indefinite_description",
    "Stdlib.Logic.Classical_Prop.classic",
}

KERNEL_CHECK_SUMMARY = {
    "* Theory": [["Set is predicative"], ["Rewrite rules are not allowed"]],
    "* Constants/Inductives relying on type-in-type": [["<none>"]],
    "* Constants/Inductives relying on unsafe (co)fixpoints": [["<none>"]],
    "* Inductives whose positivity is assumed": [["<none>"]],
}
AXIOMS_HEADING = "* Axioms"
INDICES_HEADING = "* Inductives relying on indices not mattering"
QUALIFIED_NAME = re.compile(r"(?:[A-Za-z_][A-Za-z_0-9']*\.)+[A-Za-z_][A-Za-z_0-9']*")


def listed_names(section):
    if section == [["<none>"]]:
        return set()
    if len(section) == 1:
        inline, *names = section[0]
        if not inline and names and len(set(names)) == len(names):
            if all(QUALIFIED_NAME.fullmatch(name) for name in names):
                return set(names)
    raise ValueError("unrecognized kernel name list")


def checked_axioms(output):
    """Read the Rocq kernel summary or reject an unrecognized report."""
    lines = [line.strip() for line in output.splitlines() if line.strip()]
    if lines.count("CONTEXT SUMMARY") != 1:
        raise ValueError("expected one kernel summary")
    summary = lines[lines.index("CONTEXT SUMMARY") + 1:]
    if not summary or summary[0] != "===============":
        raise ValueError("unrecognized kernel summary header")
    sections = {}
    current = None
    for line in summary[1:]:
        if line.startswith("* "):
            heading, separator, inline = line.partition(":")
            if not separator:
                raise ValueError(f"unrecognized kernel summary heading: {line}")
            current = [inline.strip()]
            sections.setdefault(heading, []).append(current)
        elif current is not None:
            current.append(line)
        else:
            raise ValueError("unexpected text before the kernel summary sections")
    if sections.keys() != {*KERNEL_CHECK_SUMMARY, AXIOMS_HEADING, INDICES_HEADING}:
        raise ValueError("unrecognized kernel summary sections")
    for heading, expected in KERNEL_CHECK_SUMMARY.items():
        if sections[heading] != expected:
            raise ValueError(f"unexpected kernel setting for {heading}")
    listed_names(sections[INDICES_HEADING])
    return listed_names(sections[AXIOMS_HEADING])


def check_modules(load_path, sources, label, allowed_axioms):
    if not sources:
        return 0
    modules = ["CaTTExp." + path.removesuffix(".v").replace("/", ".") for path in sources]
    checked = subprocess.run(
        ["rocq", "check", "-silent", "-o", *load_path, *modules],
        cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
    )
    print(checked.stdout, end="", flush=True)
    if checked.returncode:
        return checked.returncode
    try:
        axioms = checked_axioms(checked.stdout)
    except ValueError as error:
        print(f"rocq check ({label}): {error}", file=sys.stderr)
        return 1
    unexpected = axioms - allowed_axioms
    if unexpected:
        print(f"rocq check ({label}): unexpected axioms: {', '.join(sorted(unexpected))}", file=sys.stderr)
        return 1
    print(f"rocq check ({label}): the compiled modules passed the kernel and axiom checks.")
    return 0


def check_compiled(stages, count):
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

    pure = [*stages["parts-ab"], *stages["part-e"], AUDIT]
    result = check_modules(load_path, pure, "Parts A, B and E and Audit.v", set())
    if result:
        return result
    return check_modules(load_path, stages["parts-cd"], "Parts C and D", CD_AXIOMS)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--audit", action="store_true")
    args = parser.parse_args()

    project = (ROOT / "_RocqProject").read_text(encoding="utf-8")
    try:
        stages = library_stages(project)
        library = [source for sources in stages.values() for source in sources]
    except ValueError as error:
        print(error, file=sys.stderr)
        return 1
    sources = {
        f.relative_to(ROOT).as_posix(): without_comments(f.read_text(encoding="utf-8"))
        for f in sorted(ROOT.rglob("*.v"))
    }
    tests = [f for f in sources if f.startswith("Tests/")]
    default_sources = set(library)
    allowed_sources = default_sources | set(tests) | {AUDIT}
    problems = [f"{f}: not in _RocqProject or Tests/" for f in sources if f not in allowed_sources]
    problems += [f"{f}: listed, but there is no such file" for f in library if f not in sources]
    problems += [f"{f}: a test or audit file in the default build" for f in library if f in tests or f == AUDIT]
    if STATEMENTS not in library:
        problems.append(f"{STATEMENTS}: missing from _RocqProject")
    for f, t in sources.items():
        if f in default_sources:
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
    return check_compiled(stages, count) if args.audit else 0


if __name__ == "__main__":
    sys.exit(main())
