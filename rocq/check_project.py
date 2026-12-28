#!/usr/bin/env python3
"""Checks what may be in the default build of rocq/. Run by premerge.sh; exits with 1 at a problem.

  1. every .v file is in _RocqProject (the library) or in _RocqExamples, and not in both;
  2. no file of the library requires a file of the examples;
  3. every `Example` in the library is used by a proof there, and the library has no `Print Assumptions`;
  4. no file has an axiom or an unfinished proof.
"""
import collections, os, re, sys

ROOT = os.path.dirname(os.path.abspath(__file__))
NOT_BUILT = {"ExtractReference.v"}  # compiled by hand, rocq/README.md

def listed(project):
    return [l.strip() for l in open(os.path.join(ROOT, project)) if l.strip().endswith(".v")]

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
    library, examples = listed("_RocqProject"), listed("_RocqExamples")
    problems = []
    on_disk = {os.path.relpath(os.path.join(d, f), ROOT) for d, _, fs in os.walk(ROOT) for f in fs if f.endswith(".v")}
    generated = {f for f in on_disk if os.path.dirname(f) == "" and f.endswith(("Cross.v", "Check.v"))}
    for f in sorted(on_disk - set(library) - set(examples) - NOT_BUILT - generated):
        problems.append(f"{f}: in neither _RocqProject nor _RocqExamples")
    for f in sorted(set(library) & set(examples)):
        problems.append(f"{f}: in both _RocqProject and _RocqExamples")
    for f in sorted((set(library) | set(examples)) - on_disk):
        problems.append(f"{f}: listed, but there is no such file")
    text = {f: without_comments(open(os.path.join(ROOT, f)).read()) for f in library + examples if f in on_disk}
    names = {f[:-2].replace("/", "."): f for f in examples}
    count = collections.Counter(w for f in library if f in text for w in re.findall(r"[A-Za-z_][\w']*", text[f]))
    for f in library:
        t = text.get(f, "")
        for sentence in re.findall(r"\bRequire\b(.*?)\.(?=\s)", t, re.S):
            for word in sentence.split():
                if word.removeprefix("CaTTExp.") in names:
                    problems.append(f"{f}: requires the example file {word}")
        for name in re.findall(r"^\s*(?:Local\s+)?Example\s+([\w']+)", t, re.M):
            if count[name] < 2:
                problems.append(f"{f}: Example {name} is used by no proof; put it in a file of _RocqExamples")
        if re.search(r"\bPrint Assumptions\b", t):
            problems.append(f"{f}: Print Assumptions belongs in Examples/Assumptions.v")
    for f, t in text.items():
        for word in re.findall(r"^\s*(?:Local\s+|Global\s+)?(Axioms?|Parameters?|Conjecture|Admitted)\b|\b(admit|Admitted)\b", t, re.M):
            problems.append(f"{f}: {word[0] or word[1]}")
    print("\n".join(problems) or f"{len(library)} library files, {len(examples)} example files, 0 problems")
    return 1 if problems else 0

sys.exit(main())
