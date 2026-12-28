#!/usr/bin/env python3
"""Checks what may be in the default build of rocq/. Run by premerge.sh; exits with 1 at a problem.

  1. every .v file is in exactly one of _RocqProject (the library), _RocqDerived and _RocqExamples;
  2. the library requires no derived file and no example, and a derived file requires no example;
  3. every `Example` outside the examples is used by a proof there, and `Print Assumptions` is only in the examples;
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
    library, derived, examples = listed("_RocqProject"), listed("_RocqDerived"), listed("_RocqExamples")
    every = library + derived + examples
    problems = []
    on_disk = {os.path.relpath(os.path.join(d, f), ROOT) for d, _, fs in os.walk(ROOT) for f in fs if f.endswith(".v")}
    generated = {f for f in on_disk if os.path.dirname(f) == "" and f.endswith(("Cross.v", "Check.v"))}
    for f in sorted(on_disk - set(every) - NOT_BUILT - generated):
        problems.append(f"{f}: in none of _RocqProject, _RocqDerived and _RocqExamples")
    for f in sorted(f for f, n in collections.Counter(every).items() if n > 1):
        problems.append(f"{f}: listed more than once")
    for f in sorted(set(every) - on_disk):
        problems.append(f"{f}: listed, but there is no such file")
    text = {f: without_comments(open(os.path.join(ROOT, f)).read()) for f in every if f in on_disk}
    module = lambda f: f[:-2].replace("/", ".")
    later = {f: {module(g) for g in derived + examples} for f in library} | {f: {module(g) for g in examples} for f in derived}
    count = collections.Counter(w for f in library + derived if f in text for w in re.findall(r"[A-Za-z_][\w']*", text[f]))
    for f in library + derived:
        t = text.get(f, "")
        for sentence in re.findall(r"\bRequire\b(.*?)\.(?=\s)", t, re.S):
            for word in sentence.split():
                if word.removeprefix("CaTTExp.") in later[f]:
                    problems.append(f"{f}: requires {word}, which is built later")
        for name in re.findall(r"^\s*(?:Local\s+)?Example\s+([\w']+)", t, re.M):
            if count[name] < 2:
                problems.append(f"{f}: Example {name} is used by no proof; put it in a file of _RocqExamples")
        if re.search(r"\bPrint Assumptions\b", t):
            problems.append(f"{f}: Print Assumptions belongs in Examples/Assumptions.v")
    for f, t in text.items():
        for word in re.findall(r"^\s*(?:Local\s+|Global\s+)?(Axioms?|Parameters?|Conjecture|Admitted)\b|\b(admit|Admitted)\b", t, re.M):
            problems.append(f"{f}: {word[0] or word[1]}")
    print("\n".join(problems) or f"{len(library)} library files, {len(derived)} derived files, {len(examples)} example files, 0 problems")
    return 1 if problems else 0

sys.exit(main())
