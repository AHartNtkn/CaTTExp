#!/usr/bin/env python3
"""Check notes/rule-conditions.toml: every rule of the kernel sheet against its proof.

For each rule the file names the proof and lists the proof's conditions one by
one, each with the words of the sheet that state it. This script checks that
  1. every rule of spec/kernel-summary.md has an entry, and no entry is stale;
  2. every quoted text is still in the file it is quoted from;
  3. the rule and the quoted lines have not changed since a reader last compared
     them (the entry's `read` value);
  4. notes/kernel-coverage.md records no fix as still "to apply".

After reading a changed rule against its proof and correcting its entry:
    python3 tools/check_rule_conditions.py --accept NAME [NAME ...]
To check the conditions of a proposed set of rules, which is not on the sheet
(only point 2 is checked; the file names the text of the rules in `rules`):
    python3 tools/check_rule_conditions.py --proposal FILE
It cannot tell whether a list of conditions is complete. That is for the reader.
Exit status 1 if anything fails.
"""
import hashlib
import pathlib
import re
import sys
import tomllib

ROOT = pathlib.Path(__file__).resolve().parent.parent
SHEET = "spec/kernel-summary.md"
LIST = ROOT / "notes" / "rule-conditions.toml"
COVERAGE = "notes/kernel-coverage.md"
RULE = re.compile(r"^\s*\(([^()\s]+)\)(?=\s+\S)")
RULE_AT_END = re.compile(r"\s\(([^()\s]+)\)\s*$")
FENCE = re.compile(r"```(.*?)```", re.S)


def flat(text):
    return " ".join(text.split())


class Files:
    def __init__(self, root):
        self.root, self.lines = root, {}

    def quoted_lines(self, name, quote):
        """The lines of file `name` that contain `quote`, up to white space."""
        if name not in self.lines:
            path = self.root / name
            text = path.read_text(encoding="utf-8") if path.is_file() else ""
            self.lines[name] = [flat(line) for line in text.splitlines()]
        return [line for line in self.lines[name] if flat(quote) in line]


def rules(sheet):
    """Rule name -> its statement, from the fenced blocks of the sheet."""
    found = {}
    for block in FENCE.findall(sheet):
        name = None
        for line in block.splitlines():
            at_end = RULE_AT_END.search(line) if "───" in line else None
            if at_end:
                found[at_end.group(1)] = flat(block)
                break
            match = RULE.match(line)
            if match:
                name = match.group(1)
                found[name] = ""
            if name:
                found[name] = flat(found[name] + " " + line)
    return found


def check_entry(entry, statement, files, sheet=SHEET):
    """Return (problems, fingerprint) for one entry."""
    problems, seen = [], [statement]

    def quote(file, text, what):
        hits = files.quoted_lines(file, text)
        if not hits:
            problems.append(f"{what} not found in {file}: {text!r}")
        seen.extend(sorted(set(hits)))

    proof = entry.get("proof", "")
    quote(proof, entry.get("proves", "\0"), "the proof's statement")
    for text in entry.get("where", []):
        quote(sheet, text, "the rule's text")
    if not statement and not entry.get("where"):
        problems.append("not a rule of the sheet, and no `where` says which text it is about")
    conditions = entry.get("conditions", [])
    if not conditions and not entry.get("none"):
        problems.append("no conditions, and no `none` that says why")
    for condition in conditions:
        if "proof" not in condition:
            problems.append(f"a condition without `proof`: {condition}")
            continue
        quote(condition.get("in", proof), condition["proof"], "a condition of the proof")
        if "rule" in condition:
            quote(condition.get("at", sheet), condition["rule"], "a condition of the rule")
        elif not condition.get("omitted"):
            problems.append(f"the rule does not state {condition['proof']!r}, and no `omitted` says why")
    return problems, hashlib.sha256("\n".join(seen).encode()).hexdigest()[:12]


def accept(text, name, fingerprint):
    """Set `read` in the entry `name`."""
    pattern = re.compile(r'(\[\[rule\]\]\nname = "' + re.escape(name) + r'"\n)(?:read = "[^"]*"\n)?')
    text, count = pattern.subn(lambda m: m.group(1) + f'read = "{fingerprint}"\n', text)
    if count != 1:
        sys.exit(f"cannot find one entry for {name}")
    return text


def check_proposal(path):
    """Check the quotes of a list of conditions for rules that are not on the sheet."""
    proposal, files = tomllib.loads((ROOT / path).read_text(encoding="utf-8")), Files(ROOT)
    failures = [f"{entry['name']}: {problem}" for entry in proposal["rule"]
                for problem in check_entry(entry, "", files, proposal["rules"])[0]]
    print("\n".join(failures + [f"{len(proposal['rule'])} entries, {len(failures)} problems"]))
    return 1 if failures else 0


def main(args):
    if len(args) == 2 and args[0] == "--proposal":
        return check_proposal(args[1])
    accepted = set()
    if args:
        if args[0] != "--accept" or len(args) < 2:
            sys.exit(__doc__)
        accepted = set(args[1:])
    files = Files(ROOT)
    statements = rules((ROOT / SHEET).read_text(encoding="utf-8"))
    text = LIST.read_text(encoding="utf-8")
    entries = tomllib.loads(text)["rule"]
    names = [entry["name"] for entry in entries]
    failures = [f"{n}: two entries" for n in sorted({n for n in names if names.count(n) > 1})]
    failures += [f"{n}: a rule of the sheet without an entry" for n in statements if n not in names]
    failures += [f"{n}: no such entry" for n in accepted if n not in names]
    for entry in entries:
        name = entry["name"]
        problems, fingerprint = check_entry(entry, statements.get(name, ""), files)
        if name in accepted and not problems:
            text = accept(text, name, fingerprint)
        elif not problems and entry.get("read") != fingerprint:
            problems = ["the rule or its proof has changed since it was last compared: read both, "
                        f"correct the entry, then run --accept {name!r}"]
        failures += [f"{name}: {problem}" for problem in problems]
    for number, line in enumerate((ROOT / COVERAGE).read_text(encoding="utf-8").splitlines(), 1):
        if re.search(r"\bto apply\b", line, re.I):
            failures.append(f"{COVERAGE}:{number}: a fix is recorded as still to apply")
    if accepted:
        LIST.write_text(text, encoding="utf-8")
    print("\n".join(failures + [f"{len(statements)} rules on the sheet, {len(entries)} entries, {len(failures)} problems"]))
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
