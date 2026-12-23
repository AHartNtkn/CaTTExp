#!/usr/bin/env python3
"""Check notes/derived-rules.toml: what the proof of each derived rule uses.

The file has one entry for each derived rule or lemma, with everything its proof
uses. An entry with `removes = "R"` is a proposal: R is still a rule of
spec/kernel-summary.md, and the entry says how it would be derived. The script
fails if
  1. a proof uses a name that is neither a rule of the sheet (sections 1-10), nor
     listed under `text` in the file, nor an entry;
  2. an entry is named like a rule that is still on the sheet, or a proposal
     removes a rule that is no longer there;
  3. the entries, with what the statements of the rules read, have a cycle;
  4. one proposal alone would make a cycle, and the entry does not say so in
     `circular`, or it says so and there is none;
  5. a `plan` (proposals to be adopted together) has a cycle, or one of its
     entries uses a rule that the plan removes without a derivation;
  6. a quoted text is no longer in the file it is quoted from;
  7. a derived rule in section 11 of the sheet has no entry.
It then lists the pairs of proposals that cannot be adopted together.

It cannot tell whether a list of uses is complete. That is for the reader of the
proof: enter what the proof uses, not what its summary says.

    python3 tools/check_derived_rules.py              check
    python3 tools/check_derived_rules.py --uses NAME  everything NAME rests on
    python3 tools/check_derived_rules.py --used-by NAME
    python3 tools/check_derived_rules.py --without-marks   the same derived rules
        in the proposed kernel of notes/kernel-without-marks.md, with the statuses
        and replacements of notes/derived-rules-without-marks.toml
Exit status 1 if anything fails.
"""
import itertools
import pathlib
import sys
import tomllib

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from check_rule_conditions import ROOT, SHEET, Files, rules  # noqa: E402

LIST = ROOT / "notes" / "derived-rules.toml"
WITHOUT_MARKS = ROOT / "notes" / "derived-rules-without-marks.toml"
PROPOSED_KERNEL = "notes/kernel-without-marks.md"
DERIVED_SECTION = "\n## 11."


def find_cycle(graph):
    """A cycle of `graph` (name -> names it uses) as a list, or None."""
    done, path = set(), []

    def visit(name):
        if name in path:
            return path[path.index(name):] + [name]
        if name in done:
            return None
        path.append(name)
        for used in graph.get(name, ()):
            cycle = visit(used)
            if cycle:
                return cycle
        path.pop()
        done.add(name)
        return None

    for name in graph:
        cycle = visit(name)
        if cycle:
            return cycle
    return None


def build_graph(entries, statements, adopted=()):
    """The uses of every derived entry, and of the adopted proposals.

    A rule that a proposal removes rests on the proposal instead."""
    graph = {rule: list(used) for rule, used in statements.items()}
    for entry in entries:
        if "removes" not in entry or entry["name"] in adopted:
            graph[entry["name"]] = list(entry["uses"])
        if entry["name"] in adopted:
            graph.setdefault(entry["removes"], []).append(entry["name"])
    return graph


def reach(graph, start):
    seen, stack = set(), [start]
    while stack:
        for used in graph.get(stack.pop(), ()):
            if used not in seen:
                seen.add(used)
                stack.append(used)
    return seen


def check(table, sheet, files):
    """Return (failures, remarks)."""
    kernel_text, derived_text = sheet.split(DERIVED_SECTION, 1)
    kernel, listed = set(rules(kernel_text)), set(rules(derived_text))
    entries, failures = table["rule"], []
    names = [entry["name"] for entry in entries]
    known = kernel | set(table["text"]) | set(names)
    statements = table.get("statements", {})

    def quote(owner, file, text):
        if not files.quoted_lines(file, text):
            failures.append(f"{owner}: not found in {file}: {text!r}")

    for name, text in table["text"].items():
        quote(f"text {name}", SHEET, text)
    failures += [f"{name}: two entries" for name in sorted(set(names)) if names.count(name) > 1]
    failures += [f"{name}: a derived rule of the sheet without an entry" for name in sorted(listed - set(names))]
    failures += [f"{name}: derived here, but still a rule of the sheet" for name in sorted(kernel & set(names))]
    for rule, used in statements.items():
        failures += [f"statement of {rule}: {name} is not known" for name in [rule, *used] if name not in known]
    for entry in entries:
        name, new = entry["name"], entry.get("adds", [])
        if entry.get("removes", next(iter(kernel))) not in kernel:
            failures.append(f"{name}: {entry['removes']} is no longer a rule. Make this entry a derived one, "
                            f"or delete it, and check who uses {entry['removes']}")
        for used, text in entry["uses"].items():
            if used not in known and used not in new:
                failures.append(f"{name}: uses {used}, which is neither a rule of the sheet nor derived")
            if isinstance(text, dict):
                quote(name, text["in"], text["quote"])
            elif not text.startswith("implicit: "):
                quote(name, entry["proof"], text)

    cycle = find_cycle(build_graph(entries, statements))
    if cycle:
        return failures + ["cycle: " + " -> ".join(cycle)], []
    proposals = [entry for entry in entries if "removes" in entry]
    alone = []
    for entry in proposals:
        cycle = find_cycle(build_graph(entries, statements, [entry["name"]]))
        if cycle and "circular" not in entry:
            failures.append(f"proposal {entry['name']}: cycle: " + " -> ".join(cycle))
        elif not cycle and "circular" in entry:
            failures.append(f"proposal {entry['name']}: no cycle any more, but `circular` is set")
        if not cycle:
            alone.append(entry)
    remarks = []
    for one, two in itertools.combinations(alone, 2):
        pair = [one["name"], two["name"]]
        cycle = find_cycle(build_graph(entries, statements, pair))
        if cycle and one["removes"] != two["removes"]:
            remarks.append(f"not both: {pair[0]} and {pair[1]}: " + " -> ".join(cycle))
    for plan in table.get("plan", []):
        chosen = [entry for entry in entries if entry["name"] in plan["adopt"]]
        if len(chosen) != len(plan["adopt"]) or any("removes" not in entry for entry in chosen):
            failures.append(f"plan {plan['name']}: `adopt` names something that is not a proposal")
        graph = build_graph(entries, statements, plan["adopt"])
        cycle = find_cycle(graph)
        if cycle:
            failures.append(f"plan {plan['name']}: cycle: " + " -> ".join(cycle))
        for dropped in plan.get("drop", []):
            graph.pop(dropped, None)
            users = sorted(name for name, used in graph.items() if dropped in used)
            if users:
                failures.append(f"plan {plan['name']}: {dropped} is dropped, but used by " + ", ".join(users))
    return failures, remarks


def check_without_marks(table, new, sheet, files):
    """The failures of the derived rules in the kernel without marks."""
    kernel = set(rules(sheet.split(DERIVED_SECTION, 1)[0]))
    entries = {entry["name"]: entry for entry in table["rule"] if "removes" not in entry}
    restated = {entry["name"]: entry for entry in new["restate"]}
    gone = [entry["name"] for entry in new["gone"]]
    lemmas, replace = {entry["name"]: entry for entry in new["lemma"]}, new["replace"]
    primitive = [*new["kept"], *new["new"]]
    statuses = [*new["same"], *restated, *gone]

    failures = [f"{name}: no status" for name in entries if name not in statuses]
    failures += [f"{name}: a status, but no derived entry" for name in statuses if name not in entries]
    failures += [f"{name}: two statuses" for name in sorted(set(statuses)) if statuses.count(name) > 1]
    failures += [f"{name}: derived now, and a rule again without marks" for name in primitive if name in entries]
    failures += [f"{name}: kept, but not a rule of the sheet" for name in new["kept"] if name not in kernel]
    for name, text in new["new"].items():
        file, text = (text["in"], text["quote"]) if isinstance(text, dict) else (PROPOSED_KERNEL, text)
        if not files.quoted_lines(file, text):
            failures.append(f"{name}: not found in {file}: {text!r}")
    for entry in [*new["lemma"], *new["restate"], *new["gone"]]:
        if not files.quoted_lines(entry["proof"], entry["states"]):
            failures.append(f"{entry['name']}: not found in {entry['proof']}: {entry['states']!r}")

    def translate(used):
        return [name for old in used for name in replace.get(old, [old])]

    graph = {name: entry["uses"] for name, entry in lemmas.items()}
    for rule, used in table.get("statements", {}).items():
        if rule in new["kept"]:
            graph[rule] = translate(used)
    for name in entries:
        if name in gone:
            continue
        change = restated.get(name, {})
        failures += [f"{name}: drops {used}, which it does not use"
                     for used in change.get("drop", []) if used not in entries[name]["uses"]]
        graph[name] = translate(used for used in entries[name]["uses"] if used not in change.get("drop", []))
        graph[name] += change.get("add", [])
    for name, used in graph.items():
        failures += [f"{name}: uses {other}, which is neither a rule without marks nor derived"
                     for other in used if other not in graph and other not in primitive]
    cycle = find_cycle(graph)
    if cycle:
        failures.append("cycle: " + " -> ".join(cycle))
    return failures


def main(args):
    table = tomllib.loads(LIST.read_text(encoding="utf-8"))
    if args == ["--without-marks"]:
        new = tomllib.loads(WITHOUT_MARKS.read_text(encoding="utf-8"))
        failures = check_without_marks(table, new, (ROOT / SHEET).read_text(encoding="utf-8"), Files(ROOT))
        print("\n".join(failures + [f"{len(new['same'])} the same, {len(new['restate'])} restated, "
                                    f"{len(new['gone'])} gone, {len(failures)} problems"]))
        return 1 if failures else 0
    if args:
        if len(args) != 2 or args[0] not in ("--uses", "--used-by"):
            sys.exit(__doc__)
        graph = build_graph(table["rule"], table.get("statements", {}))
        if args[0] == "--uses":
            print("\n".join(sorted(reach(graph, args[1]))))
        else:
            print("\n".join(sorted(name for name in graph if args[1] in reach(graph, name))))
        return 0
    sheet = (ROOT / SHEET).read_text(encoding="utf-8")
    failures, remarks = check(table, sheet, Files(ROOT))
    count = sum("removes" in entry for entry in table["rule"])
    print("\n".join(failures + remarks + [f"{len(table['rule']) - count} derived, {count} proposed, "
                                          f"{len(failures)} problems"]))
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
