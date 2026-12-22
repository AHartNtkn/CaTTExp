#!/usr/bin/env python3
"""Check that every mention of a note in the repository points at a file.

    python3 tools/check_note_links.py          # report, exit 1 if anything is wrong
    python3 tools/check_note_links.py --fix    # rewrite the mentions of moved notes

What is checked, in every tracked text file:

* Markdown links `[..](path)` to local files, in Markdown files. The path has to
  exist relative to the file that contains the link.
* Mentions of a note by name (`foo.md`, `notes/foo.md`, `reviews/foo.md`, ...). The
  mention has to end the path of an existing file. A mention of an archived note
  has to say so (`archive/foo.md`). Researcher answers and the archive itself are
  kept as they were written, so this check skips them. A prompt may be called by its
  short name (`foo.md` for the filed `foo-prompt-2026-12-22.md`), and a name broken
  over two lines at a hyphen is not checked.
* Every live top-level note and every archived note has a line in its index
  (`notes/README.md`, `notes/archive/README.md`).

`--fix` handles a note that moved but kept its file name, and a prompt that was in
`outbox/<name>.md` and is now filed as `<name>-<date>.md`. It leaves everything else (a deleted or renamed note, a name shared by two files) to you.

Mentions that name something that is not in the repository on purpose are listed in
`tools/fixtures/note-links-ignore.txt`, one name per line, `#` for comments.
"""
import argparse
import collections
import os
import re
import subprocess
import sys

ROOT = subprocess.check_output(
    ["git", "-C", os.path.dirname(os.path.abspath(__file__)), "rev-parse", "--show-toplevel"],
    text=True).strip()
IGNORE = "tools/fixtures/note-links-ignore.txt"
TEXT = (".md", ".agda", ".py", ".rs", ".sh", ".ktt", ".v", ".ml", ".toml", ".txt", ".lean")
ARCHIVE = "notes/archive/"
# Kept verbatim: researcher answers name files of their own that we never had, and the
# archive is not maintained. Only the Markdown links are checked there.
VERBATIM = (ARCHIVE, "notes/conjectures/answered/")

LINK = re.compile(r"\]\(\s*<?([^)\s>#]+)(?:#[^)\s>]*)?>?\s*\)")
NAME = re.compile(r"(?<![\w./<>*{}…-])((?:\.{1,2}/)*(?:[\w.+-]+/)*[\w][\w.+-]*\.md)(?![\w*])")
WRAPPED = re.compile(r"-\n[ \t]*(?:--|#|//)?[ \t]*$")
PATHLIKE = re.compile(r"[\w./+-]*(?:\w\.\w+|\w/)")
URL = re.compile(r"https?://\S+")


def tracked():
    out = subprocess.check_output(
        ["git", "-C", ROOT, "ls-files", "-z", "--cached", "--others", "--exclude-standard"])
    return sorted({f for f in out.decode().split("\0") if f and os.path.exists(os.path.join(ROOT, f))})


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--fix", action="store_true", help="rewrite the mentions of moved notes")
    ap.add_argument("paths", nargs="*", help="only check files under these paths")
    args = ap.parse_args()

    files = tracked()
    dirs = {os.path.dirname(f) for f in files}
    dirs |= {d[:i] for d in dirs for i, c in enumerate(d) if c == "/"}
    exists = set(files) | dirs
    by_name = collections.defaultdict(list)
    for f in files:
        by_name[os.path.basename(f)].append(f)
    ignore = set()
    if os.path.exists(os.path.join(ROOT, IGNORE)):
        with open(os.path.join(ROOT, IGNORE), encoding="utf-8") as h:
            ignore = {l.split("#")[0].strip() for l in h} - {""}

    problems, fixed = [], 0
    filed = {re.sub(r"(-prompt)?-\d{4}-\d\d-\d\d(\.md)?$", "", os.path.basename(f)) for f in exists
             if "/answered/" in f}

    def moved(token):
        """The one file with this name, or None."""
        name = os.path.basename(token)
        hits = by_name.get(name, [])
        if not hits and "outbox/" in token:
            dated = re.compile(re.escape(name[:-3]) + r"(-prompt)?-\d{4}-\d\d-\d\d\.md")
            hits = [f for n, fs in by_name.items() if dated.fullmatch(n) for f in fs]
            hits = [f for f in hits if "/reviews/" not in f]
            hits += [f for f in by_name["prompt" + ".md"]
                     if re.fullmatch(re.escape(name[:-3]) + r"-\d{4}-\d\d-\d\d", f.split("/")[-2])]
        return hits[0] if len(hits) == 1 else None

    def spelled(token, target, here, link):
        """How `target` should be written in place of `token`."""
        rel = os.path.relpath(target, os.path.dirname(here) or ".")
        if link or token.startswith("."):
            return rel
        if here.startswith("notes/") and not token.startswith("notes/") and target.startswith("notes/"):
            return target[len("notes/"):]
        return target

    for here in files:
        if not here.endswith(TEXT) or here == IGNORE:
            continue
        if args.paths and not any(here == p or here.startswith(p.rstrip("/") + "/") for p in args.paths):
            continue
        try:
            with open(os.path.join(ROOT, here), encoding="utf-8", newline="") as h:
                text = h.read()
        except UnicodeDecodeError:
            continue
        urls = [m.span() for m in URL.finditer(text)]
        in_url = lambda i: any(a <= i < b for a, b in urls)
        base = os.path.dirname(here)
        edits, seen = [], set()

        def report(pos, token, why, link):
            nonlocal fixed
            target = moved(token)
            if args.fix and target:
                edits.append((pos, token, spelled(token, target, here, link)))
                fixed += 1
                return
            hint = f" (now {target})" if target else ""
            problems.append(f"{here}:{text.count(chr(10), 0, pos) + 1}: {token}: {why}{hint}")

        if here.endswith(".md"):
            for m in LINK.finditer(text):
                token = m.group(1)
                seen.add(m.start(1))
                if not PATHLIKE.fullmatch(token) or token in ignore:
                    continue
                if os.path.normpath(os.path.join(base, token)) not in exists:
                    report(m.start(1), token, "broken link", True)
        for m in () if here.startswith(VERBATIM) else NAME.finditer(text):
            token, pos = m.group(1), m.start(1)
            if pos in seen or in_url(pos) or WRAPPED.search(text, max(0, pos - 40), pos):
                continue
            if os.path.basename(token) in ignore or token in ignore:
                continue
            tail = os.path.normpath(token)
            while tail.startswith("../"):
                tail = tail[3:]
            hits = [f for f in by_name.get(os.path.basename(tail), [])
                    if f == tail or f.endswith("/" + tail)]
            if not hits and "/" not in token and token[:-3] in filed:
                continue
            if not hits:
                report(pos, token, "no such file", False)
            elif "archive/" not in token and all(f.startswith(ARCHIVE) for f in hits):
                report(pos, token, "archived note, write archive/", False)

        if edits:
            for pos, old, new in sorted(edits, reverse=True):
                assert text[pos:pos + len(old)] == old
                text = text[:pos] + new + text[pos + len(old):]
            with open(os.path.join(ROOT, here), "w", encoding="utf-8", newline="") as h:
                h.write(text)

    if not args.paths:
        for index, want in (
            ("notes/README.md", [f for f in files if re.fullmatch(r"notes/[^/]+\.md", f)]),
            (ARCHIVE + "README.md", [f for f in files if f.startswith(ARCHIVE)]),
        ):
            if index not in exists:
                problems.append(f"{index}: missing")
                continue
            with open(os.path.join(ROOT, index), encoding="utf-8") as h:
                listed = h.read()
            for f in want:
                rel = os.path.relpath(f, os.path.dirname(index))
                if f != index and f"({rel})" not in listed and f"`{rel}`" not in listed:
                    problems.append(f"{index}: no line for {rel}")

    if fixed:
        print(f"{fixed} mentions rewritten")
    for p in problems:
        print(p)
    print(f"{len(problems)} problems")
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main())
