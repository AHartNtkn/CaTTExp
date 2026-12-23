#!/usr/bin/env python3
"""Check every link in the repository's Markdown files, and that no text file has a
conflict marker. Run it before merging.

    python3 tools/check_links.py [path ...]     # exit 1 if anything is found

It reads links as GitHub does: inline links and images, reference-style links and
`<...>`, but nothing inside code. A link is broken if

* its file is not in the repository,
* its `#anchor` is no heading (or `id`) of the target file, or
* it is a permalink to this repository, in any text file, at a commit that is in
  this clone, and the commit does not have that file. (Other commits are skipped.)

Links to other sites are not tested, since that needs the network.

A conflict marker is a line that git writes into a file it could not merge: seven of
`<`, `|` or `>` at the start, then a space or nothing, or a line of exactly seven `=`.
Every text file is checked, and code blocks too.

A formula such as [f](x) in plain text is a link in Markdown, and the "file" x does
not exist. Three ways to write it, all of which show the formula as it is:

    \\[f](x)            in prose, when it is not in backticks
    $`[f](x)`$         in place of $[f](x)$
    ```math            in place of \\[ ... \\] or $$ ... $$
"""
import os
import re
import subprocess
import sys
import urllib.parse

ROOT = subprocess.check_output(
    ["git", "-C", os.path.dirname(os.path.abspath(__file__)), "rev-parse", "--show-toplevel"],
    text=True).strip()
FENCE = re.compile(r"^(?:[ \t]|>|[-*+][ \t]|\d+[.)][ \t])*(`{3,}|~{3,})(.*)$")
ITEM = re.compile(r"^ {0,3}(?:[-*+]|\d+[.)])(?:[ \t]|$)")
HEADING = re.compile(r"^ {0,3}#{1,6}[ \t]+(.*?)(?:[ \t]+#+)?[ \t]*$")
DEFINITION = re.compile(r"^ {0,3}\[([^\]]+)\]:[ \t]*<?([^\s>]+)>?[ \t]*(?:\"[^\"\n]*\"|'[^'\n]*'|\([^()\n]*\))?[ \t]*$", re.M)
SCHEME = re.compile(r"[A-Za-z][A-Za-z0-9+.-]+:")
EXTERNAL = re.compile(r"(?:https?|mailto|ftp|doi|arxiv):", re.I)
MARKER = re.compile(r"^(?:([<|>])\1{6}(?: .*)?|={7})$", re.M)
OWN = re.compile(r"https://github\.com/ahartntkn/cattexp/(?:blob|tree)/([0-9a-f]{7,40})/([^\s#)>\"`?]+)", re.I)


def git(*args, **kw):
    return subprocess.run(["git", "-C", ROOT, *args], capture_output=True, **kw)


def blank(s):
    return re.sub(r"[^\n]", " ", s)


def without_code(text):
    """The text with fenced code, code spans and comments blanked, positions kept."""
    lines, fence = text.split("\n"), None
    in_list, before = False, "blank"      # for indented code: 4 spaces, after a blank line, in no list
    for i, line in enumerate(lines):
        if not fence and line.strip():
            if ITEM.match(line):
                in_list = True
            elif before == "blank" and line[0] not in " \t":
                in_list = False
            if re.match(r"(?: {4}|\t)", line) and before != "text" and not in_list:
                lines[i], before = blank(line), "code"
                continue
        if line.strip():
            before = "text"
        elif before == "text":
            before = "blank"
        m = FENCE.match(line)
        if fence:
            if m and m[1].startswith(fence) and not m[2].strip():
                fence = None
            lines[i] = blank(line)
        elif m and not (m[1][0] == "`" and "`" in m[2]):
            fence, lines[i] = m[1], blank(line)
    text = "\n".join(lines)
    text = re.sub(r"<!--.*?-->", lambda m: blank(m[0]), text, flags=re.S)
    out, i = [], 0
    # a code span ends at the next run of as many backticks, within the paragraph
    for m in re.finditer(r"(?<!`)(?<!\\)(`+)(?!`)", text):
        if m.start() < i:
            continue
        para = re.compile(r"\n[ \t]*\n").search(text, m.end())
        end = re.compile(r"(?<!`)" + m[1] + r"(?!`)").search(text, m.end(), para.start() if para else len(text))
        if end:
            out += [text[i:m.start()], blank(text[m.start():end.end()])]
            i = end.end()
    return "".join(out) + text[i:]


def closing(text, i, open_, close):
    """The position of the bracket that closes the one at i, in the paragraph."""
    depth = 0
    while i < len(text):
        c = text[i]
        if c == "\\":
            i += 1
        elif c == open_:
            depth += 1
        elif c == close:
            depth -= 1
            if depth == 0:
                return i
        elif c == "\n" and re.match(r"\n[ \t]*(\n|$)", text[i:i + 80]):
            return -1
        i += 1
    return -1


def links(text):
    """(position, target) of every link."""
    code = without_code(text)
    refs = {re.sub(r"\s+", " ", m[1]).lower(): m[2] for m in DEFINITION.finditer(code)}
    for m in re.finditer(r"(?<!\\)\[", code):
        end = closing(code, m.start(), "[", "]")
        if end < 0:
            continue
        after = code[end + 1:end + 2]
        if after == "(":
            stop = closing(code, end + 1, "(", ")")
            inner = re.fullmatch(r"\s*(?:<([^<>\n]*)>|(\S*))(?:\s+(?:\"[^\"]*\"|'[^']*'|\([^()]*\)))?\s*",
                                 code[end + 2:stop]) if stop > 0 else None
            if inner:
                yield m.start(), inner[1] if inner[1] is not None else inner[2]
                continue
        label = code[m.start() + 1:end]
        if after == "[":
            stop = closing(code, end + 1, "[", "]")
            label = code[end + 2:stop] or label
        label = re.sub(r"\s+", " ", label).lower()
        if label in refs and code[end + 1:end + 2] != ":":
            yield m.start(), refs[label]
    for m in re.finditer(r"<([A-Za-z][A-Za-z0-9+.-]{1,31}:[^\s<>]*)>", code):
        yield m.start(), m[1]


def anchors(text):
    code, seen, out = without_code(text).split("\n"), {}, set()
    for blanked, line in zip(code, text.split("\n")):
        m = HEADING.match(line) if HEADING.match(blanked) else None
        if m:
            s = re.sub(r"!?\[([^\]]*)\]\([^)]*\)", r"\1", m[1]).replace("`", "").replace("*", "")
            s = re.sub(r"[^\w\- ]", "", s.strip().lower()).replace(" ", "-")
            n = seen.get(s, 0)
            seen[s] = n + 1
            out.add(f"{s}-{n}" if n else s)
    return out | set(re.findall(r"\b(?:id|name)=[\"']([^\"']+)", text))


def main(paths):
    listed = git("ls-files", "-z", "--cached", "--others", "--exclude-standard").stdout.decode().split("\0")
    files = sorted({f for f in listed if f and os.path.isfile(os.path.join(ROOT, f))})
    exists = set(files) | {"."}
    for f in files:
        while f := os.path.dirname(f):
            exists.add(f)
    texts, heads, own, found, markers = {}, {}, [], [], []

    def read(f):
        if f not in texts:
            with open(os.path.join(ROOT, f), "rb") as h:
                raw = h.read()
            texts[f] = "" if b"\0" in raw else raw.decode("utf-8", "replace").replace("\r\n", "\n")
        return texts[f]

    def why(here, target):
        if EXTERNAL.match(target):
            return None
        if SCHEME.match(target):
            return "no such address"
        path, _, frag = urllib.parse.unquote(target).partition("#")
        path = path.partition("?")[0]
        base = "" if path.startswith("/") else os.path.dirname(here)
        file = os.path.normpath(os.path.join(base, path.lstrip("/"))) if path else here
        if file not in exists:
            return "no such file"
        if frag and file.endswith(".md"):
            if file not in heads:
                heads[file] = anchors(read(file))
            if frag.lower() not in heads[file] and not re.fullmatch(r"L\d+(-L\d+)?", frag):
                return "no such heading"
        return None

    for here in files:
        if paths and not any(here == p or here.startswith(p.rstrip("/") + "/") for p in paths):
            continue
        text = read(here)
        def line(i, text=text):
            return text.count("\n", 0, i) + 1

        if here.endswith(".md"):
            found += [(here, line(i), t, w) for i, t in links(text) if (w := why(here, t))]
        markers += [f"{here}:{line(m.start())}: conflict marker: {m[0]}" for m in MARKER.finditer(text)]
        own += [(here, line(m.start()), m[0], m[1], urllib.parse.unquote(m[2]).rstrip(".,;"))
                for m in OWN.finditer(text)]
    # one git process answers for all permalinks: does the commit exist, does it have the file
    asked = "".join(f"{sha}^{{commit}}\n{sha}:{path}\n" for *_, sha, path in own)
    answers = [not a.endswith(" missing") for a in
               git("cat-file", "--batch-check", input=asked.encode()).stdout.decode().splitlines()]
    found += [(here, n, url, "that commit does not have the file")
              for (here, n, url, *_), commit, file in zip(own, answers[::2], answers[1::2]) if commit and not file]
    found = [f"{here}:{n}: {target}: {reason}" for here, n, target, reason in sorted(found)]
    print(*markers, *found, f"{len(markers)} conflict markers", f"{len(found)} broken links", sep="\n")
    return 1 if markers or found else 0


if __name__ == "__main__":
    if set(sys.argv[1:]) & {"-h", "--help"}:
        print(__doc__)
        sys.exit(0)
    sys.exit(main([os.path.relpath(os.path.abspath(p), ROOT) for p in sys.argv[1:]]))
