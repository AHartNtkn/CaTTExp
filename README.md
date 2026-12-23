# CaTTExp

Design exploration toward a user-friendly proof assistant in the style of
CaTT, the type theory for globular weak ω-categories (Finster–Mimram). The
long-term aim is something like an internal language for the ω-category of
ω-categories, built from rules in the aesthetic of the published CaTT
variants.

Layout:

- `spec/`: the consolidated specification of the system as it currently stands, one file per chapter, with the kernel and the surface kept apart. It states only current answers and cites `notes/`.
- `notes/`: the live design notes, indexed by topic in `notes/README.md`, which also says when a note is archived. Notes we don't use are in `notes/archive/`. After moving or adding a note, run `python3 tools/check_note_links.py`.

**Before merging a change to any `.md` file,** run `python3 tools/check_links.py`. It takes a few seconds and has to report 0 conflict markers and 0 broken links. A formula such as `[f](x)` in plain text is a link in Markdown: put it in backticks, or write `\[f](x)`, or ``$`[f](x)`$`` in math.

- `notes/open-issues.md`: the single list of known open items, each with its owner and status. Threads update it whenever they find or close an item; closed rows move to `notes/closed-issues.md`.
- `tools/`: Python generators and probe scripts. The maintained toolkit is at the top level; one-off probes are grouped by topic in subdirectories (`tools/README.md`).
- `rocq/`: the formalization, in Rocq (`rocq/README.md`). All new formal work goes here.
- `archive/agda/`: the earlier Agda development, kept as a record (`archive/agda/README.md`).
