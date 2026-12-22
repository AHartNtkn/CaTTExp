# CaTTExp

Design exploration toward a user-friendly proof assistant in the style of
CaTT, the type theory for globular weak ω-categories (Finster–Mimram). The
long-term aim is something like an internal language for the ω-category of
ω-categories, built from rules in the aesthetic of the published CaTT
variants.

Layout:

- `spec/`: the consolidated specification of the system as it currently stands, one file per chapter, with the kernel and the surface kept apart. It states only current answers and cites `notes/`.
- `notes/`: the live design notes, indexed by topic in `notes/README.md`, which also says when a note is archived. Notes we don't use are in `notes/archive/`. After moving or adding a note, run `python3 tools/check_note_links.py`.
- `notes/open-issues.md`: the single list of known open items, each with its owner and status. Threads update it whenever they find or close an item; closed rows move to `notes/closed-issues.md`.
- `tools/`: Python generators and probe scripts. The maintained toolkit is at the top level; one-off probes are grouped by topic in subdirectories (`tools/README.md`).
- `src/`: Agda formalization experiments.

## Building the Agda development

Requires Agda 2.6.4 or later (some modules use `opaque`; 2.7.0.1 is what the checks below were run on); there is no standard library dependency. There are three entry points, and `Everything.agda` imports all of them:

```
cd src
LC_ALL=C.UTF-8 agda +RTS -M6G -RTS Core.agda          # what spec/ cites, and its imports
LC_ALL=C.UTF-8 agda +RTS -M12G -RTS Checks.agda       # the spec-cited heavy example checks
LC_ALL=C.UTF-8 agda +RTS -M13G -RTS Everything.agda   # Core + Checks + Archive (the rest)
```

- `Core.agda` imports every module the spec cites as evidence for a current rule, and everything those import (cold on Agda 2.7.0.1: about 15 min, peak about 3.3 GB).
- `Checks.agda` holds the spec-cited example modules that only evaluate checks by `refl` and take over a minute each (`ConesExamples`, `Binder/BrepInitExamples`, `BrepInitCohComposite`, …); nothing in Core imports them.
- `Archive.agda` imports everything else: superseded prototypes, counterexamples, examples and probes that the spec does not cite.
- A new module goes into `Archive.agda` unless the spec cites it, in which case it goes into `Core.agda` (or `Checks.agda` if it is a slow example). `python3 tools/agda_split_check.py` lists spec-cited modules that Core and Checks miss, modules added to `Everything.agda` directly, and modules no entry point reaches.

**Before merging an Agda change:**
- Type-check every module that depends on the changed ones, whether Core, Checks or only Archive reaches it: `python3 tools/agda_dependents.py --base origin/main`, or name the changed modules explicitly (`python3 tools/agda_dependents.py CaTTExp.Binder.Sub`). It finds the dependents directly from the imports in `src/`, and checks the maximal ones, which covers every dependent. `--list` shows the list without running Agda. A Core-only check is not enough: a module reached only from `Archive.agda` can break, and on 2026-12-22 one did.
- Get an independent honesty review: no hidden postulates, no cheats, and no statements weaker than claimed.

The full check needs a larger heap than Agda's default (it runs out at 3.5 GB). Measured cold on Agda 2.7.0.1 on 2026-12-16: Core about 15 min, Checks about 23 min (peak about 12.7 GB), and the rest of `Everything.agda` about 2 h 25 min, so about 3 h in all.

`src/CaTTExp/` contains core CaTT (syntax, typing, pasting contexts, a
certified checker), worked examples, and exploratory sketches under
`Sketch/`. Design findings from the sketches are in `notes/`.
