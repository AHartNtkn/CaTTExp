# CaTTExp

- Start with `README.md`: what the repository is and where things are.
- `notes/open-issues.md` is the single list of open items, each with its owner. Update it when you find or close one.
- Before merging a change to any `.md` file, run both checks. Each has to report 0:

  ```sh
  python3 tools/check_links.py        # links, headings, formulas that Markdown reads as links
  python3 tools/check_note_links.py   # names of notes, and the indexes in notes/README.md
  ```
