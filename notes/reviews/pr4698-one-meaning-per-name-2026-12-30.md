# Review of PR 4698: a name has one meaning (S199)

*2026-12-30, thread "Review the checker's new features". First read at head 9340da46b, then again at f43554031 after the fixes. I read `define`, `same_def`, `run_own`, `import_core`, `lemmas`, `register_prim`, `opaque_one` and `sweep_item` in `elab.rs`.*

**Verdict: it holds at f43554031.** The first reading found two ways a name could still change its meaning. The author fixed both, and the new head's tests cover them. The renaming of 883 entries in 126 vignettes changes no verdict and no statement's size.

## Findings at the first head, both fixed

- **F1 (fixed).** `same_def` compared the parameters and the body, but not the entry names of a signature body (`Def::Let::names`). So these two definitions counted as "the same":
  ```
  let F (A B : *) : * := Last{ (X : *) (a : X -> A) (b : X -> B) }
  let F (A B : *) : * := Last{ (X : *) (b : X -> A) (a : X -> B) }
  ```
  The second replaced the first, and `ups(F(A, B); a)` then meant the leg to B. Now the second is refused. `ups(S(A); a)` keeps its meaning, and the swapped check is refused as a type mismatch.
- **F2 (fixed).** A `con K` refused because `K_beta` was taken still left `K` defined, and a later check using `K(c)` was accepted. Now both names are checked before either is registered. `K` is unknown after the refused `con`, and a later `let K` is accepted.

## Paths tried that held

All of these are refused with a message that names the file:
- a second, different `let`, `coh` or `con` in the same file;
- a `coh` followed by a `let` of the same name;
- a definition in an imported file followed by another meaning here, in both orders;
- an opaque block's name defined again outside it;
- a name from a section defined again at the top level;
- `import "core"` after the user gave a core name another meaning (the PR's tests).

An identical `let` or `coh` repeated is accepted, which is the intent. Repeating an identical `con` is refused, because each `con` makes new primitives, and the code now says why.

The paths that still write `defs` directly are intended. `opaque_one` replaces a transparent let by its stub under the same name, as an opaque block means to. `sweep_item` restores what it removed.

## Did the renaming change what a statement says?

I ran every vignette the PR touches (128 files, including imports) on the base 64ba53b9c and on the head, each from its own tree. Then I compared each output's items in order: file, status, and the term's dag size, tree size and heads.

**217,652 items, 0 differences.** Names do not enter kernel terms, so equal sizes in the same order for every item, imports included, is strong evidence that each renamed use resolves to the definition that was in force before. It is not a proof that the terms are equal. A Rocq export comparison, which the author is running, would close that.

## Minor

- m1: the message for a repeated identical `con` could say "a con makes new primitives each time" at the user's line. The comment in the code says it, the message doesn't.
