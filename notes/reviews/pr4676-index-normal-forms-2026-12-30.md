# Review of PR 4676: indexes in normal form on the strict surface

*2026-12-30, thread "Review the checker's new features". Head 01c89fff8. Independent reading of `checker/src/indexnf.rs`, and in `elab.rs` of `let_at`, `param_ty`, `coerce_args`, `index_entry_ty`, `body_at_interface`, the change in matching and the `Pb`/`pull` hooks, plus the hook in `insert.rs::coerce` and vignettes 215 and 244. Answers the author's three questions and the coordinator's.*

**Verdict: it holds.** The strict surface still elaborates to ordinary kernel terms. No bracketing equality reaches the kernel's own check.

## The kernel sees only ordinary terms

`check.rs` gains one field, `idx: IndexState`. It is read only from `elab.rs` and `indexnf.rs`. Nothing in `infer`, `check_sub`, type comparison or `check_head` consults it, so the kernel still compares terms literally.

What the PR changes is which kernel term the elaborator writes:
- **The normal-form signature.** For an index the user writes bracketed one way, the elaborator writes the signature in normal form (Lemma N's L). That is one kernel term for both ways of writing it.
- **A real map between two objects** (`obj_map`, `move_objects`) when two signatures stay distinct. The map is the lift of one universal structure, with each entry moved by `coerce`. It is inferred again and compared with the expected map type.

Every result passes through `infer`. The Rocq check confirms the outcome is an ordinary term: on 215 and 244, 152 items are accepted by both, 7 refused by both, and there is no difference.

## 1. Are two objects ever merged or connected when their signatures are not ≈?

**By design, no.** `obj_map_in` asks for the same kind of signature (first or last), the same number of entries, carriers at the same places, and no parts over ⋆. Each entry of one signature is then moved to the type of the other by `coerce`. On the strict surface that only closes a gap between ≈ types (the gate). A cell that is not a coherence the surface reads as identity is refused, and a braiding is refused by `gap_one_choice` (see the review of PR 4633). The match rule now also accepts p₂ against a when `obj_map(a, p₂)` exists, but only on the surface, and only when p₂ has no unsolved metavariables. The argument is then moved by `coerce_args`.

**Probes** (`zz-p76`, removed afterwards), run with and without the pragma:

| Probe | Surface | No pragma |
|---|---|---|
| R1, a rebracketed index Pb(p, (f;g);q) for Pb(p, f;(g;q)) | accepted | refused |
| R6, an identity dropped from the index | accepted | refused |
| R2, Pb(p, g) for Pb(p, f) with a given c : f ≡ g (not ≈) | refused | refused |
| R3, another map | refused | refused |
| R4, swapped legs | refused | refused |
| R5, entries in another order | refused | refused |
| R7, an index that differs by an interchange | refused | refused |
| R8, a first structure whose ≡ entry is rebracketed | refused (withdrawn, see Correction) | refused |

Nothing was connected that is not ≈.

## 2. Can elaborating a let again at its arguments give a statement the user did not mean?

`let_at` substitutes and renormalises as before. Only if the result is not in normal form (`idx_clean`) does it elaborate the let's own source again, at the arguments (`in_let`). It uses the let's declared type at those arguments as the goal and closes the remaining gap to it with `close_gap`. `param_ty` does the same for parameter types.

So the statement of the instance is the let's declared statement at the arguments, written with the indexes in normal form. That is ≈ to the substituted statement, which is what the user wrote. Fills inside the re-elaborated body go through the same gated gap machinery, so they cannot pick a choice.

Opaque names keep their fixed type: `coerce_args` moves the arguments to it with `obj_map`. `body_at_interface` coerces an opaque body to the unfolded interface, and the existing check that the unfolding equals the interface the body was checked at is unchanged after it.

## 3. Does a file without `-- kcheck: surface` behave differently?

Every new path is behind `ck.surface`:
- the `Pb` and `pull` hooks;
- `index_entry_ty` in signatures;
- the first loop of `coerce_args`;
- `param_ty` and `let_at`, which return the plain substitution otherwise;
- `move_objects` in `insert.rs::coerce` and in `close_gap`;
- the new match clause;
- `body_at_interface`.

Without the pragma, `coerce_args` is the old loop, since `param_ty` returns `subst_ty`. The one ungated change is that `fold` no longer records a name whose value is one of its arguments. That only affects printing, as the author says.

Checked: the four vignettes with the pragma were run on this head and on its base 133ac536e. Only 215 (the former LIMIT item, now accepted) and 244 (new) differ. I did not run the whole corpus, because the paths are gated.

## Minor

- m1: withdrawn (see Correction).
- m2: `obj_map` caches failures as `None` per (x, y). That is fine within a file, since signatures are terms, but a comment would help a reader.

## Runs

- **Native:** 244 (69 items) and 215 (50), 0 failed.
- **Rocq:** 215 and 244 together, 152 accepted by both and 7 refused by both.

## Correction (2026-12-30, later)

m1 is withdrawn. I deleted the R8 probe file before keeping its text, and could not reproduce the refusal. Nine new probes of a first signature with a rebracketed ≡ entry were all accepted on this head: maps into and out of First, d on either side, a dropped identity, a → entry, two legs, a dimension-2 entry with a whisker split, and use inside a composite. The original R8 was most likely malformed and refused as a plain type mismatch. The verdict is unchanged.
