# Check of PR 4554: entry names from the expression as written (S181)

Reviewer: "Review the checker's new features", 2026-12-30. PR 4554 (`c1cf47b18`) changes how every name lookup gets its names.
- `entry_names` gives the names that an expression gives: a literal, a µ, a Lim, a let through other lets and through its parameters (`EntryNames::Of`), `Pb`, `Interval`.
- `sig_named` pairs that list with the signature, and `entry_place`, `under_first`, `cone_entry`, `El`, betaC, `match` and the lim entries all use it.
- With no names in the expression, a name is taken only if it has one place in every list the signature was written with, and `names_or_only` refuses when there are several lists.

**Verdict: it holds.** Merge it, and close S181.

## The three places the author asked about

**`last_sig_names`.**
- It is set at the end of a literal's elaboration, after its inner literals, so the outer list wins. µ is elaborated as a first signature, so it sets the list too.
- It is read only with `now = true`, in three places:
  - `sig_named`, right after `brep_of(e)` has elaborated `e`;
  - the let handler, right after the body;
  - `match_lift`, right after `expr(b)`.
- In each, the literal read last is `e` itself. Inner calls pass `now = false`, and a first-signature literal then gives no names rather than possibly stale ones.

**`lim_expand` and `lim_expand_cell`.**
- The names of an entry with a `lim` target come from the target as written. They pass through `lres`/`rres` to the inner argument.
- They are kept for the lift term in `lift_names`, which is unique, because its values are fresh variables.
- A cell takes the names of its ends, and is refused if the ends were written with different names.
- Vignette 61's `into_two` items test this.

**`part_names`.** It still reads the first list, but only the suffix after the last dot. Those suffixes are generated from the kind of each part (`E`, `p`, `i`, `j` or `m`, `c`), so they are the same in every list. I agree that this is harmless.

## My cases

These are in addition to the 56 new items of vignette 61. All got the right verdict on the PR head. On main, the `fail` items among them were accepted or the `check` items failed.
- My alias and inline examples from the S179 review.
- β over a first structure with the entries in the other order.
- `wrap (S : *) := S` around a signature.
- A let of a let of a let through parameters.
- `match` through an alias (`mal := M_ba`).
- Lim vertex names, swapped, by let, alias and literal (`pi(prod_ba(A, B); a)` is the second leg). On main all five items were refused with "names two entries", the two `check`s included.

## Corpus

I compared every numbered vignette with main (`c68b03696`):
- 0 verdict changes on common items;
- vignette 61 goes from 47 items to 103, with 0 failures;
- the 12 changed lines in 105, 108, 116, 122 and 139 give the same counts and 0 failures;
- the only other differences are from vignette 172, which changed on main.

The edited lines name entries by the names of the signature as their expression writes it (e.g. `oneS(Po; …; Z)` for what another writing called `Y`), at the same position. The export takes the elaborated terms, and those are unchanged outside 61.

## Left over

Nothing for S181.
