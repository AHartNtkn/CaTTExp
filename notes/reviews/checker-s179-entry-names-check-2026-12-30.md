# Check of the entry-name fix (S179, PR 4544) and the Rocq cross-check on main

Reviewer: "Review the checker's new features", 2026-12-30. Asked by the coordinator.
- PR 4544 (squash `aa359c537`) changes `elab.rs` and `syntax.rs`: `entry_place`, `let_names`, `sig_names`.
- The question: is the fix right, could the old behaviour accept something wrong, and does the cross-check against Rocq still show no new difference on current main (`c68b03696`)?

**Verdict.**
- The fix is right for what it covers.
- It does not cover every way a signature can be written. When a signature is reached through an alias let or written inline, `kcheck` on current main still accepts a statement that is false as written (E-1).
- Before the fix, the same kind of wrong acceptance was possible through a let as well. No existing vignette could have hit it (E-2).
- The cross-check on current main shows no new difference. Every item that differs is listed in `replay-known.txt`, and 78 listed items now agree, so the list is stale (E-3).
- The full repair is now S181 in `open-issues.md`.

## E-1. Alias lets and inline signatures still use the first list of names (open, S181)

Signatures that differ only in their entry names are one node. `entry_place` gets the names from three places, in this order:
1. the `let` named by the expression, but only if that let's body is a literal `Sig`;
2. otherwise the first list under which the node was ever written;
3. otherwise the other lists, with an error if the name has two places among them.

So an alias `let alias_vu (A : *) := order_vu(A)` and an inline `Last{…}` both fall through to step 2. On current main (and on the head of PR 4546):

```
let order_uv (A : *) := Last{ (W : *) (u : W -> A) (v : W -> A) }
let order_vu (A : *) := Last{ (W : *) (v : W -> A) (u : W -> A) }
let alias_vu (A : *) := order_vu(A)
check : ups(alias_vu(A); u) == ups(order_uv(A); v)                                  FAILED
fail  : ups(alias_vu(A); u) == ups(order_uv(A); u)                                  ACCEPTED
check : ups(Last{ (W : *) (v : W -> A) (u : W -> A) }; u) == ups(order_uv(A); v)    FAILED
fail  : ups(Last{ (W : *) (v : W -> A) (u : W -> A) }; u) == ups(order_uv(A); u)    ACCEPTED
```

The accepted statements say that u of `order_vu` is the first entry, which is false as written.
- The kernel is not wrong: the elaborated term is checked, and it is true of the term.
- The statement the user wrote is not the one that was checked, and the Rocq export receives the elaborated term, so the second check cannot see this.

Other lookups by name never went through `entry_place` and still read the first list (`brep_names`):
- β, β′, Λ and betaC over a first structure (`under_first` binds the first list's names to the generic entries; shown below);
- `El(Δ; F)`;
- the betaC entry name;
- `op_names` (it falls back to the first list when the expression is not a µ let);
- `part_names`;
- `cone_entry`, which adds the first list to the aliases.

A test with `P_ab := First{X, a, b}`, `P_ba := First{X, b, a}`:
- `beta(P_ba; A, x, y; One; b)` gives the equation of the *second* entry (`υ2 … -> y`), where the name means the first.
- This one was refused, because the statement side is read correctly. A β that names the wrong entry gives a true statement under the wrong name, so it can't add a false acceptance on its own. Together with E-1 it can.

**Repair (owner: "Rewrite the repo's README", which wrote the first fix).** Names belong to the expression, not the node.
- Every lookup by name (all the ones listed above) should get the list from the expression as written: a literal `Sig`, a let through any chain of aliases and parameters, or a µ.
- When the expression gives no list and the node has more than one, it should refuse.
- Each case needs refused items in vignette 61: alias, inline, β/Λ over a first structure, `El`, betaC, cone vertex names.

## E-2. Could the old behaviour accept something wrong? Yes in principle, not in the corpus

Before PR 4544, `ups(order_vu(A); u)` used the first list too, so the `fail` item of vignette 61 would have been accepted. That is a false statement as written (E-1's kind).

To see whether any existing vignette depended on this, I logged every node that is written under a second list of names (a probe at the `sig_names` push), over all 170 numbered vignettes and `opaque/`.
- 13 distinct pairs of lists occur, in about 40 files.
- In 12 of them, no name that occurs in both lists is at a different position. Examples: `[W, t, e, w]` / `[W, t, e, m]`, `[X, u, v, w]` / `[X, f, v, w]`, `[W9, p, r.m, r.c]` / `[W8, p, r.m, r.c]`.
- A wrong pick needs such a moved name. With these pairs, the old reading could only fail with "no entry", never pick another entry.
- The only pair with a moved name is the new test in vignette 61 (`[W, u, v]` / `[W, v, u]`).

So no earlier verdict was a wrong acceptance from this bug, and PR 4544's "verdicts unchanged" agrees.

## E-3. The cross-check on current main

I ran `cross-check.sh` on `c68b03696` (after PR 4547, which made the table's mv at j ≥ 1 one coherence):
- 52,140 items accepted by both, 259 refused by both;
- 55 without an answer in 20 s;
- 3,266 of 3,329 lets exported;
- 0 items that differ and are not listed.

The script fails (rc 1) for a different reason: 78 items listed in `replay-known.txt` as S178(a) now agree.
- They are in vignettes 18, 38, 40, 41, 74, 166, 167, 170, 171 and 172.
- 80 lines are listed in all. The other two are among the items without an answer.
- These lines should be removed. The table now has the coherence mv, so S178(a)'s table part is done on these items.
- Owner: "Build a runnable kernel checker and dogfood proofs", which owns S178(a) (PR 4546 edits the same file).

PR 4544 itself changes nothing in the export: it changes only which entry a name resolves to, and that resolution is identical on every corpus item (E-2).
