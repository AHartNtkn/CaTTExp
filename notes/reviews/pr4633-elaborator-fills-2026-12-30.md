# Review of PR 4633: gaps at ≡, with several inputs and by congruence; families clause by clause

*2026-12-30, thread "Review the checker's new features". Head 8b9c1683b. Independent reading of `checker/src/gap.rs`, `glue.rs`, `families.ktt`, the changes in `check.rs`, `approx.rs`, `elab.rs`, `fill.rs`, `insert.rs`, and vignettes 33, 34, 49 and 208–210 (to be renamed 214–216). Answers the author's four questions.*

**Verdict: it holds.** Nothing in the diff lets an unchecked term through. I could not get a braiding or any other choice filled silently, with or without the surface pragma. Two minor points are below.

## 1. Can an unchecked term get through?

- **`check.rs`** gains exactly one field, `gap_inner: bool`, initialised to false. It is read only at `gap.rs`:913, where it skips the normal-form comparison for nested calls (see §2). It is set only by `eqv_node` (`gap.rs`:1204), which restores it.
- **Every head that gap.rs makes** goes through `check_gap_head`. That calls `check_head`, the kernel's own check, with pasting, (coh!) and the ≡-free rule for → types. If that fails, it tries `contract_head`, followed by `check_head` again. It does not insert into `heads` or `plain_heads` itself.
- **Every term that gap.rs builds** is passed to `infer`. `gap_head_in` compares the inferred type with the goal (`gap.rs`:745–758). The added `heads.insert`, `plain_heads`, `internal_depth` or memo writes are none: the only new insert is the bookkeeping set `inserted_heads`.
- **The `surface` gate** is turned off (never on) inside `eqv_node`, `eqv_units` and `gap.rs`:1204, and restored on every return path. Off is the stricter setting: it removes the ≈ shortcut at elab.rs 3454 and 3481.
- **glue.rs** builds a signature over ⋆ and terms. Each term from families.ktt is instantiated, renormalised and inferred again (`lib`). families.ktt itself is run as ordinary source: `load_families` refuses if any of its items fails. It restores `defs`, sections, opaques, file, head order and imports, so none of its names leak into the user's file. `run_source` saves and restores `surface` and `insert` around it.

## 2. Can a fill hide a choice?

**The design.** At the top of `eqv_gap`, `gap_inner` is false, so a ≡ goal u ≡ v is attempted beyond one coherence only if nf(u) = nf(v). Inside `eqv_node` the arguments of a name or former are compared without that test. That is sound only because the normal form of a node is the node with its arguments' normal forms (`AtomKey::Node`, `AtomKey::Opq`). So nf(N(σ)) = nf(N(τ)) gives nf(σᵢ) = nf(τᵢ) for each i. I checked that both kinds of node are compositional in this way in `approx.rs`.

A braiding never passes the top test, because its two sides have different normal forms: ≈ does not identify interchange. So the braiding case can only arise for goals of type →, which is what `gap_one_choice` is for.

**Probes** (`zz-p33`, removed afterwards). All were run both with `-- kcheck: surface` and without it, and every one was refused:
- B0: the 3-cell braiding as a → hole (vignette 208's item at →).
- B1, B2: the 2-dimensional Eckmann–Hilton interchange at id(x), at → and at ≡.
- B3: the braiding under an opaque name.
- B4: the interchange at an opaque identity I1(x).
- B5: the ends written comp(id, id).
- B6: with a given cell e : b ≡ b2 for one of the scalars.
- B7: the braiding inside an argument that has to be moved, nn(comp(id, id), …) ≡ nn(id, vcomp(b, a)).
- B8: nn(id, a;b) ≡ nn(id, b;a).
- B9: a given e : a;b ≡ k used for b;a ≡ k.

In each case the refusal message names either the side condition, the gate, or "no single coherence / its support is not a pasting context".

**One place to watch (minor, m1).** `gap_one_choice` is called only when `hints` is empty (`gap.rs`:744). With given cells, the residual head is not tested for identity ends. I could not turn this into a silent choice. The hint paths are `eqv_gap`'s leaf replacement and the moves in `eqv_node_at`, and both run after the top normal-form test or inside a node that passed it, so the ends already agree up to ≈. Still, nothing local enforces this. Calling `gap_one_choice` on the contracted head when hints are present, or a comment explaining why it is not needed, would make the argument local.

## 3. approx.rs and surface-faithfulness.md §1

- **Formers and planar substitution** become atoms keyed by the node without its arguments, together with the arguments' normal forms (`Node`). Opaque names were already handled this way. What stands in the node itself, the signature or a displayed type, is compared literally. This is congruence of ≈ at atoms, the reading in §1, where formers are atoms. Every use in a fill is backed by a cell built with (con) at ≡ (`eqv_node_at`), so the elaborator never relies on the congruence without a witness.
- **Coherences over ≡ entries** count as trivial (clause (ii)) only if their ends agree both before and after the contraction (`ax_triv_contracted`). Their word form (`lin` with `eqv`) is accepted only if the ends are the source and target composites. This rules out c⁻¹ and moves along ≡ being read as composites, as surface-decision-procedure.md §2 asks.
- `ax_eq` short-cuts u == u2, which changes nothing.
- `lin`'s `bd` returns `None` instead of panicking on a missing boundary. That is a robustness fix only.

## 4. glue against vignette 101

The signature glue produces is Δ with (F : Fib(X)) after the carrier, and each entry followed by its value `over_e`. The items of 210 read back what the user wrote:
- "the restriction to A" gives EA.E ≡ Pb(F.p, a) from `over_a.i`.
- "transport" reads `over_r.m`.

These are what 101 builds by hand with PO, GL and `to`. For an arrow clause h, hc, the kernel's value of r is made from h by `families.ktt`, and both are checked terms. `cart` takes h backwards, as documented.

## Minor

- m1: `gap_one_choice` is skipped when hints are given (see §2).
- m2: `run_source` loads families.ktt when the source contains the text `glue ` and does not contain `let fpast`. A user file that defines its own `fpast` therefore never loads the library, and glue then fails with "internal: families.ktt is not loaded". A word `glue ` in a comment loads it for nothing. Both are harmless, but a flag set by the parser when it meets `glue` would be exact.

## Runs

- Native: 33 (29 items), 34 (28), 49 (39), 208 (41), 209 (50), 210 (46). All 0 failed.
- Rocq: I did not run the second checker on these vignettes. The author reports that it is running.
