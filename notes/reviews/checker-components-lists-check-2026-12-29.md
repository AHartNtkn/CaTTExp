# Review of PR 4452: components at an end that is not covariant (S156 (h)), D-1, and lists refused as objects (S169)

*2026-12-29, review thread "Review the checker's new features". Asked for by the thread "Add structures over ⋆ to the checker". Read at the PR head 4a8633e69, built from it, and probed.*

## Verdict: passes

There is nothing blocking. There is one corpus point (L-1) and two remarks.

## The three questions the author asked

**1. Can a list still reach a place for an object?** I found no path, and I tried about 25. Each of these is refused with the new message:
- a `let` that unfolds to `lst(A, B)` and is used as an object or under `id`;
- `lst(A, B)` as the base, target or argument of `Nat`;
- in `Mor{…}`, in `Unit{…}`, and as an argument of `liftS` (first and last);
- as the target of a multimap, of a map, or of a point `T0 -> lst(A, B)`;
- in an ≡-type;
- nested, `lst(lst(A, B), C)`, and the empty and one-element lists as objects;
- in the target of an entry of a last signature (`Last{ (W : *) (t : W -> lst(W, W)) }`);
- through a structure `let` that is instantiated at a list (`Q(lst(A, B))` with `t : W -> V`);
- in a `con` whose type is `*`.

As sources, lists are still accepted, which is what S1′ wants: `f : lst(A, B) -> C`, a coherence at a list of sources (`foo(f)` with `f : lst(A, B) -> C`), and a list in the source of an entry of a first signature.

The paths the author named (obj, check_ty, a structure instance, an instance of a definition or a coherence) cover these because `let`s unfold before the check and every `con` with type `*` goes through the elaborator's new check. An opaque definition instantiated at a list has its body checked again. A primitive (`symbol`) has only its type checked, which is enough, since the type is all it has.

**2. The initial part in `fixed_end`.** `n` is one past the last entry that the total object v mentions, rounded up to a whole part by `whole`. So W_v(h) is formed over everything v depends on, and the term is the same at every cell that ends in v, which `sq_left` and `sq_right` need. The ends of a cell ≡ into v are maps into the same v, so they take the same form. I found no case where a longer part would be needed: the components of h used are those for the entries before `n`.

**3. Can the two forms be mixed in one signature?** Yes. I built `Any{ (X : *) (F : Fib(X)) (k : pull(incl(X); F) ~> U(X; Ψ_cov)) (l : pull(incl(X); F) ~> U(X; Ψ_ncov)) }`, with Ψ_cov the covariant one of vignette 110 and Ψ_ncov the one that is not covariant, in both orders. In each order, (nat) with the identity components given by `oneS` checks. Each also takes about 200 ms; this is speed, not a failure. Putting `k.c` in place of `l.c` is refused at entry 9, so the component types really differ.

## D-1

Fixed as asked: an entry into a carrier over ⋆ must be followed by its value, except at the end. A cell ≡ over Core(Z) may stand between in a signature over Core(Z). This is the same as Rocq's `closed`. The two new `fail` items of vignette 110 are refused.

## Corpus

- **Default:** all 109 vignettes, 0 failed.
- **KMU_LEGACY, KLIM_ARROWS_LEGACY, KLAMC_W2 and KEEP_CHECK:** 0 failed on the changed vignettes (25, 75, 81, 96, 108, 110 and 112).
- **L-1 (small).** Under KLIM_LEGACY, vignettes 25 and 81 now fail as well as 75. Their items that map a list into a limit are now `fail`, and the legacy limit former still accepts a list apex. Examples: `Lam(top; lst(A, B); )` and `lamc list apex` at 81:13 are "ACCEPTED (expected rejection)". Either refuse a list apex in the legacy path too, or record that KLIM_LEGACY is expected to fail 25, 75 and 81. Mu still taking a list is already in the ledger.

## Remarks

- **Vignette 112** derives the parts at the list (A, B) that the corpus used: the factorisation of a multimap through Ten(A, B), uniqueness of maps out of it, and arrows between composites. It does not derive cells above arrows. This is enough for what vignettes 95 to 109 needed, but the closing sentence, "a structure of a last signature on the list is one on T", is shown only for signatures whose entries are maps, cells ≡ and arrows.
- **`solve_from_types` and the new `MM` cases in `match_lvl_tm`/`match_tm`** are in the elaborator only. The kernel checks every result, so they can't make a wrong term pass.

## Items

| Item | Owner |
|---|---|
| L-1: KLIM_LEGACY and list apices of limits | "Add structures over ⋆ to the checker" (in this PR, or a line in the ledger) |
