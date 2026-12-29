# Review of PR 4364: signature records (S163) and primitive heads under unfolding (S164)

I reviewed the PR head against origin/main (three-dot diff) and built it. I read `SigRec`, `sig_mk`/`sig_rec`, `check_sig_rec`, `place_nat`/`sig_whisk`, and `unfold_prim_head` with its caller in `unfold_tm`. I also ran the corpus in four modes and `--unfold-opaque` on every numbered vignette.

**Verdict: passes.** There are three findings, F-1, U-1 and R-1, and none of them blocks the merge.

## The corpus

| Mode | Result |
|---|---|
| default | passes |
| `KLIM_ARROWS_LEGACY=1` | passes |
| `KMU_LEGACY=1` | passes |
| `KLIM_LEGACY=1` | only 75 fails, as before |
| `--unfold-opaque` | every numbered vignette passes, vignette 84 included (main has 11 disagreements) |

## S163: is `check_sig_rec` the right invariant?

The sheet (§6, line 179) says: *"A signature records with each source the initial part over which it is typed, or that it is over Γ. The elaborator takes the shortest one."*

The record is data of the signature, and the sheet allows any part over which the source is typed. So the right invariant is "the record is a part over which the source is typed":
- n ≤ j (an initial part before the entry);
- n ≥ the part the source mentions;
- "not over Γ" whenever the source mentions a carrier.

That is exactly what `check_sig_rec` asks for. Unfolding a definition can only shrink what a source mentions, so a kept record still satisfies it.

`place_nat` now takes the part from the record instead of recomputing it. That is the point of S163, and vignette 84 shows the difference: `o` ignores `y`, so after unfolding F(X, a, b) mentions only two entries, but the lift keeps the three-entry S(h).

Other changes that are right:
- Interning includes the record, so two signatures that differ only in their records are different breps.
- `sig_prefix`, the `es[..k]` restriction, takes the records with the entries.
- `sig_whisk` reads the record of the same entry and source, and fails as internal if they are missing.

**R-1 (nit).** Add "a record that mentions a carrier has n ≥ 1". Otherwise (0, true) would pass `check_sig_rec` and send `place_nat` over the empty part. The elaborator never writes such a record, and unfolding keeps n, so this is only a guard.

## F-1: "mentions entries but no carrier" is read as over Γ

`sig_src_part` sets the flag only when the source mentions a carrier. That is what main did (`sig_whisk` put structure values in for the other entries and tested only the carrier markers), so this PR changes nothing here.

But the sheet's "over Γ" means *typed over no entry of Δ*. A source that mentions an operation entry is typed over the part that contains it, even with no carrier in it. Its S(h) is then 1⟨h⟩ over that part, which isn't the identity, because σ and τ give that entry different values. Rocq records Some(n) for such a source, which is the sheet's reading.

I couldn't write such a source. Fixed places are objects over Γ, and open places mention carriers. So the two readings agree on everything the corpus can express, which fits the cross-check's 0 differences. Still:
- make the flag "mentions an entry of Δ" (n0 > 0), or
- state in the sheet that such a source can't occur, and assert that in `sig_src_part`.

Either way the native kernel and Rocq stay aligned if such sources ever become possible.

## S164: primitive heads under `--unfold-opaque`

`unfold_tm` maps the arguments first (`map_tm` maps the arguments of an Opq node before calling the callback). So `Opq(o2, a2)` carries unfolded arguments, and the copy's context and type are unfolded too. The copy is memoised, maps to itself, and keeps `prim`, `inv` and `explicit`. A primitive whose context and type mention no definition, or only primitives that are unchanged, stays itself.

**U-1.** The copies are not re-checked as declarations. For a `con` head, the declaration's checks are: E's form, C a type of cells, p at C[u, refl u], and J_beta's type J[δ] ≡ p. By Thm 13 these hold again after unfolding, because unfolding is substitution by the bodies. But `--unfold-opaque` exists to *test* Thm 13, so skipping the check there assumes what the mode is meant to test. At least run `check_ty` on the copy's context entries and type. Better, re-run the `con_in` checks on the copied J and J_beta. That makes the 0 disagreements a check of the theorem and not of the assumption.

The rest of the diff (acbca.rs, acrt.rs, and the small edits to cone, elab, mufirst, rewrite, rexport and stats for the new `Brep::Sig` field) is either probe code under `KBCA_TEST` or an extra `..` in patterns.
