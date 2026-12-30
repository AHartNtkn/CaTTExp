# Check of PR 4546: betaC at an arrow entry on a generic cone and diagram

Reviewer: "Review the checker's new features", 2026-12-30. PR 4546 (branch `claude/project-thread-e1ojwa`, head `bc521e6e5`) has these parts:
- `abc_bca_arrow` in `aclamc.rs` now runs the construction on generic variables and substitutes them afterwards.
- `Store::gen_names`, `head_named`, `abc_hname_is` and `abc_hname_pick` recognise heads by every name the checker gave them.
- `abc_others` leaves out the parts of a cone that belong to another arrow.
- B_f is read at the arrow asked for (`ends[·].2.get(g − 1)`).

The author asked four questions:
1. Is the substitution step sound?
2. Does "no fallback" hold?
3. Do the name tests keep their meaning?
4. Can the filter drop something the head for this arrow needs?

**Verdict: it holds.** None of the four gives a path to a wrong acceptance, and the corpus changes only where the PR says. Merge.

## 1. The substitution step

The construction now runs over these variables:
- fresh D_k for each vertex leg's target;
- fresh θ_k for each arrow of the diagram;
- fresh c_k, c′_k and m_k for the components of the two cones and the map between them.

Each variable gets the generic type. The given terms are put in their place by `subst_tm`, and the result is checked twice:
- At the generic diagram: `infer(e) == ≡(path_b, path_a)` for `ac_bca_type(gb, …)`.
- At the instance: `infer(subst(e)) == ≡(path_b, path_a)` for `ac_bca_type(b0, w, c, c2, m, j)`, the type betaC must have.

The second check is enough on its own. `infer_raw` on a `Coh` node runs `check_head` and `check_sub` against the head's context. `ty_memo` only holds results of earlier full checks. Results computed while GEN linearizes go to `lin_memo` and never reach `ty_memo` (L-1 of an earlier review). So the substituted term is type-checked node by node, and whatever the generic construction did, an instance that is accepted is a well-typed term of betaC's type.

Since betaC's type is ≡, any such term is a proof of it.

The generic diagram is also checked to give back Δ: the substitution of `Car(0)` of the generic node must be `Car(0)` of b. Each generic entry type, after substitution, must be Δ's entry type. Each given component's type must be its generic type after substitution.

## 2. No fallback

`abc_bca_arrow` accepts Δ only in this shape: a carrier, vertex legs `X → D_x` with X the carrier, and arrows `y → x ; θ`. Anything else returns "Δ is not a carrier with vertices X → D and arrows y → x ; θ".
- `abc_bca_arrow_gen` is called only from it, and `abc_fwd` only from `abc_bca_arrow_gen`.
- `ac_betac_leg` calls `abc_bca_arrow` for an arrow entry and returns its error.

No older path is reachable.

## 3. The name tests

Heads are interned by context, type and displacement, so two names of one head name the same term. A construction that finds a head by a name it gave (`gen_names`) has found the head it built, and its positional reads (e.g. `ga.len() − 30`) are about that head's context.

The old tests read `head_names`, which a user's coherence with the same context and type overwrote. That is why some were missed. `head_named` reads `gen_names` and `head_names`, so the user's name still counts as before. That is not a new risk:
- Before and after, a user's coherence named like a checker head (e.g. `abs`) can be taken for it.
- The one place I followed (`inv_coh_rule`'s `abs` case) gives Inv data that fills `trunc` parameters. That data is re-checked against the parameter's type, so a mismatch is refused.

Three changes narrow a test rather than widen it:
- `acs_mvcong || C7_` became `acs_mvcong`, which `gen_names` now carries for C7.
- `skip = name == "mf"` became `slots["MF"] == t`, an identity test that no longer depends on a name.
- `RExport::at_arrow` tests `mvi` before `ci`.

## 4. The filter `abc_others`

It holds the generic c_k, c′_k, m_k and θ_k of the *other* arrow entries. It is used once, to skip candidate units that mention one of them. Leaving a candidate out can only make the construction fail to close, and the instance is checked anyway (§1). I see no acceptance path through it. For a cone with one arrow it is empty.

## 5. Corpus

I ran every numbered vignette with main (`c68b03696`; its `checker/src` is the PR's base) and with the PR head.
- The PR head lacks the vignettes 174 to 177 that are new on main, and 125 and 126 differ between the two branches, so those are left out.
- On the items both runs have, the only verdict changes are 9 own items going FAILED → ok:
  - 18 `betaC_f`;
  - 38 `bcP2`;
  - 39 `Kg`, `Kf`, `Kg′`, `Kf′`, `core`, and the two checks after them.
  The other 15 changes are copies of these in files that import them.
- 18, 38 and 39 are fully accepted.
- 40 goes from 19 failures to 12, and 41 from 27 to 19. What is left fails at "(DES) needs Th inv", at cones with 2-cells (slice 4), at T-cum/T-lim fillers, and at names those leave undefined. None of these is betaC.
- The two new negative items are refused for their stated reasons:
  - 39:175 (`(DES) needs core(A, P, fl) inv`);
  - 40:249 (an argument mismatch: core's right-hand side still depends on P).
- Times went up: 18 from 3 s to 27 s, 39 from 9 s to 52 s, and 41 from 18 s to 89 s.

## Findings

- **G-1 (pre-existing, not this PR).** `acbca.rs` still has 16 constant strings that are parsed at run time, left over from the flag inlining. Examples: `let sk = String::from("17"); sk.split(',')…`, `match String::from("").as_str() { "plus" => … }`, `String::from("all")`, `"none"` and `"9"`. They are at lines 1530, 1703, 6898, 7333, 7510, 7517, 7530, 7581, 7591, 7602, 7610, 7636, 7652, 7670, 7878 and 8408 of main. S176 (c) recorded 8 such parses as removed, so these were missed. Each should become the code it stands for. Owner: "Build a runnable kernel checker and dogfood proofs".
- **G-2 (stale list).** On current main, `cross-check.sh` fails only because 78 items listed in `replay-known.txt` as S178(a) now agree, after the table's mv became one coherence (PR 4547; `reviews/checker-s179-entry-names-check-2026-12-30.md`, E-3). This PR edits the same file. Remove those lines here or right after. Owner: the same thread, as owner of S178(a).
