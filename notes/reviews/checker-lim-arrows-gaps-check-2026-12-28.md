# Review of PR 4194: closing gaps (b) to (g) for cones with arrows

I reviewed the PR head against origin/main (three-dot diff), built it in a worktree, and ran the corpus in four modes.

**Verdict: passes, with one finding (T-1) and one note.**

## What was run

| Mode | Result |
|---|---|
| default | passes |
| `KMU_LEGACY` | passes |
| `KLIM_LEGACY` | only 75 fails, as designed |
| `KLIM_ARROWS=1` | exactly 18, 38, 39, 40 and 41 fail |

Under `KLIM_ARROWS=1`, every unexpected failure in those five files is "betaC at an arrow entry of a cone with arrows: not yet (slice 2, gap (a))":

- betaC_f in 18 and 41;
- Kg, Kf and Kg′ in 39, 40 and 41;
- the three checks in 38.

So the claim is accurate.

## (1) The two reads, (b) and (g)

**(b) (LAM-inv) at Λ on cells into a cone with arrows.** `inv_coh_raw0` counts it as legacy "LamC (cone)" when every component, legs and arrow components alike, is inv.

My probe at arr(F) := Last{(W)(x)(y)(f : y → x ; F)}:

- with mx, my and mf all inv, inv_l(LamC(…)) checks, and the audit reads `legacy 1 × LamC (cone)`;
- with mf lax, it is refused by (DES).

**(g) (T-lim) at a cone with arrows.** This is the meet over the vertex entries, the Lim branch restricted to objects. inv_l of a cell into arr(F) with grpd 1 legs checks.

**T-1.** The audit names (g) `grpd_k object (former grpd Some(1), level 1, no datum)`, which is the label K-1 replaced for discrete cones. It is counted as legacy, so it is honest. But it is mislabeled as a former, and it doesn't say it is slice 6's read.

Fix: give it the label "(T-lim) at a cone", or "(T-lim) at a cone with arrows", as discrete cones have since K-1.

**Note.** The (g) branch in `obj_marks`, and the `positive_src` and `limit_src` branches for arrow cones, are not gated on `KLIM_ARROWS`. So in default mode a user-written `Last{…}` cone with arrows now gets (T-lim) marks and is accepted as a source. My probe gave the same result for `inv_l` into a `Last` arrow cone in both modes.

That matches how discrete cones have been treated in default mode since PR 4052, and it is sound, because it is the decision Lim has. But it is a default-mode change. Please state it in the Status, since the PR describes everything as being behind the flag.

## (2) io_eq

A multimap type is `Arr(*, lst(W⃗), C)` (`st.multi`). io_eq reads it as unary over the list object. esym, etr and refl then use their **unary** disc heads, instantiated at the object lst(W⃗).

That is a substitution instance of a checked head, with an object for an object variable. It is sound, and it agrees with how a unary head instantiated at a list apex spells the same ≡. io stays n-ary for everything else.

## (3) full_mark walking entry types

The walk only gathers more **candidate** subterms p. A mark is still given only if p is ι-composite at a point of ⊤ and the final check `open_tm(c, [p]) == t` holds. That makes the object literally the Full's family applied to p, with the marks of that Full.

A wider search can find a correct mark that was missed before. It cannot make a mark wrong.

## (4) The sources and S(h) at arrow cones

- **positive_src:** the legs must be positive, and θ must be fixed or `id_of_x`. This is the Lim branch.
- **limit_src:** the legs must be limit sources, and arrows are ignored. Main's Lim branch also checks only the `*` entries.
- **src_action (lim_sheet):** it gives π_v ; S_v(h) at the legs and π_f at a fixed arrow. At an identity arrow of X it gives ((π_f ▹ h) ; (ru(π_x) ▹ h)) ; ru′(π_x ; h), which is main's term with `Up` for `Pi`. Anything else is refused with the same message.

All three mirror the Lim branch.
