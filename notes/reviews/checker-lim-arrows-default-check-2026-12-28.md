# Review of PR 4207: Lim{…} with arrows is the cone by default (slice 2)

I reviewed the PR head against origin/main (three-dot diff), built both, and ran the corpus and the audit.

**Verdict: passes.** I have one nit (D-1).

## The corpus in four modes

| Mode | Result |
|---|---|
| default (the cone) | passes |
| `KLIM_ARROWS_LEGACY=1` | passes |
| `KMU_LEGACY=1` | passes |
| `KLIM_LEGACY=1` | only 75 fails, as designed |

## The audit totals

These are summed over every vignette's `--cohinv-audit` legacy lines, with imports counted again in each file that imports them. The total goes from **265 to 197**, as the PR body says. Each kind matches the body:

| Kind | main | PR |
|---|---|---|
| Beta | 50 | 2 |
| grpd₁ at a former | 27 | 0 |
| level-3 grpd_k at a variable with a datum | 65 | 8 |
| LamC | 7 | 4 |
| LamCU | 2 | 1 |
| BetaCL, now "betaC at an arrow (cone)" | 32 | 76 |
| (T-lim) at a cone | 2 | 27 |
| LamC (cone) | 14 | 19 |

The other kinds are unchanged.

The label for (T-lim) at an arrow cone now reads "(T-lim) at a cone". So the mislabel I raised as T-1 in my review of PR 4194 is gone.

## The read's typing branch (check.rs)

- **When it applies.** The new arm matches only `BetaCL` over a `Brep::Sig(true, _)`. The old former's arm types `Brep::Lim` breps, so the new arm can't shadow it.
- **Which entries it accepts.** It refuses `inv`, a wrong number of components (anything but 3n), `g = 0` or `g > n`, and any entry where `cone_legs_at` finds legs. A discrete cone is all legs, so it is refused too. That leaves only the arrow entries of arrow cones.
- **Its type** is `ac_bca_type`'s `path_B ⇛ path_A`.
  - `ac_bca_type` infers both lifts (so c and c′ must be cones) and `ac_lamc` (so m must be a morphism of cones).
  - It builds both paths and checks that their types are equal.
  - Its sequence of `bcl_*` library applications is, argument for argument, the same 19 calls as `betacl.rs`. Only the formers underneath are swapped for the cone ones: σ_v for β, `ac_beta_arrow` for β at the arrow, `ac_betac_leg` for betaC at the legs, and `ac_lamc` for Λ.
  - So the read is the old former's read, written with the cone formers.
- **Inverses.** betaC′ is `des_if(inv, …)`. Its Inv mark is the existing head mark for `BetaCL`, which the audit counts under the new label.

## The elab branch

`betaC` at an arrow cone (`is_acone`) goes to the read only when `cone_legs_at(b, j)` is none, that is, at an arrow entry. Legs still go to the derived `ac_betac_leg`. The old former's path, at `Brep::Lim`, is unchanged.

## The KBCA_TEST lemmas (acbca.rs)

`KBCA_TEST` is read in two places:

- In elab, it skips the read.
- In `aclamc`, it returns `Err("probe: …")`.

So setting it can only make a check fail. It can never make one pass, and the lemmas don't reach the default path. I didn't review the lemmas themselves (L1, L2, E, SQE). They will need their own review when they replace the read.

**D-1 (nit).** `abc_probe` is never called; even the `KBCA_TEST` path goes through `abc_fwd`. Either wire it to the variable or delete it.

## Whether the read should exist (rule 14)

The read stands in for a derivation, gap (a). It is no stronger than the old former's `BetaCL` read, which the corpus already used: the same type, the same head mark, and it is audited under its own label. Making the cone the default lowers the total number of reads. So this does not add a new assumption beyond main. It moves an existing one onto the cone formers, where slice 2's remaining work (deriving gap (a)) can remove it.
