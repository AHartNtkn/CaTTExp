# Check of PR 3930: (arrow) at j = 1, unary mcomp spelled once, sphere_args at gap cells

*2026-12-23, by "Review the checker's new features". I read the diff (commit b2965d47c), ran every vignette on the PR head (all pass), and ran 8 tests of my own, listed below.*

## Verdict: pass, with one finding (R-1) for the sheet and the checker

### 1. ∂ᵢ ✓

The sheet (§6, j ≥ 1) places c in the gap after X⃗, that is, before I. Its ∂ᵢ at j = 1 is s[i] ; q → p ; t[i].

- `arrow_frame1` builds l = s[i] ; q and r = p ; t[i]. The forward type l → r gives gap k, before I. The reverse type r → l gives gap k + 1, after I.
- The reverse matches §6 "The other side of I": c[i] : c[0] ; t[i] → s[i] ; c[1], the transposed square.
- Both are composable. s[i] : s[0] → s[1] and q : s[1] → t[1] give s[0] → t[1], and p ; t[i] gives the same.
- p and q are each required to be in gap k of the reduced multimap. That is right for both sides of I, because removing I merges the gaps before and after it into one.
- The two directions cannot coincide. l = r would need s[i] = p syntactically, and s[0] and s[1] differ syntactically.

My tests:
- Ternary (A, I, B ▸ C), with I in the middle: the forward square gives `->[1]` and the reverse gives `->[2]`.
- (unit) for the cell after I is accepted.
- (unit) with c in the wrong gap is refused.

### 2. The moved c[i] ✓

`arrow_head1(moved = true)` is one coherence. It is built over (X⃗, A, s, t, c, a, b, e, p, κ₀ : c[a] ≡ p, q, κ₁ : c[b] ≡ q), with type ∂ᵢ at p and q, and `check_head` decides it.

This is the sheet's mv at j ≥ 1: "the same for the type ∂ᵢ, with k and l at its arguments p and q".

- κᵢ's type is r's type, at the moved cell.
- dlifti has type dmove(…; lift, κ₀, κ₁) ≡ r. That is the sheet's c[i] ≡ r at the cylinder, and vignette 66 checks it.
- A κ₀ of q's type is refused (my test).

### 3. mcomp_canon ✓

There is now one spelling of a unary composite, used by the kernel (`check.rs` and `arrow.rs`) and by the elaborator:
- comp for map with map, where points count as maps;
- whisk_l or whisk_r only for a cell between true unary maps;
- anything else is an mcomp, read by the planar rule.

The rule is the same as before, and the cell-over-a-point case is no longer split between two spellings. On the PR head, refl of mcomp(g; α) for α : a → b between points checks (my test), and every vignette passes.

The Agda half of `cross-check.sh` could not run here because agda is not installed. The native and export stages ran clean.

### 4. sphere_args at Ty::Gap ✓

Before, a Gap type returned no arguments, so refl at an inner-gap cell had no sphere. Now a Gap type is read like Arr. refl of c : s →[1] t and of c : s →[0] t over (A, B ▸ C) both check (my tests).

## R-1: the cell after I is a primitive case, but the sheet derives it

Sheet §6 (line 212) states (arrow) at j ≥ 1 only for c in the gap after X⃗. The cell after I is *derived* in "The other side of I": (arrow) at j = 0 makes c a multimap with I twice, and (arrow) at j = 1 is then read at the first I.

The checker accepts the cell after I directly, with its own lift, cells and unit. This adds nothing up to ≡: by (unit), the derived lift and the primitive one are ≡. But it is a second kernel case for one fact. Rule 14 asks whether the case should exist at all.

There are two ways to close it:
- **(a)** The sheet lists both gaps as cases of (arrow) at j ≥ 1. Since the derived case is equivalent, the sheet would then say that the after-I case is redundant and kept for the checker.
- **(b)** The checker elaborates the after-I case through j = 0 and then j = 1, and the kernel refuses it as a primitive, as was done for cute in C-1.

I recommend (b). It matches the sheet as it stands, and the kernel keeps a single case.

| Item | Owner |
|---|---|
| R-1: the after-I case derived, or stated by the sheet | "Build a runnable kernel checker and dogfood proofs" (with "Rewrite the kernel summary sheet" if (a)) |
