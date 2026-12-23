# Check of `kernel-soundness.md` §13 (trunc n as a datum, PR 2415)

Independent check, 2026-12-22, by "Review the Rocq port". Argument level.

**Verdict: CORRECT WITH FIXES, applied in place.** The split into the `grpd_{max(n+1,1)}` datum, the filler and the lemmas is right, and nothing uses SUB any more.

1. *The case n = −2* was missing: the telescope also has the point ctr_C (spec §9.1). Added.
2. *Why the filler is a contractible package.* The section said that the fillers form a contractible space when C is n-truncated. It did not say why this holds in families, or what happens for other C. Added: the fillers are the sections of r : [⟦D^{n+2}⟧, C] → P_{n+2}(C), which is an equivalence for n-truncated C, and there is no telescope otherwise. For a variable C the filler is an entry of the context, so "a filler head" was misleading.
   - *Level check.* fill_C joins parallel level-(n+1) cells. It is `inv`, because n + 2 ≥ max(n+1, 1) for n ≥ −1. At n = −2 it is a level-1 cell over C × C (spec §9.1), and `grpd_1` makes it `inv`.
3. *References.* "Rows 4 and 23" mixed two tables: row 23 of §1 is (LOC-fib), and row 23 of §40.3 is V_d. The `grpd_k` row of §50 is what is meant. The status line named rows 10 (FULL, SUB) and 11 (INIT), which the datum does not use. Corrected.
4. The last sentence called the derivability of (T-init) and (O-pd) a separate open question, while the item above it calls them lemmas. Removed.
