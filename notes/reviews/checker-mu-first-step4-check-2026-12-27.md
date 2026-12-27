# Review of PR 4112: cell entries on first structures (slice 5, step 4)

I reviewed the PR head against origin/main (three-dot diff), built it in a worktree, and ran the corpus in all three modes.

**Verdict: passes, with no findings.**

## What was run

- **Default mode and `KMU_LEGACY`:** the corpus passes.
- **`KLIM_LEGACY`:** only 75 fails, and that is its designed failure.
- **Vignette 77 with `--cohinv-audit`:** 0 reads.
- **My probes:**
  - A loop entry, the circle's l : b → b with both ends the same point. betaC and the cone both check on the sheet.
  - Δ = (X)(z : ⊤ → X)(s : X → X)(k : z ; s → z). It has a cell between composite points, stays on the old former, and its rec checks.

## 1. Each head is an honest coherence

Every head goes through `cone_gen_head` → `gen_head`, which calls `check_head`, so the kernel's (coh) check accepts each one. I also traced each head's contraction by hand. Each ≡ entry contracts a variable end, and what remains is a pasting context in which both sides use the one cell exactly once and in the same direction.

| Head | Context after contraction | Type |
|---|---|---|
| mf_h1 | c : u → v over P → N | c ≡ conj(m(u)⁻¹, c ▹ 1, m(v)⁻¹), the unitor at a cell |
| mf_h2 | P, N, u | contraction order D (d := n ; m), then n, then m, so no loop is left; the type is refl⁻¹ ≡ (refl ; refl)⁻¹ ; refl up to coherence |
| mf_h3 | w : u → v (Gs, Gt contract ks2, kt2; ks, kt contract u2, v2) | conj congruence |
| mf_h4 | w : f → f2 (X contracts m; e, e2 contract g, g2) | w ; \|e2\| ≡ \|e\| ; conj(e, w, e2) |
| mf_h6 | j0 : u → v, L, h (X contracts sj; Dv contracts cv; eu, ev contract su, sv; ceu, cev contract tu, tv) | both sides are 2-cells u ; L ; h ⇒ v ; L ; h built from j0 once and coherences |
| mf_cancel | d : x ≡ y, r : y ≡ z | d⁻¹ ; (d ; r) ≡ r |
| mf_hk | tj : m → tv (Du contracts cu := \|ce\|; ce contracts tu) | \|ce⁻¹\| ; (\|ce\| ; tj) ≡ tj |
| mf_vwl | a, f (e contracts g) | a ; f ≡ a ; g |

None of these heads has a free cell variable that its type could treat as a given. The user's cells come in only as arguments at the instance.

## 2. The cone at a cell entry uses the user's d_l

`mf_cone_cell` checks the user's cell against d_j : (σ_j ▹ h) ; c_v → c_u ; τ_j. It then uses:

- d_j's ≡, which is `de` from `inv_coh`, in T through `mf_vwl`;
- the points' ce_u, ce_v and D_u, D_v : |ce_i| ≡ c_i from `inv_coh` of the user's c_u and c_v, in H6 and in `mf_hk`.

No coherence stands in for a user cell. H6 and `mf_hk` take those cells as ≡ entries whose ends are the user's terms. The composite is then checked against `sig_mor_ty` at j.

## 3. Eligibility

`mu_on_sheet` admits a cell entry only when its type is a cell (base ≠ *) between two **variables** that were recorded as points with fixed sources. It refuses:

- cells between composites (my k : z ; s → z probe stays old);
- cells between points whose source is X;
- cells over cells (3-cells, because their ends aren't points);
- any marks.

Loops (s = t) are admitted, and the translation handles them, as my circle probe shows: H6 is instantiated with u = v. `mf_cone_cell` refuses anything whose ends aren't in `pts`, so even a Δ that slipped past eligibility would be refused, not mis-built.

## 4. Vignette 77's controls fail for the right reasons

| Control | Refused because |
|---|---|
| lax d | `inv_coh` at structure cell 3: "not marked inv" |
| d at the wrong cell | the type check of cell 4 against the expected (υ4, g) |
| betaC at a point entry | "the body must be a cell entry between points" |
| lax rw step | the step's cell is not invertible, at `mf_cone` through `rec_step_first` |

Each message names the actual reason, and none of them is a parse or arity error.

betaC's type matches the old one: vignette 77 states the old (Λa ▹ rec) ; β_t → β_s ; f, and the legacy run of the corpus passes.
