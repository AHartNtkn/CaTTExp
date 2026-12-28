# Review of PR 4249: (con) at (≡) in the native checker

I reviewed the PR head against origin/main (three-dot diff) and built it. I checked `con_in`, the parser, the slotcell.rs change, the changes to cohinv.rs and canon, and vignette 52. I also ran my own probes and the corpus in four modes.

**Verdict: passes.** There are two findings, C-1 and C-2, and neither blocks the merge.

## The corpus in four modes

| Mode | Result |
|---|---|
| default | passes |
| `KLIM_ARROWS_LEGACY=1` | passes |
| `KMU_LEGACY=1` | passes |
| `KLIM_LEGACY=1` | only 75 fails, as before |

## Does `con_in` match the sheet's (con) and (con-β)?

On main the sheet (spec/kernel-summary.md §4, since PR 4247) has this rule:

- E = (y : B, c : u ≡ y), or c : y ≡ u, contracts to δ = (u, refl_u), with u a term over Γ.
- C is any type of cells over Γ, E. At (≡) there is no further condition on C.
- p : C[δ] gives con(p)[e] : C[e], and (con-β) is con(p)[δ] ≡ p.

`con_in` implements exactly this:

- **The form of E.** The last two entries must be y and c, with c of type ≡ over y's type, and exactly one end of c is y. Otherwise it fails with "u = y refused".
- **u.** u may not mention y. Since c is the last entry, u is a term over Γ.
- **C.** C is checked as a type and may not be ⋆. It may mention c. My probe `Jd` has `C := c == c` with `p := refl(refl(x))`, and it is accepted.
- **p.** p is elaborated against C[u, refl u], checked to have exactly that type, and may not mention y or c.
- **The two heads.** J over (Γ, y, c) with type C, and J_beta over Γ with type J[Γ, u, refl u] ≡ p. Both are primitive opaque heads that are never unfolded, with `inv: false`. J_beta's type is checked as a type.

### My probes

All of these behaved as they should:

| Probe | Result |
|---|---|
| A `con` head in a coherence's type: `coh bad … : Jm(c) -> Jm(c)` | refused: "only variables and coherences may occur in a coherence's type". The sheet says (con) does not occur in Θ or A of a coherence. |
| A `con` head in a coherence's context | refused |
| p that mentions y | refused |
| u that mentions y | refused |
| Γ with a grpd mark | accepted |

**C-1 (nit).** A marked y, such as `(h : A -> B)^inv`, is refused with the message "the last entry must be c : u == y …". The refusal is right, because the sheet's E carries no marks. But it happens only because the mark's data entries change the context's shape. Give it its own message: "(con): y and c carry no marks".

## slotcell.rs

The (SLOT-coh) cell-form loop now goes through a ≡ in the type down to its base, as `check_slot_head` already does. I checked that descent in my review of PR 4052. The loop's other levels also go through cell types without reading their ends. The full type, ≡ included, is still read in the chain by `dev_ty` and L's side condition, and line 330 handles `Eqv`. So this widens (SLOT-coh) only to the ≡ form the bare head already accepts. It is sound.

## Changes to the kernel that the PR body doesn't list (C-2)

1. **`plan_contraction` in cohinv.rs.** This decides ⊢ct.
   - It now tries the greedy order, which goes through the ≡ entries in context order. If that fails, it tries the reverse order.
   - It also refuses outright when a ≡ entry is left uncontracted. Before, that case failed later, at the ⊢ps check after contraction.
   - This is sound. The sheet says every order that succeeds gives the same Θ₀ and κ, so trying a second order cannot change a result, only find one.
   - But the sheet decides ⊢ct "without search: contract a cell of the highest dimension that is left". Neither pass is that order.
   - Fix: replace the two passes with the sheet's order, or say in the code and the notes why the two passes decide the same relation.
2. **`refl` at a cell of type ≡ over ≡ is now built.** It is the coherence over (S_k, x₁ y₁ : T_k, x₂ y₂ : x₁ ≡ y₁, …, a : x_m ≡ y_m) at a ≡ a. This is an instance of (coh) over a ⊢ct context, coherence case, so it is fine.

Please list both in the PR body next to slotcell.rs.

## The canon evaluator

The redex test is now "σ ends with u[τ], refl_{u[τ]}", and it fires J_beta[τ]. That is (con-β) at J[τ, u, refl u], which is right. The `canon_ap_*` heads are now `con` heads with p = refl. The PR reports `--canon` on vignette 60 gives the same six values; I didn't rerun that.

## Not reviewed

I didn't review the betaC-at-arrow helpers behind `KLAMC_W2` in acbca.rs and aclamc.rs, about 4,800 lines. They are off by default and the corpus passes without them. They need their own review when they replace the read.
