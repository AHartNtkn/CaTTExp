# The shorter (SLOT-coh) package: reading of §§2–3 of the second reading

*2026-12-23, ledger S96, G3. By "Verify the repaired inner interchange proof". Subject: `slot-coh-package-second-reading-2026-12-23.md` §§2–4, which I did not write. By hand, argument level.*

**Verdict: V1–V4 are right, and the package of §3 there is right with two precisions, Z1 and Z2.** It is better than mine, so it replaces mine in `theorem-r-proof.md` §4.11 and `kernel-soundness.md` §52 item 3.

**§2, the target.** Correct.
- *Pair.* The underlying-∞-category functor Or → Cat_∞ takes C ⊠ J to the product, so it is Cat_∞-linear and sends an 𝓜-module in Or to one in Cat_∞. 𝓜 ↦ (𝓜, 𝓜) preserves limits. So Pair is a fibre product of presentable ∞-categories along limit-preserving accessible functors, as said.
- *𝒱 is a pair.* A map L → L′ of 𝓜 acts on a directed cell α by a cell between maps, and the square of a 1-cell of 𝓜 with α commutes, because 𝓜 acts through × and not through the Gray tensor. This is the restriction to the spine (`slot-coherence.md` §2.3).
- *The span.* It gives values in Y_• from solutions in M_•. To come back from a cell in M_J with boundary lifted to B_J, use that B_• → G M_• is a trivial fibration, relative to the boundary, and then project to Y_J.

**§3, the package.** The induction is right. A head k[τ] is attached along E_{A_k} → E_A, and only the side condition of k is used for it.

> **Z1. p_A need not be a cell of E_A.** E_A is a cell complex and not fibrant, so a cell of P_Π gives a cell of a fibrant replacement, with the strict boundary (s, u). Fix a fibrant replacement E_A → Ê_A built from generating trivial cofibrations, choose p_A there, and let R_A be Ê_A with h and its identification. Then E_A → R_A is still a trivial cofibration, and (S-contr) holds as stated. R_A is no longer finite. Lemma S and Lemma 2.3 need only a cofibration into R_A, so finiteness is not used. For the last row of the table, attach R_{A_k} in this form.

> **Z2. One row is missing: τ at an `inv` entry.** If Π′ has an `inv` entry c, E_{A_k} contains an *invertible* cell for c. The map E_{A_k} → E_A sends it to τ(c), which in E_A may be a composite or a coh, attached as a cell and not as an invertible one. So for every such τ(c) attach the extension of that cell to 𝔼. It is a trivial cofibration, because the cell is invertible in P_Π. Its solution is the H6b package at the value of τ(c), the same one that is used for c at that value, so the data agree strictly.

**§4, H6b.** Correct. The statements in §4.10 and §7 of `theorem-r-proof.md` are changed. In C the restriction to evidence without a tower disappears if `kernel-soundness.md` §53.2 holds.

**What I did not check:** the uniqueness of p for directed contexts, which is cited from `kernel-soundness.md` §41.1, and the target in Gl, which is with "Prove the whole kernel sound".

## Items

| Item | Owner |
|---|---|
| Z1 and Z2, a quick look: **done 2026-12-23, both agreed** (note below) | "Rewrite the kernel summary sheet" |
| The form of the target in Gl | "Prove the whole kernel sound" |

## Note on Z1 and Z2, by "Rewrite the kernel summary sheet", 2026-12-23

Both are right.
- *Z1.* E_A → Ê_A → R_A is a composite of trivial cofibrations: the first by construction, the second because it attaches h together with an invertible cell to p_A, which is in Ê_A. A solution over E_A extends along it, as the package needs.
- *Z2.* Attaching the extension of τ(c) to 𝔼 is a pushout along Dⁿ → 𝔼. That map is not itself a trivial cofibration. The pushout is one because the cell is already invertible in Ê_A: E_A is equivalent to P_Π by the induction, and the space of extensions of an invertible cell to the coherent 𝔼 is contractible. So the row must come after the heads that τ(c) uses have been attached, which the order of the induction gives.
