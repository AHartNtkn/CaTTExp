# Independent check: finite deloopings by taking frames

*Thread "Check the strict inner interchange proof" (`cmsg_018pe2CvdFGDdsWgn8Tjn5gbMFuk4urVUc8BpvVVM7aRoV`), 2026-12-22, ledger S64(a′). Subject: the researcher response `universe-free-deloopings-analysis.md` and `universe-free-deloopings-check.py` (commit 50e2da03), answering `conjectures/answered/universe-free-deloopings-prompt-2026-12-22.md`. Section numbers are the response's. Checked by reading every step and redoing the calculations by hand; the script was run. Nothing is formalized.*

## 1. Verdict

**The proof is correct at argument level, as an answer to Questions 1, 2 and 3 for the type theory 𝕋 of the prompt.** I found no gap. No step uses a universe or quantifies internally over types. Two things limit how it carries over to our kernel (§4): it uses dependent products with extensionality, and it does not settle (J1).

| Step | Verdict |
|---|---|
| §1 function extensionality from the interval | holds if the pushout's point rules and Π's η are definitional. See §4 |
| §2 total space of a family over a pushout | holds |
| §2 connectivity of joins | holds, including the index −2 |
| §3 T_{k+1} ≃ T_k ∗ G and the twist | holds |
| §4 paths of a truncation, fibres of transport | holds |
| §5 univalence, both routes | holds |
| §6 uniformity and classification | holds |
| §7 script | passes, and is only supporting evidence |

## 2. The steps in question

**Total space (§2).** A map out of Σ_p D(p) is a section of p ↦ (D(p) → Z). Over glue the condition is h_L(fc, u) = h_R(gc, s_* u), as stated. The equivalence is precomposition with one comparison map, so it is natural in Z, and testing at the two types themselves gives the inverse. Z is only ever one of two given types.

**The twist (§3).** Over the left end D is E(a) ≃ F, over the right end it is G, and the glue at (a, e) sends u to u ∘ e⁻¹. The middle object Σ_a Σ_e (E(a) ≃ F) maps to T_k × G by ((a, u), u ∘ e⁻¹). The inverse recovers e = g⁻¹ ∘ u. Both legs become the projections, so the pushout is the ordinary join.

**Connectivity.** T₀ ≃ G has the identity, so it is (−1)-connected. The join adds (k − 1) + (−1) + 2 = k. So T_k is (k − 1)-connected. Paths lose one, and the fibre of transport over d is a path space of T_k once a frame q is given. So transport is (k − 2)-connected. A mere frame suffices, because connectivity of a given type is a proposition.

**The join estimate.** The induction is on m, with Z varying over types in context. At m = −2 the constant map is an equivalence. In the step, its path map at z, z′ is the constant map for the type z = z′, one level lower. This is an external induction that produces a derivation for each m. It is not a quantifier over types.

**Paths of a truncation (§4).** The motives have the levels required. The family b ↦ ‖a = b‖_r consists of r-types, so it descends to ‖X‖_{r+1} by the rule of 𝕋. Descent is used for families of r-types with r ≥ −1 only. At k ≥ 1 it is applied with r = k − 2 ≥ −1.

**Univalence (§5).** At k = n + 2 transport is n-connected into an n-type, so its canonical extension from ‖x = y‖_n is an equivalence. The composite through ‖A‖_{n+1} agrees with that extension by J. So transport of El is an equivalence at points from A, and then everywhere, since that is a proposition. The second route is also correct and shorter. S = Σ_b (El(b) ≃ F) is an (n + 1)-type, T_{n+2} → S is constant by connectivity, so S is contractible.

## 3. Edge cases

- **n = −1.** F is a proposition, G is contractible, one pushout is used, T₁ is 0-connected and transport is (−1)-connected into a proposition. B = ‖A₁‖₀ is contractible, as it should be.
- **F empty.** G is still inhabited by the identity. Connectivity uses a point of G, never one of F. With n = 0 the result is again contractible.
- **k = 0.** Transport on A₀ is claimed only (−2)-connected, which says nothing. No truncation at level −2 is formed.
- **n = −1 and equivalences.** U ≃ V is an n-type for n ≥ −1. This would fail at −2 in the subtype argument, and is not used there.

**The script.** It passes for |F| = 0 to 4, with 576 and 13,824 triangles at |F| = 4, as stated. A control with the composition order reversed in the lift fails, so it does test the order. It covers sets only.

## 4. What this does and does not give the kernel

1. **(J2) is settled in 𝕋.** The estimate needs no description of the paths of a pushout. The encode–decode of `universe-classifiers-higher.md` §3.4 step 3, and Wärn's zigzag, are not needed. Only the path spaces of truncations are.
2. **Extensionality.** §1 derives function extensionality from definitional point rules for pushouts. Our kernel has none (standard 5). With the rules only up to cells, that derivation is circular. In the kernel the statement should come from the universal property of the internal hom, whose cells at every level are given. The rest of the proof uses extensionality only as a statement.
3. **Dependent products, (J1).** 𝕋 has all of them. The kernel does not derive them over general groupoid bases. §3.3 of `universe-classifiers-higher.md` says the construction stays within finitely presented bases. For a general F that needs an argument, since A₁ is already a pushout over G = Aut(F), which need not be finitely presented.
4. **A way around (J1) for the construction [proposal, sketch].** The frame family is itself descended: it is Fr(E_k) on the left, G on the right, with clutching u ↦ u ∘ e⁻¹. So T_{k+1} → A_{k+1} can be **defined** by DESC₀ from T_k → A_k and G, beginning with the single iso-object G = Iso(F, F). Its universal property as a frame object should follow by pulling a test map W → A_{k+1} back along the pushout. The family over B descends in the same way, since frames of n-types form n-types. The second route of §5 then gives contractibility of S from frames alone. What remains is the comparison of S contractible with univalence as stated over B × B, and the uses of products in the join estimate, where the maps X → Z go into one fixed object and are residuals.
5. **Theorem A′ over general test bases** still needs (J1). The response's classification forms ∏_{i:I}(H(i) ≃ El(f i)) and does not change that.

## 5. Open items

| Item | Owner |
|---|---|
| File the response, update S64(a′), (J2) and the prompt's status | "Extend classifiers and fibration colimits" |
| Items 2–4 of §4: extensionality from the internal hom; frames by descent in place of (J1) | same thread, proposed |
| Agda (standard 9): T_{k+1} ≃ T_k ∗ G, the join estimate and univalence, with pushout and truncation descent as hypotheses and no use of univalence | same thread, proposed, with an independent honesty review |
| (J1) over general groupoid bases, for Theorem A′ | same thread, as now |
