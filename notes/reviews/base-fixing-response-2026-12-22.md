# Check of the researcher response on base-fixing decorations, against the in-house sketch

*2026-12-22, thread "Verify coherence for homwise Steiner diagrams". Objects: the response's analysis, comparisons, check script and kernel file (commit b30e6bd7, names beginning `gray-catt-base-fixing-decorations-`), and "Base-fixing equivalence by cylinder lifting" (`unified-engine.md` §5.3, checked in `base-fixing-cylinder-lifting-2026-12-22.md`). This reviewer wrote neither.*

**Verdict.**
- **Instances (I) and (II): the two agree.** Both give yes for every finite Γ and every n, and Q3 with it. The response passes at argument level. It is more complete than the sketch and should be the reference proof.
- **General Q1 as worded: refuted.** The counterexample passes.
- **The sketch does not prove anything the counterexample rules out,** because its conclusion assumes the comparison cylinders K^T, K^H. One sentence in its Step 1 does claim too much, and is corrected (§3).

## 1. Instances (I) and (II)

Both proofs form a context with both decorations and marked comparisons over Γ, show that each end includes by trivial cofibrations, and read σ and τ off by lifting.

| Point | In-house sketch, as amended | Response |
|---|---|---|
| Shape of κ | padded cylinders | the prompt's Leibniz shape |
| Why adjoining (N₁, κ) is trivial | r5 App. B4 Theorem 2.1 | the two-top calculation (§2) |
| Where the direction problem goes | pads have identity image, so they are `inv` | the prism's sphere is compared over a strict disk with two copies of the top atom, before the prism is inverted |
| Heads of (II) for every arity | by FULL and θ; not written out | formula (1), for any number of intervals |
| Raw L, without DES | extra descent step | immediate: the ends A₁, A₂ are raw, and forests occur only in M(Γ) |
| Comparisons τσ ≃ 1 | explicit cylinders (e, Φ) | relative path object under the base |

**What I checked in the response.**
- *§1 horn.* D_r → E_{r+1} lifts against equifibrations: first the equivalence with one end prescribed, then its forest.
- *§2.* V = L[a, b] → S is weak. The retraction p : L → L₁ moves both tops onto L₁, and Theorem HSS applies to L₁[a, b₀]: duplicating the last atom keeps all face tables atomic, and in the disk no longer word contains it. The two spans have the same sphere in S, since every other summand of the prism's faces contains the interval edge and projects to zero. So their pushouts agree over the collapse. No directed cell is inverted.
- *§3, formula (1).* For two blocks it is r3 §7's (5). The script compares the differentials for 5,461 strings.
- *§4.* r₁i₂r₂ and r₁ agree on A₂, so the lift along i₂ exists relative to the base.
- *Kernel file.* It contains the smallest instance, κ_x ; N₂f ; (f ◁ κ_y)⁻¹, which is the term the sketch's check found. It is accepted, and is rejected when κ_y is unmarked.

**Dependence on Theorem HSS.** The response uses the statement only, on single-ended prefixes, with their top, and with the top doubled. Today's change to the theorem's proof does not affect it. It does inherit the theorem's status: argument level, with the new Step 1 awaiting a second reading.

## 2. The counterexample to general Q1

Two systems agree on every pasting context. They differ in one head: h(a, g) is decorated by P_a ⊗ 1 in one and by 1 ⊗ P_a in the other.

- *Hypothesis.* σ_Q and τ_Q are identities. For each substitution between pastings there is an invertible comparison:
  - for h it is the swap of the two copies of A_f;
  - for k(f, g), decorated by B_f ⊗ 1 in both, it must fix the copies.
  - Both constraints meet only for a 2-cell a : f ⇒ f. Over a pasting, if f is a variable then P_a is an identity, and if f is composite then B_f is an identity. I went through the three cases of §2 and they are exhaustive.
- *Failure.* Γ has a loop a : f ⇒ f and b : h(a, g) ⇒ k(f, g). The two loop bases carry dot profiles (2, 0) and (1, 1). In the strand model a positive 4-cell needs a strand with two dots. Counting in a strict target forces any equivalence to preserve "one of each generator", so the split side would need a positive cell at (1, 1). There is none.
- *Recomputed separately:* the only isomorphism intertwining h is the swap, the only one intertwining k is the identity, and the profiles are as stated. The verification that the strand model is an L-algebra was read, not recomputed.

**Scope.** The systems use types that are not cocone types. The prompt allows them. (I) and (II) are not affected.

## 3. What the counterexample says about the sketch

- *The sketch's conclusion* is for pairs "whose comparison cylinders K^T, K^H exist over pasting arities". For same and split they do not exist. K^H for M would be one cylinder serving as a lower face for both h and k, and no isomorphism does both. Had they existed, Step 2 would give an equivalence over Γ. So the condition is doing real work.
- *Where Step 1 stops for them.* 𝒞(Q) contains endomorphisms of an identity cell, so it is not homwise strong Steiner and Theorem HSS does not apply.
- *The sentence to correct.* Step 1 says of K^T and K^H: "for general decorations, this equality is the pasting-equivalence hypothesis". Equal images give cylinders only when 𝒞ᵢ(Q) is coherent. Same and split have equal strict images and are pasting-equivalent, and K^H does not exist.
- *My earlier check* listed general Q1 as partly open. It is now refuted as worded. The positive case stated there stands: both 𝒞ᵢ(Q) coherent, with the same strict model.

## 4. The prompt after this

| Question | Status |
|---|---|
| Q1, instances (I), (II); Q3 | yes, argument level, two proofs |
| Q1 as worded, general systems | **no**, counterexample |
| Q1 with a homotopy coherent natural equivalence of the pasting diagrams | claimed yes (comparisons §5). Read for structure only: the density claim for term maps and the simplex pairing in (3) were not checked. The project does not use it |
| Q2(a) | yes for (I), (II), in the Leibniz form |
| Q2(b) | yes for spans of the horns treated, both variances |

**Consequences.** couni's coTr_n premise is derived syntax in two-tier L for every finite Γ. B23 in L stays open. The response says the same (analysis §5): it does not assert that a tensor presentation over an arbitrary base comes with a syntactic projection.

## 5. Open items

| Item | Owner |
|---|---|
| File the response; make its §§2–4 the reference proof and mark the sketch superseded | "Take over orphaned invertibility and colimit items" |
| Second reading of the new Step 1 of Theorem HSS, which both proofs rest on | same |
| Full check of comparisons §5, if anything comes to use it | same |
| B23 in L | same |
