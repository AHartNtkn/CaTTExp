# When is a lax construction indistinguishable from its strict counterpart? Locality for Gray-to-cartesian and lax-to-strict comparisons

*A self-contained problem. §2 lists what is known; those results are not re-asked. One earlier answer is cited at a permanent link as [GC]: <https://github.com/AHartNtkn/CaTTExp/blob/1968fff73dbc924ad2d439a0f03c0eafca90fe32/notes/conjectures/answered/gray-cartesian-local-targets-2026-11-21.md> (problem statement, then Researcher Response 1).*

## 1. Setting

- **Cat_ω** is the ∞-category of (∞, ω)-categories, in Campion's inductive model or his coinductively complete model (arXiv 2311.00205, Examples 1.29, 1.34). If an answer depends on the model, say so. Cat_k ⊂ Cat_ω is the full subcategory of (∞, k)-categories (all cells above dimension k invertible), with reflector τ_k. S = Cat_0 is the ∞-category of spaces.
- **⊗** is Campion's Gray tensor on Cat_ω. It is closed on both sides and its unit is the terminal object pt. **×** is the cartesian product. **κ_{A,W} : A ⊗ W → A × W** is the canonical comparison, built from A ⊗ W → A ⊗ pt ≃ A and A ⊗ W → pt ⊗ W ≃ W.
- For a map c : X → Y, an object B is **c-local** if c* : Map(Y, B) → Map(X, B) is an equivalence.
- **Marked lax limits.** For a finite computad J, a diagram D : J → Cat_ω (in the lax sense: a lax functor out of the free ω-category on J, or equivalently a strict functor out of its lax resolution) and a set M of positive-dimensional generators of J, lim^M D is the lax limit in which the cone cells at generators in M are required invertible. For M ⊆ M′ there is a comparison lim^{M′} D → lim^M D. Lax cotensors C^W are the case of a constant diagram.

## 2. What is known

1. ([GC]) B is κ_{A,W}-local for all A, W exactly when B ∈ Cat_1. This uses that τ₁ is strong monoidal for ⊗ and preserves finite products (Campion Thm 3.14, Cor. 3.15; Goldthorpe arXiv 2307.00442, Lemma 3.0.3), and that τ_k(A ⊗ W) ≃ τ_kA ⊗_k τ_kW for every k.
2. κ_{A,W} is an equivalence whenever A ∈ S or W ∈ S. Proof: S ⊂ Cat_ω is left adjoint to the core, so A ≃ colim_A pt in Cat_ω. Both – ⊗ W and – × W preserve colimits, and κ_{pt,W} is the unitor. So κ_{A,W} ≃ colim_A κ_{pt,W}. The case W ∈ S is the mirror case.
3. κ_{D¹,D¹} is not an equivalence: its source is the lax square, and τ₂ of it is still the lax square.
4. Comparisons between colimits with different markings are τ_{k−1}-equivalences whenever k is at most the least dimension of the newly marked generators, because τ_{k−1} is a left adjoint and the reflected cocone cells are invertible.
5. Comparisons between limits of different laxness are not τ₀-equivalences in general. For the cospan pt →⁰ D¹ ←¹ pt, with D¹ = {0 → 1}, the lax limit is pt and the pseudo and strict limits are ∅. Bool is not local for ∅ → pt.

## 3. Questions

**Q1 (main).** Determine exactly the class of triples (A, W, B) in Cat_ω for which B is κ_{A,W}-local. In particular:
- (a) For a fixed A, is "κ_{A,W} is an equivalence for every W" equivalent to A ∈ S?
- (b) For fixed A and W, is the class of κ_{A,W}-local objects the full subcategory of objects local for τ_j(κ_{A,W}) for some j, depending on the dimensions in which A and W fail to be groupoids? For example, is every B ∈ Cat_k local for κ_{A,W} when A ∈ Cat_j and W ∈ Cat_l with some explicit relation between j, l and k?
- (c) Is there a natural uniform statement, for example in terms of the dimension of the cells that κ_{A,W} collapses, that contains 1, 2 and 3 as special cases?

**Q2 (main).** For every finite computad J, every pair of markings M ⊆ M′ and every k ≥ 0, characterize when τ_k(lim^{M′} D → lim^M D) is an equivalence for every diagram D. Equivalently, give the largest class of targets B that are local for all of these comparisons at a given (J, M, M′). For which (J, M, M′) does it contain the discrete objects? The same question for lax cotensors C^{W, M′} → C^{W, M}.

**Q3 (main).** Products are the only finite limits that have a lax counterpart with a left-adjoint universal property, namely the Gray tensor, which comes with a comparison to the limit that τ₁ inverts. Is there such a counterpart for other finite limit shapes? That is, for a finite computad J, a construction G_J(D), defined as a colimit of Gray tensors of the D_v, with a natural comparison G_J(D) → lim D inverted by τ_k for some k. For pullbacks, does τ₁ preserve pullbacks? If not, give a counterexample and the largest class of pullbacks it preserves.

**Q4 (fallback, only if Q1–Q3 are out of reach).** Q1(a), and Q1(b) for A, W ∈ Cat_1.

## 4. What counts as a solution

Proofs at the level of [GC], with precise citations for facts about Campion's Gray tensor and the truncation functors, or explicit counterexamples.

## 5. Literature

Searched 2026-12-14. Campion, *The Gray tensor product of (∞, n)-categories*, arXiv 2311.00205. Goldthorpe, arXiv 2307.00442. Loubaton, *Categorical theory of (∞, ω)-categories*, arXiv 2406.05425 (lax (co)limits, Gray tensor). Gepner–Heine, arXiv 2510.10504 (oriented ∞-categories). Ara–Maltsiniotis, arXiv 1607.00668 (strict Gray tensor, lax comma objects). None of these states the locality classes asked for.
