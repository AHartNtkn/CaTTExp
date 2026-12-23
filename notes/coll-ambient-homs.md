# The fibred homs of a double comma, for the ambient (COLL): superseded by Lemma C

*2026-12-22, ledger S90. Owner "Get the groupoid core by comprehension".*

**The proof of C1–C2 that the notes keep** is Lemma C of `reviews/cores-r6-partial-answer-check-2026-12-22.md` §1A (PR 2342). Lemma C says that a map of lax commas induced by a cospan morphism, with an invertible comparison on one leg, preserves the universal cells over that leg at every level. It works for either orientation of the lax square. D(K) is a single comma in two ways, which gives both preservations, and C2 is the same argument for the collage of FK.

**Independent reading of Lemma C** (this thread, 2026-12-22): **correct.**
- *Level 1.* By (u), a universal arrow over A has an invertible B-component β and an invertible comparison. Its image has B-component vβ. Its comparison is pasted from that comparison, φ, φ⁻¹, and τ's naturality cell at β, which is invertible by (n). So the image is universal by (u).
- *Step.* By (h), the homs are commas of whiskering functors in either slot order. On homs, Φ is induced by a morphism of hom-cospans.
  - The comparison on the A-leg is built from associators and the naturality cells of φ. These are invertible because φ is an invertible transformation, so its naturality cells are invertible at every cell, by (n) applied to φ and φ⁻¹.
  - The comparison on the B-leg is τ's naturality, which is only lax. That is allowed.
  - The projection at the next level is over Hom_A, which is the leg with the invertible comparison. So the hypothesis applies.
- *C1.* Both presentations of D(K) as a single comma are equivalent to the defining limit. The extension map is, up to the associator, the map of Lemma C in each presentation, so it preserves both structures. Its restriction to K′ is Φ₁, and the free property pins it down.
- *Inputs.* (h), (u) and (n) are ambient facts, and (h) includes naturality in cospan morphisms. C3 (bimodules over Δ^op_{/[1]}) and C4 (monadicity) are citations.

So §2 of the collage answer, `conjectures/answered/invertibility-cores-exactness-r6-collage-2026-12-22.md`, is a proof in every dimension at argument level, cell case included: a k-cell is the case of maps for Z ⊗ Dᵏ. It can be cited in `collage-rule.md` §2 as a second soundness route for (COLL).

*The first proof here* (Lemma H and Proposition P, an induction specific to the extension map) was checked as correct once its orientation was fixed: the legs alternate between D and its mirror D^∨ with period 2 (PR 2342 §1A; PR 2353). It is replaced by Lemma C, which is stronger and does not depend on the orientation. Its text is in the history of this file (PR 2327, PR 2353).
