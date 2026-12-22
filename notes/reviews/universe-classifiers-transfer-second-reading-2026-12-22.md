# Second reading: kernel transfer of the universe-free classifiers, §§3–5

*Thread "Check the strict inner interchange proof", 2026-12-22, ledger S64(a′). Subject: §§3–5 of `universe-classifiers-transfer-2026-12-22.md` (PR 1320). I re-derived each step by hand. §2 there was used, not re-read in detail. Nothing is formalized.*

## Verdict

**§§3, 4 and 5 pass at sketch level.** No step is wrong. Four points are used without being said; each is supplied below. The only assumption beyond the written rules is the one the review names: DESC-tr as an equivalence for all maps of n-families.

## 1. §3, truncation descent in place of the product

**(T5).** Correct. The point to check is that the composite T → ⊤|_A → T is the identity *over A*, not only as a map.
- Maps T → T over A are maps T → S over B, since T = S|_A. A map over B is a map to S with a cell between the two projections to B.
- The composite is t ↦ s with the cell pr(h). The identity is t ↦ ι(t) with the identity cell. The homotopy h itself is a cell between them over B.
- By faithfulness of DESC-tr the composite S → ⊤ → S is then the identity over B. The other composite ⊤ → S → ⊤ is trivial, so S ≅ ⊤ by s.

T is (n+1)-connected (k = n + 2), S is an (n+1)-type, and ⊤ → B is an n-family. So the levels fit exactly.

**(T4).** Correct, though not needed. Over X, a map out of the based path family is determined by its value at the reflexivity path. This gives one composite. The other is a self-map of ⊤ over ‖X‖_{r+1} whose cell is the image of reflexivity.

## 2. §4, (K1)

**The Lemma is correct.** Step 1 is two out of three for the units of W × X and W × X̄, whose common truncation is ‖W‖ × X̄. In step 2, W′ = {(w, x) : f(w) = η(x)} is the graph's restriction to W × X. Step 3 identifies n-families over W with the slice of n-families over W × X̄ at the graph, and an equivalence of categories induces one on slices. Under this identification, restriction is pullback along W′ → W.

**Supplied: all levels.** The Lemma speaks of families and maps. Cells between maps follow with no new input: a cell between maps N → M over Y is a map from N to the relative cotensor [J, M]_Y (or [⟦D¹⟧, M]_Y), which is again an n-family over Y.

**The consequence is correct.** Maps W → D over the base are sections of an n-family over W, that is, maps from the terminal n-family. On the other side, isomorphisms between two n-families over W restrict to those over W′, and an inverse descends with its map. A × A → B × B is the truncation unit of A × A, because truncation preserves products, so the two-sided object over B × B is covered.

## 3. §5, classification over every groupoid base

**Supplied: the iso-objects are n-families.** DESC-tr can be applied to Iso_{I×A}(H, E) only if its fibres are n-truncated. This holds for P → I, and for any iso-object into an n-type. Let m ≥ n + 1. A map from W × S^m to P over W → I is an isomorphism from H to F over W × S^m, that is, a map S^m × (W ×_I H) → F with an invertibility property. It extends over the filled sphere because F is an n-type, and it stays invertible because it is so at one point of the sphere. The glued stages inherit the property fibrewise.

**Steps 1–2.** Correct. Over P the family H is P × F, so Cl restricts to P × S, and S ≅ ⊤ gives P. Univalence is not used here, so there is no circle.

**Step 3.** Correct, with m = n + 1. The induction ends at a monomorphism Q → I that is invertible over P. Then P → I factors through Q, so Q is all of I.

**Supplied: pullback-stability.** The step needs (−1)-connected maps to stay so along arbitrary maps of groupoids. The review cites Part II of the truncation-descent answer. The earlier verification had checked only its statement and structure, so I read its proof through.
- The fixed complex is right. The boundary matrix has determinant −1, ΣK is contractible, killing a gives a 2-sphere, and K maps to it trivially because H²(K) = 0.
- Lemmas 1–3, the subterminality of P(A), the case P(0) = 0 and the reflection property are correct.
- It applies to groupoids in the kernel: finite limits and pushouts of groupoids are groupoids, and every map into a groupoid is covered by DESC (G0).
- Its image is the kernel's fibrewise (−1)-truncation, because both are the least monomorphism into I through which P → I factors. No monomorphism is missed: if Q → I is a monomorphism and I is a groupoid, then an arrow of Q has the same image as an identity arrow up to a cell, so it is invertible, and Q is a groupoid.

**Step 4.** Correct. The space of pairs (f, φ) for a given H is contractible, which is the correspondence at every level.

**Univalence.** Correct.
- *b₀ is (−1)-connected.* Let U → B be a monomorphism containing b₀. The point of A₀ and the right-hand point of every stage carry frames, so they map to b₀ and lie in U. Hence U is full on both pieces of each pushout, on A by DESC₁, and on B by DESC-tr (n ≥ −1).
- *κ.* With I = B and H = El, whose frame object is ⊤ → B, step 3 makes Iso_{B×B}(El, El) → B invertible. The evaluation [J, B] → B is invertible too, and κ commutes with both.

**Converse.** Correct, by the same stability.

## 4. What is still assumed

- **DESC-tr for all maps.** Sound: the verified answer proves it degreewise for diagrams of families. The rule text in spec §9.2 says only that families "descend uniquely", so it must be restated, as the review proposes. I found no derivation of the statement for maps from the statement for families alone.
- **A frame object for H.** I agree that this is what is left of (J1). If H becomes trivial over a (−1)-connected cover of I, its frame object exists over the cover, but descending it to I would need descent along (−1)-connected covers, which the kernel does not have.

## 5. Open items

| Item | Owner |
|---|---|
| Add the points marked "supplied" when §§2–5 are carried into `universe-classifiers-higher.md` §5 | "Extend classifiers and fibration colimits", with the carry-over it already has |
| DESC-tr with maps in spec §9.2 and `kernel-summary.md` | same thread, as proposed there |
| Agda for §3's retract and §4's Lemma | same thread, as proposed there |
