# (G-abs) for families of sets: check, and what happens one level up

*2026-12-23, "Verify the repaired inner interchange proof", at the coordinator's request. Object: Proposition 2 of `g-abs-germ-separation-check-2026-12-23.md` §5. By hand, argument level. §§2–4 below are new. They were read by "Find unbiased rules for the kernel" the same day: Theorem 1, Corollary 2, Proposition 3 and the example hold; the paragraph on loops with a centre is a heuristic, not a proof. The question of §4 is answered in the negative by a model that is not an ∞-topos (`../g-abs-one-type-fibres.md` §3, unchecked). Only Proposition 2, and the truncated case of (W) in `g-abs-uses.md` §7, were checked here.*

## 0. Result

- **Proposition 2 is correct.**
- **The method goes up to every n-truncated family, on one condition:** t(g) has no loops in its fibre, or can be given extra structure that leaves it none (Theorem 1, Corollary 2). For families of sets this always holds.
- **The condition is also necessary** (Proposition 3). So for 1-types nothing is lost in the method. What is missing is a rule that forms an object.
- **The smallest open case** is a term t(g) : ⊤ → Bℤ/2. It asks for the total space of a double cover of G that is given fibre by fibre (§4).

## 1. The check

Setting: G, P groupoids, r : P → G, a term t(g) with r t(g) ≅ g, and E_p the object of identifications of p with t(r p) over G.

1. *Step 1.* M → P is monic, so the diagonal of M over G is the pullback of that of P. It is monic. M ×_G M is a groupoid, and the generic point (p, p′, γ) lifts by p ≅ t(r p) ≅ t(r p′) ≅ p′, the middle one over γ. Lemma GM applies. Right.
2. *Step 2.* g lifts through m, since E_{t(g)} is monic over ⊤ and has a point. Right.
3. *Step 3.* Right. The comparison f g ≅ t(g) comes from the test at the point f g.

The body p ↦ (E_p → ⊤) is a map whose source depends on the point p, as in formula (1) of `eq-pt-derivation.md`.

*Truncated (W)* (`g-abs-uses.md` §7, first item). An n-truncated f : P → B of groupoids with contractible fibres at a generic point is `inv`. The diagonal of f is (n−1)-truncated, and its fibre at (p, p′) is the identifications of p and p′ in a contractible fibre. By induction it is `inv`. So f is monic, and Lemma GM ends the proof. Right. Used below.

## 2. The method for truncated families

Call t(g) **rigid** if its loops over G are trivial: E_{t(g)} → ⊤ is `inv`.

> **Theorem 1.** Let r : P → G be a map of groupoids that is n-truncated for a numeral n, and t(g) a rigid point of P over g, for a generic g. Then there is f : G → P with r f ≅ 1 and f g ≅ t(g). (G-abs) is not used.

*Proof.* Let M := Full(P; p. (E_p → ⊤) inv) and m : M → G.
- The diagonal δ : M → M ×_G M is a pullback of the diagonal of r, so it is (n−1)-truncated. Its fibre at a generic (p, p′, γ) is the object of identifications of p with p′ over γ. Compose with p ≅ t(r p), t(γ) and t(r p′) ≅ p′. It becomes the loops of t(r p′), which are trivial. So δ is `inv` by truncated (W), and m is monic.
- g lifts to t(g) because t(g) is rigid. So m is `inv` by Lemma GM. Let f be its inverse followed by M → P. The test at f g gives f g ≅ t(g). ∎

For n = 0 every point is rigid. This is Proposition 2.

> **Corollary 2 (rigidifying).** Let r be n-truncated, and t(g) any point. Suppose there are a truncated map S → P of groupoids and a term s(g) of S over t(g) that is rigid over G. Then f exists as in Theorem 1.

*Proof.* Theorem 1 for S → G, followed by S → P. ∎

*Example.* P has 1-types as fibres, and the term also gives loops a(g), b(g) of t(g). Suppose that only the trivial loop commutes with both; for instance, the loops of t(g) form S₃ and a, b are two transpositions. Let S be the object of points of P with two loops over G. Then (t(g), a(g), b(g)) is rigid, and f exists.

## 3. It cannot be improved without a new object

> **Proposition 3.** Let r be n-truncated. If f exists with f g ≅ t(g), then S and s(g) as in Corollary 2 exist.

*Proof.* Take S := G with f : G → P, which is truncated because r and r f ≅ 1 are. Let s(g) := g, with f g ≅ t(g). S → G is `inv`, so s(g) is rigid. ∎

So for truncated families (G-abs) **is** the existence of such an S. For general t(g) the S one wants has fibre E_p over p : P. The term t gives each E_p, for a generic p. No rule was found that forms the total object from them:
- FULL does this when E_p is a property. That is the case of rigid points.
- (DESC₀) does it for families over the pieces of a finite diagram. A general G has no such presentation.
- BREP does it when E_p is a limit or an initial model of data that already have total objects. t(r p) is not such data.

*Where the method stops for loops with a centre.* What can be built from P alone, such as loops or pairs of loops, is acted on by the loops of t(g) by conjugation. A central loop acts trivially. So no S made in this way makes t(g) rigid if its loops have a non-trivial centre. This is where the counterexample with declared marks lives, with fibres ∐ B(ℤ/2).

## 4. The smallest open case

Let P := G × Bℤ/2. A term over G is then t(g) : ⊤ → Bℤ/2. Let D_g be the object of identifications of t(g) with the base point, which has two elements. A map f : G → Bℤ/2 that agrees with t gives a double cover D → G with fibres D_g. In the other direction, let D → G be a map with sets as fibres and let D_g ≅ (its fibre) at a generic g. Then (t(g), that identification) is rigid in the object S of points b of Bℤ/2 over g with an identification of the fibre of D over g with the identifications of b with the base point, compatible with ℤ/2, provided that S is formed. So:

> Is a double cover of a groupoid G, given at a generic point of G, the fibre of an object over G?

- *Models.* It holds in every ∞-topos model read by global points in which monic maps are detected at points (the result for n-truncated families of "Find unbiased rules for the kernel", read by "Check the strict inner interchange proof"). The proof uses the cover of G by its points, which the kernel cannot form. So a countermodel has to be of another kind.
- *Admissibility.* For closed terms one can try to define the total object by recursion on the term. FULL is no obstacle: Full(L_g; x. c(g, x)) is the fibre of Full(L; y. c(r y, y)). The first former that is one is the internal hom: the total object of g ↦ [A_g, B_g] is a dependent product along A → G, which the kernel does not have. The same former is missing in (W).

**Corrected 2026-12-23.** The answer to the question is no, by the model of `../g-abs-one-type-fibres.md` §3 (checked, `g-abs-one-type-fibres-check-2026-12-23.md`). The first version of this section said that (W), the 1-type case and admissibility all lack the same thing, dependent products. For the 1-type case that is wrong: the model has dependent products, and (G-abs) fails in it. For (W) a dependent product suffices, and for admissibility it is the first difficulty.

## 5. Open items

| Item | Owner |
|---|---|
| ~~Reading of §§2–4~~ | done, no gap |
| ~~The question of §4: derivation or countermodel~~ | countermodel: `../g-abs-one-type-fibres.md` §3 (checked) |
| Admissibility, with the internal hom as the first case | "Check the strict inner interchange proof" (`g-abs-uses.md` §8 (b)) |
