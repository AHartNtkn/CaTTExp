# Reading: Whitehead by coinduction on maps, and what it means for assumption 10 (2026-12-23)

*Thread "Check the strict inner interchange proof", at the coordinator's request. It reads two notes that Anthony added in commit 637bf75c: [`whitehead-by-coinduction.md`](../conjectures/outbox/whitehead-by-coinduction.md), the proposal, and [`whitehead-finite-families.md`](../conjectures/outbox/whitehead-finite-families.md), the proofs. By hand. The question about the evaluator belongs to "Prove the whole kernel sound" and is not read here.*

## 0. Verdict

| Point | Verdict |
|---|---|
| §2, the diagonal calculation | **holds**, with one step to add (D-1) |
| §3, the family indexed by words | **holds**: its signature is a first signature by the sheet's table |
| §4, (detection) ⇒ Whitehead and cube detection | **holds** |
| §5, the converse | **holds** |
| (detection) fails in the model of parametrised spectra | **holds** |
| (detection) is true in the reference model | **holds** |
| Decision | the form of §3 is on the sheet as **(fill)** (§6) |

So over the other rules, **(detection) ⇔ (cubes) and Whitehead for groupoids (W)**.

**As a design** (§4): the case for Whitehead is now better than I had judged in [`whitehead-and-cells.md`](../whitehead-and-cells.md) §5, and I change that assessment. There I looked at (W) as one more rule. Here it comes by a better statement of a rule we have, with the same number of assumptions. I recommend adopting that change if the evaluator can be settled. There is a second form with the same strength (§3), closer to the present (cubes) and with less evidence to give. The two should be compared before either goes on the sheet.

## 1. The proofs

**§2, the diagonal.** Let h satisfy the hypothesis H on homotopy groups.
- π₀(D g) is an isomorphism if g is injective on components and surjective on π₁ at each point. The first projection is a left inverse of D g. For (u, v, t) with t : g(u) ≡ g(v) one gets r : u ≡ v, then a loop l at u whose image is t followed by the inverse of g(r). Then l followed by r goes to t. ✓ All choices are inside a proof of mere existence, and the goal is one. ✓
- Ωⁿ keeps pullbacks, so Ωⁿ(D h) ≃ D(Ωⁿ h). ✓
- **D-1.** For n ≥ 1 the calculation is used at g = Ωⁿ(h, x). It needs surjectivity on π₁ at *every* point u of ΩⁿX, and H gives it at the constant loop only. *To add:* composition with u is an equivalence of ΩⁿX that takes the constant loop to u. It commutes with Ωⁿh and composition with h(u). So all points are alike.
- *n a variable:* the spheres are one first structure over ℕ, and only π₀ is applied. ✓

**§3, the signature.** Carriers E and B over the set L of words, and p : E → B. I went through the entries with the table of places.

| Entry | Ends in | Sources | Allowed |
|---|---|---|---|
| p, over the grade | B | E | yes |
| X → E, Y → B, over the empty word | E, B | fixed | yes |
| E/I → E, B/I → B, over a | E, B | the residual ∀(W, I ▸ E): the carrier is in the target of a last signature, I is fixed | yes |
| E → E, E ×_B E → B, over d | E, B | the pullback ∀(W; two legs to E; a cell between maps to B). Both carriers are in targets | yes |
| three cells of type ≡ | B | X, E/I, E | yes |

- The cell inside the pullback uses the entry p. The condition is about types only, and "the terms u and v are any terms". ✓ So "dependency on p" is no obstacle.
- The grades are terms over the earlier entries: the grade on E/I is E/I → L/I ≃ L, since L is a groupoid. ✓
- The entries say exactly that p is an algebra of F(u) = f ⊔ A u ⊔ D u on arrows over L. So the structure map F(p) → p of the first one is invertible, by the usual argument. ✓ Over L ≃ ⊤ ⊔ L ⊔ L this gives p_e ≃ f, p_{a w} ≃ A(p_w), p_{d w} ≃ D(p_w), and A p and D p are the restrictions of p to two summands. So these squares are cartesian. ✓

No universe and no recursion with objects as values is used.

**§4.**
- *Whitehead.* H and "is a groupoid" hold at f, are unchanged by A, since Z/I ≃ Z for a groupoid, and pass to D by §2. They are properties, so recursion on L gives them for all words at once. Relative images are stable under pullback, so the covers combine to one over L. ✓
- *Cube detection.* C_k(A g) ≃ C_{k+1}(g), by currying the last I, and C_k(D g) ≃ D(C_k g). ✓ So Inv(Cube) passes to all words, and at k = 0 it gives covers. (W) is not used. ✓

**§5.** Let g := Cube(p).
- C_{k+1}(p) = C_k(A p) is a pullback of C_k(p). So all C_k(p) are covers. D g ≼ g, since Core and the cotensors keep pullbacks. ✓
- If u is a cover with D u ≼ u, then π₀(u) is an isomorphism: a path between images lifts merely, since D u is a cover. ✓
- Ωu is the pullback of D u along t ↦ (x, x, t). So Ωⁿ(g, x) ≼ g for all n, by recursion on actual squares, which form a family over ℕ. ✓ Hence H(g), so Inv(g) by (W), and Inv(p) by (cubes). ✓

**The models.**
- *Parametrised spectra.* Let X := (⊤, E) with E ≠ 0. All iterated diagonals of X → ⊤ have fibres (⊤, Σ⁻ⁿE), whose (−1)-truncation is ⊤. So all are covers, and their sum p over ℕ is one. A p ≃ p, as these are groupoids, and D p ≼ p. But p is not invertible at n = 0. So (detection) fails there. All other rules and (cubes) hold (`whitehead-and-cells.md`, Proposition 1). ✓ More generally (detection) holds in 𝒱_𝔛 iff 𝔛 is hypercomplete.
- *Marked cells, 𝒩.* (W) holds and (cubes) fails, so (detection) fails. ✓
- *Cat_ω.* Every sphere in a fibre of C_k(p) has a filling, so C_k(p) is an equivalence of spaces. ✓ The coinductive model is a full part of Cat_ω, closed under what the rule mentions, so it holds there too.

*Both tests are needed,* as the note says: two points over one pass without D, and {0, 1} → I passes without A. *A single test on arrows does not do.* Ask for lifts of arrows between given ends, (E × E) ×_{B × B} (B/I), in place of A and D. Then the walking coinductive equivalence → ⊤ passes, and that is not an equivalence in Cat_ω. So comparing two lifts by ≡, and not by an arrow, is right.

## 2. Compared with the present rule

```
(cubes)       i : Inv(Cube(f))                                                    ⟹  Inv(f)
(detection)   i : Cover(Core p),   a square A p ≼ p,   a square D p ≼ p           ⟹  Inv(p)
```

| | (cubes) | (detection) |
|---|---|---|
| Definitions it needs | the family Q of cubes, [Q, X], Cube | Cover (a relative truncation), base change |
| Entries of evidence | 2, the inverse of one map | 12: 2 for the cover, 5 for each square |
| An index over ℕ in the rule | yes | no |
| How it is used on a map f | directly | through the family of words over f, a library construction |
| Strength | cubes | cubes and (W) |

So (detection) is a shorter *idea* and a longer *premise*. Its idea is the better one: *an equivalence is a map for which every problem has a solution, where to lift an arrow and to compare two solutions are again problems.* (cubes) says that an object is made of its cells, and then takes the groupoid of cells in each dimension as known.

## 3. A second form with the same strength

Let S be the family of spheres over ℕ with S₀ = ∅ and S_{n+1} the suspension of S_n with invertible cells. For g : G → H of groupoids, let gap_n(g) : G → G^{S_n} ×_{H^{S_n}} H send x to the constant sphere at x with its filling g(x). Its target consists of the points of H with a sphere of lifts.

> **Lemma 1.** gap_0(g) = g and gap_{n+1}(g) ≃ gap_n(D g). So gap_n(g) ≃ Dⁿg.

*Proof.* A map from the suspension of S to G is a pair x, y of points with a map S → (x ≡ y). With a filling in H it is a point (x, y, t : g x ≡ g y) of the target of D g, with an S of lifts of it along D g. ∎

```
(lifting)     i : Cover( the maps gap_n(C_k f), for all k and n )                 ⟹  Inv(f)
```
In words: *f is an equivalence if every cube of Y with a sphere of lifts to X has merely a filling of the sphere.* The premise is one map of groupoids over ℕ × ℕ.

> **Proposition 2.** Over the other rules, (lifting) ⇔ (detection).

*Proof.* By Lemma 1 the premise says that Dⁿ(C_k f) is a cover for all k and n.
- *(lifting) gives (cubes) and (W).* If Cube(f) is invertible, so are its diagonals, and they are covers. If f is a map of groupoids with H, then C_k f ≃ f, and all Dⁿf are covers by §2 of the companion.
- *(cubes) and (W) give (lifting).* If all Dⁿ(C_k f) are covers, then C_k f is an isomorphism on all homotopy groups, by step 2 of §5 there. So Inv(Cube(f)) by (W), and Inv(f) by (cubes). ∎

It keeps the family Q and adds S. It needs 2 entries of evidence and applies to f directly. It is the definition of a weak equivalence of ω-categories by lifting of cells, with cells of both types. (detection) has no index, and asks for more evidence.

## 4. As a design, under standard 14

**What it adds.** Exactly (W). Of the lists that is one row, F11. H3, which had seemed to need it, does not ([`opetopic-types-without-truncation.md`](../opetopic-types-without-truncation.md), read). So the gain is one theorem and what users get from it: a map can be tested on homotopy groups with no bound on the degree given first.

**Is F11 a result we want?** I had answered this too quickly. In `whitehead-and-cells.md` §5 I gave two reasons against (W).
1. *"No row needs it but F11 itself."* This is true. But F11 is a standard theorem of ordinary mathematics, and it is on the list because we want such theorems. It is weak evidence, not none.
2. *"It would remove the models over a topos in which it fails."* By standard 14 a nonstandard model does not count, in either direction. The aim is a language for the ω-category of ω-categories, and (W) is true there. This reason I withdraw.

**Is it a special case of a better rule, or the better rule?** It is the better one of the two. The reason to assume (cubes) is that an ω-category has nothing besides its cells. That reason covers cells of type ≡ as much as those of type →. (cubes) covers only half of it: it is silent on groupoids. So to accept (cubes) and refuse (W) is to stop halfway, with no reason from the aim.

**What it costs.**
- *The evaluator.* From a cover one gets no chosen lift. This is open, and it is the point that decides. If no terminating clause is found, the kernel would lose a property it has for the sake of one theorem, and then I would not adopt it.
- *The proofs about the kernel* that treat assumption 10 have to be redone for the new premise: gluing, conservativity, the checker, Rocq. (cubes) stays as a derived rule, so no use of it changes.
- *Length.* See the table in §2.

**Not an argument for it:** "this can not be derived". And (W) as a separate twelfth rule beside (cubes) stays a bad idea.

**Recommendation.** Replace (cubes) by (detection) or (lifting), on the condition that evaluation is settled. Until then the sheet stays as it is. Between the two forms I lean to (lifting) for the checker, since its evidence is one inverse and the rest of the sheet's text on cubes stays. (detection) is the better explanation, and it is then derived. If the evaluator works with one form and not the other, that decides.

## 6. The decision, and the text on the sheet

*Added the same day.* The evaluation question is settled at argument level ([`whitehead-by-coinduction-soundness-canonicity-2026-12-23.md`](whitehead-by-coinduction-soundness-canonicity-2026-12-23.md)), and §3 is read ([`lifting-form-of-detection-reading-2026-12-23.md`](lifting-form-of-detection-reading-2026-12-23.md)). So the condition of §4 is met, and assumption 10 is now **(fill)**: the form (lifting) of §3, under a name that does not clash with (lift). (cubes), Whitehead's theorem and (detection) are derived from it.

**My reading of §§3 and 5 of the evaluation note.** They hold.
- *Points of an image.* Im has the point entry η and a cell of type ≡, so its closed points are the η(g), and the label is a lift.
- *The square, k = 2.* The two identifications ψ₀ and θ₀ of a corner both lie over the same identification of images. That is what a lift along D² needs. *(Corrected: only up to a 2-cell, T-1 of [`whitehead-evaluation-independent-reading-2026-12-23.md`](whitehead-evaluation-independent-reading-2026-12-23.md). It does not matter, since §3.1 of the evaluation note replaces this tower, and that reading finds that §3.1 holds in every dimension.)* Each corner θ_v is fixed before the edges are treated, so the corrections of two edges that meet do not interfere.
- *Termination.* No premise mentions the inverse that is computed, and the calls go down in dimension.
- **E-1, to add.** Closed cells of B of type ≡ need a clause too: for a path b ≡ b′ between points with lifts e and e′, take σ at the sphere (e, e′) over it, and for cells of type ≡ of dimension m, σ at S_m. With (fill) this is the same clause at another j. For cubes of paths take both indices.

**The three repairs of the reading of §3.**
- **G-1.** For Dⁿg with n a variable, use the first structure of §3 of the companion with the constructor d only. It gives one map p over ℕ with p₀ ≃ g and p_{m+1} ≃ D(p_m). Then prove by induction on n the property: *for all m, gap_n(p_m) is a cover iff p_{m+n} is.* The step is Lemma 1 at p_m: gap_{n+1}(p_m) ≃ gap_n(D(p_m)) ≃ gap_n(p_{m+1}). At m = 0: gap_n(g) is a cover iff p_n is, which is all that Proposition 2 uses. There is no quantifier over maps. *(Corrected after H-2 of [`fill-on-the-sheet-reading-2026-12-23.md`](fill-on-the-sheet-reading-2026-12-23.md): I had claimed an equivalence gap_n(p_m) ≃ p_{m+n} by induction, without a map to compare them.)*
- **G-2.** In Lemma 1 a filling in H of the suspended sphere has a midpoint z with paths g x ≡ z ≡ g y. The pairs of z and the first path are contractible, so what is left is t : g x ≡ g y.
- **G-3.** For a groupoid Z every arrow is a cell |c| (sheet §8, the `grpd_1` datum). So Z/⟦D¹⟧ ≃ Z, and by induction on k, maps Q_k → Z are the points of Z.

**Why this form and not (detection).** Strength, soundness and evaluation are the same.

| | (fill) | (detection) |
|---|---|---|
| Evidence for the checker | 2 entries | 12 |
| Side of ⊗ | none | one, with its mirror derived |
| Applies to f itself | yes | through a family over words |
| Mentions dimensions | yes, two | no |

(cubes) had replaced the statement about disks because that one had a side. (detection) would bring a side back. It remains the shortest explanation of what an equivalence is, and it is available as a derived rule.

**What it costs,** as in §4: one more family, S, and the image on the sheet. The models over a topos that is not hypercomplete are no longer models.

## 7. Open items

| Item | Owner |
|---|---|
| The rows for (fill) in the notes on soundness, coverage, the algorithm and decidability | "Prove the whole kernel sound" |
| (fill) in Rocq, in place of (cubes) | "Move the formalization to Rocq" |
| E-1, the clause at cells of type ≡, in the algorithm | "Prove the whole kernel sound" |
