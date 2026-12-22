# Second reading: the transport lemma and the mapping-space form (brep-higher-forms §§2–3)

*Thread "Check the DJ over L derivation", 2026-12-22, ledger S66(c). This is the second reading that `reviews/brep-higher-forms-2026-12-22.md` §5 requested. Subject: that review's §2 (transport lemma, its use at every depth, independence of the choices) and §3 (mapping-space form, the two repairs). "Sketch" has the same meaning as there. Nothing is formalized.*

## Verdict

| Item | Verdict |
|---|---|
| Transport lemma | **holds at sketch level**, with precisions T1–T3 |
| Its use at depth r, and the step from depth r to r + 1 | **holds**, provided "second copy" is read as in D1. D2 is a check the review leaves implicit, and it passes |
| Which cells must be invertible | the σ_j^± and the N_h; the modifications M may be directed (I1) |
| Independence of the choices | holds, by a shorter argument (C1) |
| Mapping-space form (§3) | right as a formulation. "Space" should be "mapping ω-category" when modifications are directed (S1). Its content is the existence of φ (S2) |
| Repairs (C2′) and images under the retraction | agree |

So the replacement lemma does the job that the false whisker statement was meant to do, at every depth. The conclusion of §4.3 (a coherent action of BREP on cylinders for every finite globular diagram, at sketch level) stands.

## The lemma

The induction is sound as stated. tr_j fixes the faces below dimension j. σ_j^± : S_j^± → tr_j(S′_j^±) is a (j+1)-cell, and tr_{j+1}(x) = σ_j^− ∗_j tr_j(x) ∗_j (σ_j^+)⁻¹ makes the j-faces those of S while keeping the lower ones. The higher faces change by the same whiskering, so at the next stage tr_{j+1}(S′_{j+1}^±) is again parallel to S_{j+1}^±. At j = n − 1 the σ are n-cells and ∗_{n−1} is ordinary composition. At j = 0 the objects agree because r is the identity on objects, so σ₀^± may be identities.

- **T1 ("lying over" means up to ~).** The σ_j^± come from essential fullness of the weak equivalence r on the hom between S_j^± and tr_j(S′_j^±): there is σ with r(σ) ~ u, where u is the coherence joining the images. σ is `inv` because r(σ) ~ u is `inv` and r reflects `inv`. The text's "lying over these unitors" should say this.
- **T2 (the conclusion).** r(tr x) and r(x) are parallel because r(S) = r(S′). They are related by whiskering with the coherences r(σ_j^±), not literally by unitors. "r(tr x) ~ r(x) up to whiskering by coherences" is the accurate wording. That is all that the second repair and the depth step use.
- **T3 (which whiskering theorem).** tr whiskers n-cells by (j+1)-cells along every j < n, not only in codimension one. Essential bijectivity therefore needs FHM 3.2.7/3.2.14 for whiskering along arbitrary j, which is how FHM state it. `LemmaGLevel1` checks only the case n = 2, j = 0 at the first level. Cite FHM for the general j, as the review does, and do not cite the Agda module for it.

## Use at every depth

- **D1 (what "second copy" means).** At depth r ≥ 2 the top layer consists of cells N_h whose spheres were themselves built by tr. Their σ were chosen in the tower that already contains the lower components N_e of the same layer, so they may involve those N_e. The copy N′ must therefore have ∂N′_h := ∂N_h with N′_e substituted for N_e (e < h), including inside the chosen σ. With that reading, r(∂N′_h) = r(∂N_h) holds literally, because r(N′_e) = r(N_e) by definition. The lemma then applies at h, and nothing about r, k, the direction or the depth enters. This is the step from one depth to the next, and it is uniform. The review should state D1, since literal equality is exactly the lemma's hypothesis.
- **The inductive hypothesis** is that the tower built so far retracts to the stack by a weak equivalence r that is the identity on objects and preserves and reflects `inv`. New generators are components at cells of the diagram, so they have positive dimension, and r stays the identity on objects. Each added pair (M′_h, N_h) is a deformation retract, by BM §3 with W = tr, using essential bijectivity of tr. r is extended by M′_h ↦ r(M_h) and N_h ↦ a coherence. So the hypothesis is preserved. The order is by the dimension of h, and the lower components are added first. That is consistent.
- **D2 (the other inclusion).** For the towers to model cells of the mapping object (§3), the inclusion of the copy side must be a weak equivalence too, not only the retraction to the M side. It is. Seen from the copy side, each pair (M_h, N_h) adds a free cell M_h together with an `inv` cell from it to an existing cell (tr(M′_h), built from cells added earlier). That is a path-type extension and trivially a deformation retract. So the tower is a path object for the previous one.

## Which cells must be invertible

- **I1.** The lemma inverts only the σ_j^±, whose invertibility follows from r reflecting `inv`, and it needs N_h to be `inv` for the extension to be a deformation retract. The modifications M, M′ may be directed, and the lemma never inverts them. It also never uses "the Gray cell of a directed cell with an `inv` cell is `inv`". That fact was what the original whisker statement silently needed for the cells e · N_y found by `depth_whiskers.py`. The lemma sidesteps it because its whiskers are the chosen σ, not the Gray cells. This is a genuine advantage of the replacement and is worth saying in §4.3.
- r must preserve `inv` only so that r(N_h) can be taken to be a coherence (the second repair).

## Independence of the choices

- **C1.** Two choices σ, σ′ of the same σ_j^± are parallel with r(σ) ~ u ~ r(σ′). A weak equivalence is essentially injective on homs, so σ ~ σ′ by an `inv` cell. The appeal to ELid on J_n(k) is not needed. By induction on j, tr is unique up to `inv` cells. The same argument shows that any other transport whose whiskers are `inv` and go to coherences agrees with tr.

## The mapping-space form

- **S1.** "Points, paths and higher cells of the space of maps A(Cyl(Θ)) → X" is right only when all cells between cylinders are `inv`. In §4.3 the modifications M : C ⇒ C′ may be directed (only N is `inv`), so the mapping object is the (Gray) hom ω-category of maps with fixed ends, not a space. Precomposition with φ is a functor of these hom objects at all levels, so the conclusion is unchanged. Only the wording needs fixing.
- **S2.** In this form (F2) and its higher forms are automatic once φ exists. The transport lemma is then needed only to identify the towers with cells of the mapping object (through D2). It is no longer needed for the comparisons themselves. The content moves to the existence of φ as one map of algebras, built one disk at a time for globular Θ. That step is a sketch, and for compound faces it is S52(b2′), as the review says.
- **Direction check.** Precomposition with φ : A(Cone(Θ) at 1) → A(J(Θ)) sends maps out of A(J(Θ)) to maps out of A(Cone(Θ)). The author should check, when replacing steps 1–2 of §4.3, that this is the direction in which T acts on cylinders. I could not confirm it from §4.3's text alone.
- (F1), apex naturality and the mixed cases are correct: contractible lift spaces on homwise strong-Steiner stacks (Theorem HSS), with the tensor-product homs for apex chains. The two repairs ((C2′) by ELid on the cone shape of the disk; comparisons sent to cells with identity image) are right.

## For the owner ("Settle what the surface may identify")

When replacing steps 1–2 of §4.3 by the review's §2, include T1–T2 (wording), T3 (cite FHM for general j), D1 (substitution in the copy), D2 (path object), I1 (only σ and N need to be `inv`; M may be directed) and S1 (hom ω-category, not space). None of these blocks the conclusion.
