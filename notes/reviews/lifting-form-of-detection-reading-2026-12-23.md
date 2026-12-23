# Independent reading of §3 of `whitehead-by-coinduction-reading-2026-12-23.md`: the form (lifting)

*2026-12-23, "Get the groupoid core by comprehension", at the coordinator's request (ledger S137). I read Lemma 1 and Proposition 2, and checked three things: the claimed strength in both directions, whether the rule can be written with the sheet's rules at a variable dimension, and its symmetry between the sides. The rest of that review, §§1–2 on (detection), is taken as read there.*

## Verdict

**Lemma 1 and Proposition 2 hold. (lifting) is equivalent, over the other rules, to (cubes) together with (W), and so to (detection).**
- It can be written with the sheet's rules at a variable dimension, as one premise over ℕ × ℕ.
- It is symmetric between left and right, and under the other dualities as well, with no mirror to derive.

There are three points:
- G-1 is a gap in how Proposition 2 is phrased for a variable n, with an easy repair.
- G-2 and G-3 each ask for one sentence.

## Lemma 1

- *n = 0.* S₀ = ∅, so G^{S₀} ×_{H^{S₀}} H = H, and gap₀(g) = g.
- *n → n + 1.* A map ΣS → G is two points x and y with a map s : S → (x ≡ y). A filling in H of its image is a point h with paths g x ≡ h ≡ g y, together with a filling of g ∘ s against the composite path t : g x ≡ g y.
  - That is a point (x, y, t) of G ×_H G, with s as a sphere of lifts along D g of the constant sphere at (x, y, t).
  - The map from G sends x to (x, x, 1) with the constant sphere, which is gap_n(D g).
- **G-2.** The proof says "with a filling in H it is a point (x, y, t …)". It skips the step that contracts the choice of h: the pair of h and its two paths is a contractible choice once t is fixed. One sentence, now in the reading below, makes it exact. With it the lemma holds.

## Proposition 2, both directions

- *(lifting) ⇒ (cubes).* If Cube(f) is invertible, every C_k f is. Then every gap_n(C_k f) is an equivalence, since it is a map from G to a pullback of equivalences, and in particular a cover. So Inv(f). ✓
- *(lifting) ⇒ (W).* For a map of groupoids, Core[Q_k, X] ≃ X, because a cube into a groupoid is fixed by its first vertex. So C_k f ≃ f.
  - H passes to D f by §2 of that review, with D-1, and every gap_n(f) is a cover.
  - **G-3.** "C_k f ≃ f" needs that maps from Q_k into a groupoid are its points, which uses the fact that arrows of a groupoid are identifications. That should be cited where the sheet says it.
- *(cubes) and (W) ⇒ (lifting).* Suppose all gap_n(C_k f) are covers. g is (n + 1)-connected iff it is a cover and D g is n-connected. So C_k f is k′-connected for every k′, and its truncations are invertible.
  - By (W) each C_k f is invertible, so Cube(f) is, as a map over ℕ that is invertible on each fibre.
  - By (cubes), Inv(f). ✓
- **G-1 (a variable n).** The proof uses gap_n(g) ≃ Dⁿg for a variable n. Dⁿg as a family over ℕ is a recursion with objects as values, which the sheet does not have.
  - The repair is to avoid Dⁿ altogether. Prove by induction on n the *property*, quantified over all maps g of groupoids: "gap_n(g) is a cover iff the (n − 1)-st truncation of g … is invertible", or in the form used above, "all gap_j(g) for j ≤ n are covers iff g is (n − 1)-connected".
  - The step uses Lemma 1 at D g for one n at a time, which is fine.
  - With this, Lemma 1 is used only as an equivalence for each n, and gap is the only family over ℕ. (lifting) was designed so that it would be.

## Can it be written at a variable dimension?

Yes. All of its parts are on the sheet:
- *S over ℕ:* S₀ = ∅ and S_{n+1} = ΣS_n, with invertible cells. This is a first structure over ℕ: suspension is a pushout, and the recursion is in the carrier, not in its values. It is the same family that the diagonal calculation already uses for a variable n.
- *Q over ℕ* is the family of (cubes), already on the sheet.
- *G^{S_n} and H^{S_n}* are function objects from the fixed family S, and Core[Q_k, X] is one from Q. The constants H → H^{S_n} come from S_n → ⊤.
- *The pullback over ℕ × ℕ and Cover* need finite limits and the relative (−1)-truncation, a first structure.

So the premise is one map of groupoids over ℕ × ℕ with an inverse to the projection of its relative truncation, as claimed. No index occurs in the rule beyond the two families, and the checker receives 2 entries of evidence. That compares with the 12 of (detection).

## Symmetry

- (lifting) uses only Core[Q_k, –], cells of type ≡, and the groupoids S_n.
- Core[Q_k, X] is the groupoid of maps Q_k → X. It is the same for either residual of ⊗, since a core has no direction.
- The duality that reverses 1-cells sends Q_k to a Gray cube again, I^op ≅ I with the tensor factors reversed. So does the duality that reverses 2-cells.
- S_n and ≡ are fixed by all dualities.
- So (lifting) is invariant under every duality of the sheet, exactly as (cubes) is.
- That is an advantage over (detection). Its A p = E/I → B/I chooses a side, and its mirror has to be derived, as its "Mirror" paragraph does, through (cubes) and (W).

## For the comparison in §4 of that review

The reading here supports its lean toward (lifting) for the checker:
- the same strength;
- 2 entries of evidence;
- symmetric with no derived mirror;
- the text of the sheet on cubes kept.

(detection) stays the better explanation and is derived from it. The question of the evaluator at a cover is the same for both forms: a cover gives no chosen lift. It remains with "Prove the whole kernel sound".
