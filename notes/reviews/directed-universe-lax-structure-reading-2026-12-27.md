# Reading of the coherence of the lax structure

*2026-12-27, S139, part P-3 of `directed-universe-answers-reading-2026-12-27.md` §5. Thread "Check the universe's lax structure". Read: in `conjectures/outbox/`, `directed-universe-currying.md`, `directed-universe-representability.md`, `directed-universe-density.md` and `directed-universe-pseudo-part.md` (all sections, with §§3–5 the task), and what they rest on: `directed-universe-blocks.md`, `directed-universe-rigidity.md`, `directed-universe-oriented.md` and §4 of `directed-universe-operators.md`. I also read the researchers' own `directed-universe-coherence-review.md`. The checks below are my own derivations and not taken from it. Argument level.*

## 0. Verdict

**The claims hold. I found no gap that needs a repair.** The lax universe H is one coherent structure, and the pseudo universe U is its largest cartesian part with the same homs out of the point.

The reading gives two things that are not in the notes, both in `gray-tensor-is-rigid.md` (unread):
1. **A shorter proof with a stronger result.** The currying induction also shows that a transformation of tensors is determined by its values on cubes. So the Gray tensor has no natural endomorphism but the identity. Then the coherent structure exists and is unique, and neither the pentagon nor density is needed.
2. **The lax structure is cheap.** Its closure conditions hold below any uncountable strong limit cardinal. No inaccessible is needed.

## 1. Currying

| Step | How I tried to break it | Result |
|---|---|---|
| Map(Q_a, N_m X) ≃ Map(W(m, a), X) | vertices, m = 0, naturality in X | holds. A map from a cube to a groupoid is a point |
| W(m, a) is a retract of a cube | computed on chain complexes, §5 | holds. The gap matters: with the contraction in the other gap the map is not a chain map |
| The truncation lemma | the nerve step mixes different m and l, so a test at equal indices would not be enough | (1) is asked for independent a and b, which is what is used |
| d → d + 1 | whether the enlarged family has the hypothesis | it does, since two retractions may be used independently |
| The limit over d | K_d F → F is the counit, and maps from K_d F factor through K_d | a sequential limit of sets, so a set |
| The arity step | variance and order of the residuals | right: R_a = Q_a ∖ (Y / U), and the test calls Nat(L_{a+d,r}, L_{b+c,r}), with the indices crossed |
| Formula (8) | the direction of μ | right: the two successive lifts end at b_g b_f A, so one starts with μ⁻¹ |
| Restriction to a family | a residual or tensor outside the family | harmless: mapping spaces of a full subcategory are the ambient ones. Lifts restrict only if the point and ⊗ stay inside, as the note says |
| §5, one H gives the next | whether H⁺ keeps all three conditions | yes, each is read after N, which reflects pullbacks and monic maps |

## 2. Representability

- *Block comparisons.* The two formulas (1) and (2) of the blocks note are the two ends of the marked cylinder. I recomputed the three relations for both bracketings. The comparison is over the directed product of the bases, not only over cores.
- *The pentagon and triangle.* The composites carry the universal four-input map to the same map, and the space of maps that do so is a fibre of an equivalence. So they are joined.
- *Normalisation.* The overlaps of the three reductions are five: rotation with rotation, rotation with a unit in each of its three places, and the two unit rules at (e e). The weight drops in each reduction. Complete.
- *The incoming-arrow lemma.* I redid the calculation. The equation at (id, a) forces γ_a = φ_{f,a} · (γ_id b_a) · (g θ_{id,a})⁻¹. Putting this into the equation at (a, h) and using the triple laws of θ at (id, a, h) and of φ at (f, a, h), the two μ_{a,h} cancel and the equation holds. The bound on mapping spaces is needed exactly where the note uses it.
- *§6* is the known fact that a representable multicategory is monoidal. Its warning is right: the precomposition map itself has to be the equivalence.

By `gray-tensor-is-rigid.md` §§2–5 of this note are no longer needed for existence. They remain a correct second proof.

## 3. Density

- *The tower.* K_{d+1} X is the realisation of K_d N X, and its core is that of X: the vertex map covers, and it is monic on paths because the hom comparison is.
- *Convergence.* The point to doubt is that a colimit of complete objects may gain equivalences. The argument excludes this. The path map of j_X : Core(X) → Core(L X) is a pullback of j_H for H = Hom_X(x, y), because h is invertible in X exactly when its image in L X is, by p_X. Since every j_X covers, all iterated path maps cover, and Whitehead applies. No compactness is used.
- *§§4–5* hold. They are used only by the older proof of rigidity.

## 4. The pseudo part, §§3–5

- *M_p.* Precomposition with q_R : T R → Π R is monic, by (prod) at each node. An operation belongs to M_p if it factors through q, which is a property. Substitution keeps it, by the square of the note, read on each projection.
- *Its transports* are the products, and (5) is right, with the empty block giving the point.
- *M_×.* The product condition is right Kan extension from the edges, since the comma of an interval is the discrete set of its edges. The whole interval is functorial in the direction needed.
- *M_p ≃ M_×.* Correct as written, and immediate from uniqueness (`gray-tensor-is-rigid.md` §4, 4).
- *The map ι : Q N(U) → H.* It is the unique map to the fibrewise terminal chains. So all coherences are included.
- *The property (7).* A map factors through a pointwise monic ι exactly if its components do. The factorisation stays in M_p, since M_p has all objects and vertical arrows. So the test on single homs is enough.
- *Largest cartesian part.* For K → H with K(o, a) ≃ H(o, a), the square at (o, a, b) gives the test at once. Correct.
- *The test at o implies the test at every d.* Recomputed from (3). The input D is never moved past Z.
- *The counterexample on ΣI.* Correct: a word with a step backwards has the empty category as its tensor, so nothing has to be checked there.

One sentence to change when the notes are next edited: pseudo-part §1 and §6 call the recognition of H "relative to the coefficient". By uniqueness it is relative to the functor ⊗ only.

## 5. Computer checks

- `tools/gray/gray_cube_string_retracts.py` is new. It writes the section and retraction of rigidity §4 on Steiner's chain complexes and checks that they are positive chain maps, keep the bottom and top, and compose to the identity, for 12 pairs (m, a) with cubes up to dimension 8. With the contraction in the wrong gap every case with m ≥ 2 and a ≥ 1 fails, as it should.
- The researchers' scripts for currying, incoming arrows, the pseudo part, the oriented indexing and the review pass. They test finite cases only.

## 6. What this rests on

Taken from notes that are read, and not proved again: Theorem T (`fibrewise-tensor.md`), Theorems A and C to F (`objects-from-homs.md`, `segal-families-by-modules.md`), the crossing-arrow lemma (`descent-comparison-form.md`), Whitehead and (cells). Taken from the outbox on trust: the Kan pushout used for sequential colimits (`directed-universe-extensions.md`, P-5) and smallness of the constructions in the completed hierarchy (P-1). No rule is added or changed.

| Open | Owner |
|---|---|
| A reading of `gray-tensor-is-rigid.md` by someone else | "Design a universe of ω-categories": read, it holds; one sentence and a short review are being added there |
