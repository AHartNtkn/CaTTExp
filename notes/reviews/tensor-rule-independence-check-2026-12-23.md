# Check of `tensor-rule-independence.md` §§1–2

*2026-12-23, "Extend classifiers and fibration colimits", at the coordinator's request. It covers §1 (the model 𝒱₁) and §2 (the models 𝒱ₙ) of the note (PR 3525). The coordinator asked me to test two steps above all: the crossing homs of A ⊗ I in the check of descent at →, and the diagonal in the coherence rule. I = ⟦D¹⟧.*

## Verdict

**§1 holds, and so does §2's Corollary, with four precisions.** In 𝒱₁, (tensor) at (1, 1) fails, descent at ≡ fails, and the other rules hold. For each n, 𝒱ₙ satisfies (k, j) exactly when k + j ≤ n.
- Both steps I was asked to test are right.
- P1 is needed for (eqv) to go through.
- P2 corrects one overclaim at the end of §2: Outcome 2 stands, but "none can be dropped" is not shown.
- P3 and P4 say in writing what the argument already uses.

## The two steps tested

**The crossing homs of A ⊗ I (descent at →).** The claim is that A_X ⊗ I → A_V ⊗ I satisfies (D) when A_X → A_V does.
1. *Objects and homs within an end.* The objects are A ⊔ A. The homs within an end are those of A, and Hom((x, 1), (y, 0)) is empty. ✓
2. *The crossing hom is the fibre over y of T(x ↓ A).* The argument is Yoneda in Cat_ω, where descent at → holds. (x, 0) ↓ S corresponds, by descent at → in Cat_ω, to a triple (x ↓ A, E₁, h). Maps of fibrations out of the triple (x ↓ A, T(x ↓ A), η) are those out of x ↓ A, because a map of fibrations out of T(Y) is a map out of Y over A, and the compatibility fixes it. So the two triples agree. ✓
   - A check at A = ⟦D¹⟧, x = 0, y = 1. The fibre is (x ↓ A) ×_A (A ↓ y): the two factorisations through 0 and through 1, and one arrow between them. That is the crossing hom of the lax square I ⊗ I. ✓
3. *The fibre is 0-truncated over V.* It is a finite limit of A and [I, A]. A map of finite limits that is 0-truncated at each vertex is 0-truncated, since its fibres are limits of sets. [I, A_X] → [I, A_V] is 0-truncated because lifts of a diagram along a 0-truncated map form a set. ✓
4. *G_→(h).* Its homs over a crossing arrow are homs in the fibre of E₁ after transport. E_{k,X} → E_{k,V} ×_{A_V} A_X is 0-truncated, by two out of three for 0-truncated maps. ✓

**The diagonal (coherence rule).** d : Φ(W ⊗ W′) → Φ(W) ⊗ Φ(W′) sends the first copy to the first ⊗ the first, and the second copy to the second ⊗ the second.
- *Well defined.* A cell of dimension ≤ 1 (≤ n for 𝒱ₙ) of W ⊗ W′ is a product of cells of dimension ≤ 1 (≤ n), and there the two copies agree. ✓
- *Compatible with i and r.* i is the first copy, and r ⊗ r ∘ d is the fold. ✓
- *Coassociative and counital,* with Φ(⊤) = ⊤. ✓
- *Natural* for every map between free shapes on loop-free polygraphs. Such a map sends 1-cells to composites of 1-generators, so it maps the 1-skeleton into the 1-skeleton (for 𝒱ₙ, the n-skeleton into the n-skeleton), and Φ is a functor on these shapes. ✓
- *What d gives* (P3). Naturality for the co-composition maps of the disks makes composition across objects a functor of the homs. Coassociativity makes it associative. So 𝒱₁ is enriched in ω-categories over ⊗, with the hom Hom(A, B) of θ ↦ Map(A ⊗ Φθ, B). The operation case is then the total cell through d, as the note says.
- *The coherence case.* Over a pasting context, two terms with the same value in 𝔉 are Φ of the same strict map, followed by d and the arguments. So they are joined by the identification of Φ on equivalent maps between gaunt shapes, where the space of maps is a set. ✓

## Precisions

**P1. (D) must be read as 0-truncatedness of mapping spaces.** That is: for every T, Map(T, Z_X) → Map(T, Z_V) has discrete fibres. Equivalently, an invertible cell of Z_X over an identity is an identity.
- The note words (D) as "the cells of Z_X of each dimension over a given cell of Z_V form a set". Read dimension by dimension, this admits Z_X = K(ℤ/2, 2) over Z_V = ⊤, with i the base point. There the 2-cell t = (1, u), with u the nontrivial loop, is invertible but is not |c| for any c. So (eqv) fails.
- (eqv) is the only place where (D) is used, and its proof ("they differ by a loop … trivial in exactly one way") needs the mapping-space reading.
- With that reading, everything else in the note still holds. Φ(W), tensors of shapes and the other objects it uses are gaunt or have gaunt parts, and every map between gaunt objects is 0-truncated. Residuals and function objects preserve the reading, since lifts along such a map form a set.

**P2. §2's last sentence overclaims.** "The cases (1, j) for all j are what is assumed, and none can be dropped." 𝒱ₙ refutes every (k, j) with k + j > n at once, (1, j) for all j ≥ n included. So it shows that no *finite* set of cases is enough (Outcome 2), but not that (1, n) is independent of the cases (1, j) with j > n. A downward derivation, from (1, j + 1) to (1, j), is not excluded. Either drop the sentence, or give a model that refutes exactly one (1, n). A candidate is to double only the cells of dimension exactly n + 1 and to glue above them. I have not checked it.

**P3. The enrichment should be stated as a claim of the note.** The soundness of (coh), (coh′) and (coh-β) in 𝒱₁ rests on 𝒱₁ being an oriented (∞,ω)-category with the homs above, through `pseudo-vs-gray.md` Theorem 2. That needs:
- the Segal condition, because Φ preserves the pushouts that build a θ from its disks, and the skeleta commute with them;
- completeness, which is the (eqv) argument with P1;
- the diagonal's naturality and coassociativity, above.

The note has each piece, but it should say that this is what they prove.

**P4. ⟦Θ⟧ = 𝓛Φ(Θ) holds for Θ whose cells are directed.** For a cell of type ≡ in Θ, the free object is that of the contracted list, as on the sheet. Φ of it would double the ≡-cell. For the walking equivalence J, J ⊔_{sk₁J} J is the pushout of two points along the free category on a 2-cycle, whose groupoid is the circle. That pushout is not ⊤. So the formula should be stated for directed Θ, with ≡-cells contracted first. Nothing in §§1–2 uses it otherwise.

## What else I checked

- **(tensor) fails at (1, 1).** ⟦D¹ ⊗ D¹⟧ = Φ(square) has two 2-cells in its X-part, and I ⊗ I is constant. Both parts are gaunt, so no reflection changes them, and a gaunt equivalence between free shapes is an isomorphism of polygraphs. ✓
- **(effective) at ≡ fails.** I read the example as F_X = {i, u, v} over B_X = ⊤, pulled back to A_X = {i, x}. h is the identity on the fibre over i and the swap of u and v over x. The glued X-part is a circle (the i component) and a connected double cover (u, v). Reflection gives two points {i, w}, which does not restrict to F. ✓ The note's notation for this example is terse. It should say that F is over B and that h is over A.
- **(prod), (img), (cells), first and last structures.** As the note argues. For (cells), Cell(X) is built from the arrow entries of D, so its disks are the constant ones, and Core sees both places. ✓
- **The Corollary for 𝒱ₙ.**
  - For k + j ≤ n, both sides are constant. ✓
  - For k, j ≤ n < k + j, the right side is constant, and the left side has two top cells. ✓
  - For k ≤ n < j, the cell top_k ⊗ b with dim b = n − k + 1 occurs once on the right and twice on the left. ✓
  - For k, j > n, a cell of dimensions (1, n) does the same. ✓
