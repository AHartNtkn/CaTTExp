# Check of naturality along a directed cell

*2026-12-23, "Find unbiased rules for the kernel", at the coordinator's request (S111). Read in full: `../naturality-along-directed-cells.md`. By hand, argument level. f ; g is f first. Notation of the note.*

*Read in the version with §5 (dimension 3) and §6.*

## 0. Verdict

1. **Propositions 1 to 3 are right.** Two entries of the table in §5 are called units without a reason. The reason exists (§3).
2. The definition of right-strong needs three more clauses (§1). Every listed case satisfies them.
3. **The bound is used in one place:** to turn the last cells found into cells of type ≡ (§2).
4. **The rounds can be written uniformly, so the statement holds for every finite n** (§3, Theorem 6). The note had n ≤ 3 and expected this.
5. **No bound is needed for terms c that are built through right-strong expressions** (§4). Only terms that pass through something like X ⊗ A on the way are open.
6. For an arbitrary c with no bound I found neither a proof nor a counterexample. I agree with §6 of the note on the step that fails: an infinite tower of inverses gives no cell of type ≡.

## 1. The definition of right-strong

The note asks for maps S(Y) ⊗ D → S(Y ⊗ D), natural in Y and D. The proofs use more:
- *Unit.* At D = ⊤ the map is the identity. This is what makes the ends of L equal to c at the ends, and S(const) trivial.
- *Tensors.* The map for D ⊗ D′ is the one for D followed by the one for D′. This is used when [I, [I, τ]] is taken as the pointwise structure on [I ⊗ I, B] in §4 of the note.
- *Shapes.* D must range over composable shapes too, such as two arrows end to end. "S respects composites" is naturality for the inclusions into that shape.

All cases of (PW) in spec ch. 9 satisfy this: X, objects without X, products, F ⊗ X, pseudo limits and colimits. For X ⊗ A the strength would need a map A ⊗ D → D ⊗ A, so §1 of the note is right.

## 2. The steps

| Step | Finding |
|---|---|
| Reduction to P | ✓ A cell k between morphisms is a morphism k̂ : σ → P, and (nat) along it turns the two sides into S(k̂) ; R and S(k̂) ; L |
| K₁, K₂ and their composite | ✓ With filler f ; q ⇒ p ; g, as on the sheet §6 |
| Ends and fillers of c\[P](K₁), c\[P](K₂) | ✓ β : L ⇒ R, α : R ⇒ L |
| β ; α ≡ 1 | ✓ No bound |
| c\[PP](K₁), c\[PP](K₂) are degenerate squares on R | ✓ (nat) along P → PP |
| The 3-cells | ✓ One point to say: the cell at the other end is α or β at an identity arrow, and that is ≡ 1 by (nat) along const |
| Proposition 2 | ✓ |

*Where the bound is used.* Below Proposition 1, to say that α is invertible. In Propositions 2 and 3, to say that Ω₁ : α ; β ⇛ 1_R, or the 4-cell after it, is invertible. Nowhere else.

## 3. Every finite dimension

*Now in the note, §5, with N-1 and N-3 of the second reading and with the directions of the fillers corrected. Read it there.*

**The two units in §5.** Let κ := K₂, as an arrow of [I, B]. The square that defines α for the structure P at κ is c applied to k(max(s′, s, t)), with s′ the direction in which S acts. This is k(max(s′, m)) at m := max(s, t). So by (nat) along max* : P → PP it is the square that defines α, pulled back along I ⊗ (I ⊗ I) → I ⊗ I. Its 3-cell comes from a shape of dimension 2, so it is a unit. In the same way β for P at K₁ has a unit, with min. ✓ The rest of the table holds.

**Interchange is of type ≡.** It is a coherence. So the equation Ω₁ ; Ω₂ ≡ 1 holds with no bound, and α ; β is a retract of 1_R. The note says only that there is a 4-cell.

**The general round.** Put u₁ := α, v₁ := β. Say that *stage n* consists of n+1-cells uₙ and vₙ, for every structure and stable under morphisms, such that
- (a) one of the two composites of uₙ and vₙ is ≡ 1. Call the other one zₙ;
- (b) at one of K₁, K₂ the cell uₙ for the structure P has a unit as its top cell, and vₙ has one at the other.

*Stage 1.* (a) is Proposition 1, and (b) is what was just shown.

*From stage n to stage n + 1.* Let uₙ₊₁ be the top cell of uₙ for P at the other one of K₁, K₂, and vₙ₊₁ that of vₙ.
1. *Type.* The ends of uₙ at an identity arrow are ≡ 1, by (nat) along const. The top cell of the composite zₙ₋₁ for P is the one of uₙ₋₁ or vₙ₋₁ that is not a unit. So uₙ₊₁ and vₙ₊₁ are cells between zₙ and 1. They go in opposite directions, since for one of them the face uₙ is at p and for the other the face vₙ is at q.
2. *Two equations.* K₁ ; K₂ ≡ const(k), where the top cells are units. By (b) one of the two factors is a unit. So uₙ₊₁ composed with uₙ is ≡ 1, and vₙ₊₁ composed with vₙ on the other side is ≡ 1. Hence uₙ₊₁ · zₙ ≡ 1 and zₙ · vₙ₊₁ ≡ 1.
3. *(a).* Interchange of uₙ₊₁ and vₙ₊₁ side by side gives one composite as (zₙ · vₙ₊₁) ; (uₙ₊₁ · zₙ) ≡ 1.
4. *(b).* uₙ₊₁ was made with one of K₁, K₂. For P at the same one it is c on k(max(…, max(s, t))), or with min, so its top cell is a unit as above. ∎

At n = 1 this is §5 of the note, with u₂ = Ω₁ and v₂ = Ω₂.

> **Theorem 6.** Let S and T be right-strong, and let every cell of T(B) of dimension greater than n be invertible, for some n. Then R ≡ L, and so (nat) holds along directed cells.

*Proof.* Go up to stage n. The cells uₙ, vₙ have dimension n + 1 and are invertible. One of them is a cell between zₙ₋₁ and 1. So both composites of uₙ₋₁ and vₙ₋₁ are ≡ 1, and uₙ₋₁ is invertible. Go down in this way to u₁ = α : R ⇒ L. ∎

The proof is one term for each n. It does not give a term without a bound.

## 4. Terms built through right-strong expressions

*Now in the note, §5a, with the case of a map into a last structure (N-2).*

> **Proposition 7.** Let c be built so that every object between S and T that it passes through is right-strong, as a source and as a target of the entries where it occurs so. Then R ≡ L, with no bound.

*Proof.* By induction on c.
- *An entry d of Δ.* The operation of P at d is defined as the strength of S followed by d[τ] on [I, –]. That is L.
- *A composite or a coherence.* Both sides are computed factor by factor. For L this is naturality of the strength.
- *A map into a limit.* Compare the components, by (unit).
- *A map out of a first structure μΔ′(X).* Its strength is defined by (lift) (S-PW in spec ch. 9). R and L are both morphisms of Δ′-structures out of μΔ′([I, B]) into [I, T(B)], by the induction hypothesis for the terms in the structure. So they agree by (unit). ∎

So the statement holds in every dimension for ordinary constructions such as sums and products of lists. A term that is still open has the form S → U → T with U not right-strong, for example U = X ⊗ A.

## 5. Items

| Item | Owner |
|---|---|
| §1, Theorem 6 and Proposition 7 | named in the note with this review. Both need a reader, the general round (§3) first |
| No bound, for terms through expressions that are not right-strong | S111, low priority: nothing wanted uses it |
