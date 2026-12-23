# Check of `canonicity-algorithm.md` §§1 and 3

*2026-12-23, "Check kernel derivations and decidability", at the coordinator's request. Independent reading of §1 (which steps are constructive) and §3 (beyond the fragment), with the repair B1 of `reviews/canonicity-algorithm-check-2026-12-23.md`: tuples in limits keep their cells unevaluated, and values are never compared. Argument level.*

## Verdict

**§1 holds. §3 holds with one gap and one sharpening.** With B1:

| Claim | Verdict |
|---|---|
| §1: the sorting of steps into constructive and not | **holds.** Every non-constructive step is about the semantic model C |
| §0.3 and §1's "pattern": the algorithm is the gluing proof with C replaced by a *model* of values | **to restate (K1).** After B1, values contain closed syntactic cells and are never compared, so they do not form a model of the rules. The algorithm is an evaluator of points with symbolic cells, whose witnesses supply what a model would. The sorting does not change |
| §3: Core, Img, (cells), (img) "need no value", since Inv-typed results are determined | **not as stated (K2).** The Inv *cells* need no value, but each Inv gives a map \|c⁻¹\| that a closed numeral term can apply. The evaluator needs a clause for each such inverse. All of them are constructive except descent's |
| §3: last structures, residuals | **hold** with B1 (K3) |
| §3: "the obstruction is descent" | **holds, and it can be stated more sharply (K4).** Descent is exactly where a point depends on a cell. What is missing is an evaluator for closed arrows of a glued base, which is B5 with free shapes replaced by glued objects. Values of points of glued families are computable |

## K1. What the values are after B1

§0.3 says "values form a computable model", and §1 says to replace C "by a model whose objects are computable sets of values". After B1 a value at a limit is ((v_i), (r_k)), with the r_k closed cells kept as syntax. Two values joined by a cell can be different values, and nothing compares them. So the universal properties (uniqueness into limits, (unit), (uniq)) do not hold *in the values*. The evaluator never needs them to: whenever a proof would use a semantic equation, the evaluator outputs a kernel cell instead (N and C in the clause for Λ, the β entries of [σ]). So the right statement is the following. *The algorithm is a normaliser for points. It keeps cells symbolic, and it produces the witnesses that the gluing proof gets from its compatibility cells.* This is NbE without a semantic domain at the cell level. §1's table is unaffected, since it sorts the proof's steps, not the algorithm.

## K2. Inverses given by Inv need clauses

Inv(f) := (c : X ≡ Y, d : |c| ≡ f), and |c⁻¹| : Y → X is a term. A closed t : ⊤ → ℕ may contain such inverses. The review's B2 covers c = eqv(…), where s is displayed. The other sources of Inv each need a clause:
- *(A1).* The inverse ⊤ → I has the value x, with the inverse law as witness (the review's §4 says this too).
- *(C1′).* The inverse A × W → μ(X, m, mix) has the value (a, w) ↦ m(a, w), with the inverse law as witness.
- *(img).* The inverse Core(Img g) → G: a point of Img(g) has the value j(x), since its other entries d, d′ produce arrows, not points. So the value is x.
- *(gen), (full),* if they stay rules: B → Img(ι_B), b ↦ j(b).
- *(cells).* The inverse of f comes from i : Inv(Cell(f)). At a point y, evaluate the inverse of Cell(f) at the 0-cell (0, y) of Cell(Y), and read off its 0-cell. This recurses into i, which is closed, so it terminates by the same induction.
- *(DESC), the γ's:* see K4.

So these are missing clauses, not obstructions. §3's row should say "the Inv cells need no value; the inverse maps have the clauses above".

## K3. Last structures and residuals

- *Residuals.* As the review's §4 says: closures, and Tait's argument. ✓
- *Last structures.* A closed point of υ = ∀Σ has as value a closure \[σ′](a′), for the structure σ′ it was lifted from. An observation υ_d at an input in S_d(υ) uses the morphism cell of [σ′]. Each linear source works:
  - X, S ⊗ K, K ⊗ S, K × S and N ×_P S give inputs whose υ-component is a closure;
  - |S| gives points η(y), or s(r) from the groupoid datum. The value of s(r) is the value of the source of r, read off r's displayed type, since ε says r is degenerate at s(r).

  So no cell has to be taken apart, and finite observations are computable. ✓ §3's row stands.

## K4. Why descent, and what exactly is missing

Under B1 cells are never evaluated. That is enough as long as **no point depends on a cell**, and in the kernel a point depends on a cell only through transport, α : T E → E. Closed fibrations come from (DESC) or from constructions such as T Y, whose α is composition. So descent is exactly the place, and §3's claim is right. More precisely:
- *Points of a glued family are computable.* The points of S_T are ι_B(b) and ι_C(c). A value of glue over them is a tagged value (B, x) with x ∈ F_B, or (C, y). The γ's of (DESC) are the tags, and γ_B⁻¹, γ_C⁻¹ are tagging, which is the clause K2 needs.
- *Transport along the gluing cell is computable.* tr_c(B, x) = (C, e(x)), with ζ as witness.
- *What is missing is transport along an arbitrary closed arrow of S_T.* That needs the arrow written as a composite of ι_B(arrows of B), ι_C(arrows of C) and whiskers of c, with a kernel cell to that composite. This is an evaluator for closed arrows of a glued base, which is the encode–decode computation of its homs, done by the algorithm. It is B5 (the open evaluator for cells at free shapes) extended to glued objects. The winding number is the test: a closed loop of S¹ must be brought to a power of the generator.

So the one obstruction can be named as **evaluating closed arrows of glued bases**. The rest of descent's computation is tags and ζ. This also links §5's two open items, "an evaluator for cells at free shapes" and "computing with descent": the second is the first at glued bases.

## Open items

| Item | Owner |
|---|---|
| Restate §0.3 and §1's pattern (K1); add the inverse clauses of K2 to §3, and to the review's clause list for the implementer | "Build comparison cells for closed binders" (author) |
| The evaluator for closed arrows of glued bases (K4), which merges B5 with "computing with descent" | same, already its next item |
