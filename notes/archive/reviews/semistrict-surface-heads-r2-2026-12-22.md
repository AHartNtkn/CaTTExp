# Independent check: the square of closed bodies (heads, round 2)

*Thread "Check the strict inner interchange proof" (`cmsg_018pe2CvdFGDdsWgn8Tjn5gbMFuk4urVUc8BpvVVM7aRoV`), ledger S66(c). Subject: `conjectures/answered/semistrict-surface-heads-r2-2026-12-22.md` and its `-check.py`, as of b6fff853, against the prompt `conjectures/answered/semistrict-surface-heads-r2-2026-12-22.md`. "Argument level" means each step was re-derived on paper. Nothing here is formalized.*

## 1. Verdict

| Part | Verdict |
|---|---|
| Q1 refuted (§§1–4) | **holds**, argument level |
| Q3, same counterexample for the wide relation | **holds** |
| The signature meets the prompt's hypotheses (§3) | **holds**; one reading of (C2′) is used (§2 below) |
| Separation lemma covers every closed 2-term (§4) | **holds** |
| Each triangle suffices for the example (§5) | **holds** |
| Intersection lemma, no least collection for this presentation (§6) | **holds**, for the order on laws fixed in its §5 |
| "Q2 has no weakest set in general" | holds for laws that may be chosen presentation by presentation. It does **not** address one law stated uniformly for all signatures (§4 below) |
| §7, marked comparisons alone cannot characterize conservativity | **holds** |

The question that matters for the kernel is still open: whether a full coherent functor on cylinders suffices.

## 2. Hypotheses, one by one

- **Heads and binders.** All arities are legitimate. The constants P_{s,t} have closed types that mention only B. Naming them by raw bodies is harmless, because the set of raw bodies is fixed before any P exists: an arrow term over a scope has both ends among the scope's variables or both ends closed, and no 2-cell enters an arrow.
- **"Closed body" is not a restriction.** Over any Γ, (x : ⋆), a term of type x → x uses no variable of Γ, since no arrow leaves or enters x. So B is an ordinary binder that accepts every body of type x → x, with or without ambient parameters.
- **Body action of B.** For every pair of raw bodies there is a marked P_{s,t}, and P_{s,s} is the identity. This gives (C1) for any comparison, including one over Cyl(x : ⋆), and (C2′) literally.
- **Body actions of L and R.** The square is L_j(s) ; P ⇒ 1 ; L_j(t). The two rules (2) fix the weight of P on pairs in a common row or column. They overlap only on the diagonal, so they are consistent, and every square preserves weight. The heads (4) then supply it, marked.
- **Destructors of an arrow.** The square needed is f⁰⁻ ; x̃ ⇒ ỹ ; f¹⁻. Its weight equation follows from that of the marked cell f̃, so (4) supplies it over the generic cylinder.
- **Arrow coherences** act by summing squares along the line.
- **Every head of dimension ≥ 2** (the d's, (4), (5), λ, ρ, higher inverses, the fillers) needs a cell of dimension ≥ 3 for (C1) and ≥ 4 for (C2′). There is a marked filler on every parallel pair from dimension 3 up, so these exist as soon as the types are formed.
- **The reading of (C2′).** For a head whose type has compound faces, h̃[ρ] and "the component of ρ at A_h" have boundaries that agree only after transport along the (C2′) cells of the earlier heads. The prompt leaves this transport implicit. Every reading gives a type of dimension ≥ 3, which has a filler, so the result does not depend on it.

## 3. Separation and the surface chain

The surface chain types at every step. Its only word equation is 1ₓ ≈ 1ₓ ; 1ₓ, which is raw-parallel. It uses congruence in bodies, conversion of 2-types and two vertical composites, and does not use (ii).

The closed 2-terms of T are exactly: 2-operations (one column of vertically composed 2-cells, since the Gray total cell of a wider context has dimension ≥ 3), equal-image 2-coherences, the d's, heads (4), heads (5), and the destructors λ_t, ρ_t of arrows and t⁻ˡ, t⁻ʳ of 2-cells. A filler outputs dimension ≥ 3 and no rule extracts a face as a term. Each case preserves both weight coordinates. Heads (5) need a closed term of a triangle type, which is a smaller term with nonzero defect. So the induction is complete, and L₀(a₀) ⇒ R₀(a₀) is empty in T.

**A check that does not choose weights** (`tools/researcher-checks/semistrict-surface-heads-r2-2026-12-22/holonomy.py`). Take the free vector space on the symbols L_j(s), R_i(s), P_{s,t}. Impose every action square for all body changes, and the three d's. For all 26 bodies up to depth 3, over F₂ and over F_p with p = 1000003, the query is outside the span. The researcher's own script also passes (677 bodies, 1,833,316 squares).

**What the obstruction is.** Write U and W for the two composites of P around the square from b₀₀ to b₁₁, by way of b₁₀ and b₀₁. The action squares and the d's give marked cells

L₀(a₀) ; U ⇒ L₁(a₁) and R₀(a₀) ; W ⇒ L₁(a₁).

If there is a marked cell U ⇒ W, cancelling the invertible W gives a marked cell L₀(a₀) ⇒ R₀(a₀). So one law, that the action on bodies commutes with changing the two factors in either order, repairs this square in any theory with these action squares, without heads (5). Each composition triangle alone does not give a marked repair. It repairs the example only through the unmarked heads (5).

The d's need not be heads. They can be three marked variables of a context, and the same query then fails over that context.

## 4. What the answer to Q2 does and does not say

- For the given presentation, S least and sufficient would follow from each triangle, hence hold in T by the intersection lemma, hence make T conservative. T is not. This is correct, also for infinite towers of diagrams.
- The sentence about recipes over all presentations compares recipes that prescribe one triangle at this presentation and something else elsewhere. Such recipes are not uniform. A law stated once for every signature, such as "the action preserves composition of cylinders", is not covered, and neither its sufficiency nor its minimality is decided.
- The answer gives no positive theorem. It says so in its last section. The prompt's "full coherent functor" remains the natural candidate, and §3 above shows that it does repair this square.
- §7 is correct, but rests on an added directed filler that is not an action. It rules out "necessary and sufficient" conditions on marked comparisons, not useful sufficient ones.

## 5. Consequences

- Conjecture 4.1′ of `r222-full-kernel.md` is false, as that note now records.
- For DES and BREP, having a cylinder action at every level is not enough. The actions must also respect composition of body changes, at least up to an `inv` cell, starting with the square U ⇒ W.

| Open item | Owner |
|---|---|
| Sufficiency of a uniform coherent functor on cylinders, body changes included (the positive half of Q2) | "Settle what the surface may identify" (S66(c)), proposed |
| U ⇒ W and its higher forms for DES and BREP | same thread, proposed |
| Agda for the counterexample (standard 9): the surface chain and the separation lemma | same thread, proposed |
