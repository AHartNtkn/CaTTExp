# The cost of deciding a Gray-shaped CaTT side condition on shared terms

*A self-contained problem in the complexity of higher-categorical word problems.*

**What we are asking for.** A type theory for lax higher categories accepts a coherence when two cells of a free strict Gray-enriched category, given as images of terms, are equal (or are the two faces of the total cell). Terms are stored with sharing, so a term of size s can denote a cell whose Steiner support has size exponential in s. We ask for the exact complexity of this test on shared terms, in every dimension and every pasting diagram: a deterministic polynomial-time algorithm, or a reduction showing that one would give a deterministic polynomial-time algorithm for a problem not known to have one (polynomial identity testing for non-commutative or set-multilinear circuits being the candidate).

## 1. Setting

**Pasting diagrams and free models.** Let Γ be a finite globular pasting diagram, written uniquely as a wedge of suspensions Γ = ΣΘ₁ ∨ … ∨ ΣΘₙ with objects a₀, …, aₙ. λ is Steiner's chain-complex functor, ⊗ the tensor product of augmented directed complexes, ν Steiner's ω-category functor (R. Steiner, *Omega-categories and chain complexes*, HHA 2004). The free strict Gray-enriched category 𝔉(Γ) has objects aᵢ and homs 𝔉(Γ)(aᵢ, aⱼ) = ν(λΘᵢ₊₁ ⊗ … ⊗ λΘⱼ), composed by the canonical isomorphisms of tensors. A k-cell of a hom is a table x = (x₀^±, …, x_k^±) of non-negative integer chains on the Steiner basis (tensors θᵢ₊₁ ⊗ … ⊗ θⱼ of cells of the Θ's) with the usual boundary conditions. These complexes are loop-free with unital basis, so a cell is determined by its table, and two cells of one dimension with the same closed support are equal.

**Terms.** Terms are those of CaTT (Finster–Mimram, arXiv 1706.02866): variables, and coh_{Δ, t →_A u}[σ] with Δ a pasting context, t, u terms over Δ, σ a substitution into Δ. Each term over a pasting context Γ has an image ⟦t⟧ ∈ 𝔉(Γ): a variable goes to its generator; coh_{Δ,B}[σ] goes to the image under the Gray functor 𝔉(Δ) → 𝔉(Γ) induced by σ of the cell c_{Δ,B} below. Write τ_Δ for the total cell of 𝔉(Δ) (the tensor of the composites of the Θᵢ).

**The side condition SC(Δ, t →_A u).** Either
- (coherence) ⟦t⟧ = ⟦u⟧ and Var(t : A) = Var(u : A) = Var(Δ), with c = identity; or
- (operation) ⟦t⟧ = ∂⁻τ_Δ and ⟦u⟧ = ∂⁺τ_Δ, with c = τ_Δ.

Var(t : A) is the set of variables occurring in t or A; on derivable terms it is the set of variables in the closed support of ⟦t⟧.

**Shared input.** A term is given as a DAG (a straight-line program): a node is a variable or a coh whose head (Δ, t, u) and argument entries are earlier nodes. Size s is the number of nodes plus the total size of the pasting contexts. The question is the cost of deciding SC for one head, given the DAG of its endpoints and of all heads below, when every head below is already known to be accepted.

## 2. What is known

- **Explicit supports are exponential.** A term of DAG size O(n) can have support of size 3ⁿ, and source chains of size C(n, k). So computing tables explicitly is exponential.
- **An implemented symbolic method.** Supports kept as unions of products ("boxes") of factor supports, with an exact cover check, run in about n⁶ on n-fold wedges in practice. The cover check for general box unions is coNP-hard, so a polynomial bound needs that the supports occurring on valid terms are better behaved (for example, that residuals of molecule supports are molecule supports). No such bound is proved.
- **On one hom** (n = 1) 𝔉(Γ) = ν(λΓ) and SC is CaTT's variable test, which is polynomial.
- **An observation (not checked by a referee).** Fix the hom 𝔉(Γ)(a₀, aₙ). Each chain x_k^± of a cell lies in λΘ₁ ⊗ … ⊗ λΘₙ, so it is a set-multilinear polynomial with one variable block per factor, taken in the fixed factor order. Whiskering multiplies by a chain of a neighbouring block interval, and the tensor of cells multiplies chains on consecutive block intervals, so the tables of images might be computed by circuits whose product gates only join consecutive intervals. These are non-commutative (ordered) set-multilinear circuits of degree ≤ n. If that holds, equality of images is polynomial identity testing for such circuits, so it is in coRP (evaluate at random points; for set-multilinear polynomials commutative evaluation is faithful). Nested products such as P_k = a_k P_{k+1} a′_k + b_k P_{k+1} b′_k have exponential rank across the middle cut, so read-once (ROABP) methods do not apply directly. Two points of this are unverified: that substitution along σ acts on tables through such circuits (a Gray functor 𝔉(Δ) → 𝔉(Γ) induced by σ is determined by the images of generators, but its action on chains is not obviously linear), and that the Var condition and the operation clause reduce to the same kind of test.
- **Related.** Polynomial identity testing for non-commutative formulas and ABPs is deterministic polynomial (Raz–Shpilka 2005); for non-commutative circuits of polynomial degree it is in coRP (Bogdanov–Wee 2005) and deterministic polynomial time is open. Word problems for compressed words (straight-line programs) are polynomial (Plandowski; Lohrey's survey, 2012).

## 3. Questions

**Q1 (main).** Over all finite pasting diagrams and all dimensions, what is the complexity of deciding SC(Δ, t →_A u) on shared input? Specifically:
1. Is it in deterministic polynomial time? If yes, give the algorithm.
2. If not known, is it polynomial-time equivalent (in either direction) to polynomial identity testing for non-commutative set-multilinear circuits of polynomial degree? A reduction from that problem to SC would show that a deterministic polynomial algorithm is not expected without a breakthrough. A reduction to it would put SC in coRP.

**Q2 (the key structural step).** Is the image ⟦t⟧ of a shared term computable, in time polynomial in s, as a family of ordered set-multilinear circuits for its chains (one per dimension and sign) on the Steiner basis of the target hom? If not, what is the right succinct representation of images of shared terms?

**Q3 (fallback).** Q1 for n ≤ 2 summands with positive-dimensional Θᵢ, or for terms of fixed dimension.

## 4. What counts as a solution

A complete answer to Q1 (an algorithm, or reductions both ways to a named problem); or Q2 with its consequence for Q1; or Q3.
