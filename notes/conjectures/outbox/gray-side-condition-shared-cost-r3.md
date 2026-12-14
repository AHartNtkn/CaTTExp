# Is equality of shared cells in free Gray-enriched categories as hard as unambiguous-grammar slice equality?

*A self-contained problem in the complexity of higher-categorical word problems.*

**What we are asking for.** Terms of a CaTT-style type theory, stored with sharing, denote cells of free strict Gray-enriched categories on globular pasting diagrams. Deciding whether two parallel shared terms denote the same cell is known to reduce, deterministically in polynomial time, to equality of the length-n slices of two unambiguous context-free grammars (n in unary), a problem in coRP whose deterministic complexity is open. We ask for the reverse direction, as one theorem covering all pasting diagrams and dimensions: **a polynomial-time reduction from unambiguous slice equality to equality of parallel shared terms whose heads are all accepted**, or a proof that the term problem is strictly easier (a deterministic polynomial algorithm for it).

## 1. Setting

**Steiner complexes and tables.** λ is Steiner's chain-complex functor, ⊗ the tensor product of augmented directed complexes (∂(x ⊗ y) = ∂x ⊗ y + (−1)^{|x|} x ⊗ ∂y), ν Steiner's ω-category functor (R. Steiner, *Omega-categories and chain complexes*, HHA 6 (2004), arXiv math/0403237). For K with a strongly loop-free unital basis, a k-cell of νK is a table (x₀^±, …, x_k^±) of non-negative chains with x_k⁻ = x_k⁺, ∂x_j^± = x_{j−1}⁺ − x_{j−1}⁻, ε(x₀^±) = 1. Rows have 0/1 coefficients (Steiner Thm 6.2(iii)).

**Free models.** A finite globular pasting diagram is Γ = ΣΘ₁ ∨ … ∨ ΣΘₙ with outer vertices a₀, …, aₙ. The free strict Gray-enriched category 𝔉(Γ) has homs 𝔉(Γ)(aᵢ, aⱼ) = ν(λΘᵢ₊₁ ⊗ … ⊗ λΘⱼ). Its total cell τ_Γ is the tensor of the composites of the Θᵢ.

**Terms.** CaTT terms (Finster–Mimram, arXiv 1706.02866): variables and coh_{Δ, t →_A u}[σ], with Δ a pasting context, t, u terms over Δ of type A, σ a substitution into Δ. Each term over Γ has an image ⟦t⟧ ∈ 𝔉(Γ): variables go to generators; coh_{Δ,B}[σ] goes to the image under the Gray functor 𝔉(Δ) → 𝔉(Γ) induced by σ of c_{Δ,B}, where c is the identity on ⟦t⟧ if the head is accepted by the **coherence clause** (⟦t⟧ = ⟦u⟧ and Var(t : A) = Var(u : A) = Var(Δ)) and τ_Δ if accepted by the **operation clause** (⟦t⟧ = ∂⁻τ_Δ, ⟦u⟧ = ∂⁺τ_Δ). Terms are given as a DAG of size s in which every head is accepted.

**Encoding.** Indeterminates X_{i,b} (factor i, basis element b of λΘᵢ); b_{p+1} ⊗ … ⊗ b_q ↦ X_{p+1,b_{p+1}} ⋯ X_{q,b_q}. An ordered set-multilinear circuit has interval-labelled gates; sums join equal intervals, products join adjacent intervals in order.

**EQ.** Given a DAG of accepted terms over Γ and two parallel terms t, u in it, decide ⟦t⟧ = ⟦u⟧.

**USE (unambiguous slice equality).** Given two unambiguous context-free grammars G₁, G₂ and n in unary, decide L(G₁) ∩ Σⁿ = L(G₂) ∩ Σⁿ.

## 2. What is known (all proved)

1. **Circuits for images.** In deterministic polynomial time one builds subtraction-free ordered set-multilinear circuits for every row of every image (O(s⁴) gates). Substitution acts on tables by an augmentation-preserving positive chain map, i.e. by indeterminate substitution X_{i,b} ↦ (top chain of σ(Σb)). The top chain of an operation head is Π_i Σ_{b top in Ψ_i} T_{σ(Σb)}; that of a coherence head is 0 (or 1 in global dimension 1). Every live gate has 0/1 coefficients.
2. **EQ ≤ USE.** For parallel t, u, ⟦t⟧ = ⟦u⟧ iff their top chains agree, and equality of two 0/1 ordered set-multilinear circuits is polynomially equivalent to USE (gates as nonterminals; CYK for the converse). So EQ ∈ coRP. Deterministic polynomial time for USE is open (V. Makarov, *Checking whether two unambiguous context-free grammars describe the same set of strings of length n*, DLT 2025: randomized; Kimelfeld–Martens–Niewerth, ICDT 2025: deterministic for right- or left-linear grammars only, and the general uniform-length case does not convert polynomially to automata).
3. **Deterministic cases.** The operation clause, the Var clause, contexts with a bounded number of positive-dimensional Θᵢ, endpoints of bounded dimension, and equality after the strict collapse 𝔉(Γ) → ν(λΓ) are all deterministic polynomial.
4. **Constraints on realizations.** Nonnegative cycles in positive degree vanish, so the top chains of two parallel cells are never related by strict inclusion. Hence no reduction can map circuits P, Q to top chains R + E(P), R + E(Q) with a common positive background R and positive monomial map E.
5. **Table-level realization.** Every 0/1 ordered set-multilinear P on n blocks (block i with mᵢ letters) is encoded injectively as the top row F_P = τ⁻_{N−1} + ∂[D_P] of a valid cell on the hom ⊗ᵢ (Lᵢ ⊗ Lᵢ) (Lᵢ a path with mᵢ edges, N = 2n), all these cells parallel, where D_P is the downset of top cubes of oriented rank < R = Σ(mᵢ − 1) together with the cubes E(a) = ⊗ᵢ(e_{i,aᵢ} ⊗ e_{i,aᵢ}), a ∈ supp P. F_P has a polynomial signed circuit. A polynomial monotone circuit for F_P would give monotone circuits for complements of supports (a facet pattern of F_P has coefficient 1 − [a ∈ supp P]). Whether F_P, or any other injective encoding, is the image of a polynomial-size accepted term DAG is unknown.
6. **Operation-only terms** realize at least the three-direction Gray cube; their top chains are never zero.

## 3. Questions

**Q1 (main).** Is there a polynomial-time reduction USE ≤ EQ, i.e. a polynomial-time map from pairs of unambiguous grammars (with n in unary) to pasting diagrams Γ with accepted term DAGs and parallel terms t, u such that ⟦t⟧ = ⟦u⟧ iff the slices agree? If not, give a deterministic polynomial algorithm for EQ, exploiting a property of images of accepted terms (for example: positivity of every gate, the coherence-clause constraint that coherence endpoints have full variable support, or the structure of operation heads) that general 0/1 circuits lack.

**Q2.** The same for the operation-only fragment (every head accepted by the operation clause).

**Q3.** Characterize the polynomials that are top chains of images of polynomial-size accepted term DAGs, in terms of circuit classes (for example: exactly the 0/1 ordered set-multilinear polynomials with polynomial monotone circuits whose gates satisfy a stated boundary condition), well enough to decide Q1.

## 4. What counts as a solution

A reduction for Q1 (with proof that the produced heads are accepted), or a deterministic polynomial algorithm for EQ; otherwise Q3 with its consequence for Q1, or Q2.
