# The Gray tensor has one coherent structure

*2026-12-27, ledger S139 (P-3). Thread "Check the universe's lax structure". Argument level, **read, holds** (`reviews/gray-tensor-is-rigid-check-2026-12-27.md`). It came out of the reading in `reviews/directed-universe-lax-structure-reading-2026-12-27.md`. It combines two arguments of the researchers: the induction of `conjectures/outbox/directed-universe-currying.md` and the cube calculation of `conjectures/outbox/directed-universe-rigidity.md`, §§1–3. The combination is new.*

## 0. Outcome

V is the (∞,1)-category of small ω-categories, functors and invertible transformations. T_r : Vʳ → V is the r-fold Gray tensor, and Nat is a space of natural transformations of functors into V, invertible or not.

> **Theorem R.** Nat(T_r, T_r) is contractible, for every r, uniformly in r.

> **Corollary 1.** Up to contractible choice there is exactly one monoidal structure on V whose binary tensor is merely equivalent to ⊗. It is built from unit and associativity comparisons that merely exist. **No pentagon or triangle has to be checked.**

*What is gained over the outbox.* Two proofs were given there.

| | Shows | Needs beyond the common part |
|---|---|---|
| Currying, then representability §§2–5 | Nat(T_r, T_r) is a set; one structure exists | the marked comparisons, the pentagon and triangle, a normalisation of bracketings, the incoming-arrow lemma |
| Rigidity through density | Nat(T_r, T_r) is contractible | density of strings of suspensions in each dimension (density §§4–5) |
| Here | Nat(T_r, T_r) is contractible | nothing |

The common part is: Theorem T with the block comparisons (`conjectures/outbox/directed-universe-blocks.md`), the ordered residuals, the nerve in families (Theorems C to F of `segal-families-by-modules.md`), and the tower of cores with its convergence (density §§1–3), which uses Whitehead and (cells). Strings of suspended cubes are still used, one at a time, as retracts of cubes (rigidity §4).

## 1. Transformations are seen by cubes

Notation of the currying note: Q_a is the a-cube, E_P F(j) = Map(P, F j) for F : J → V, N_m X is degree m of the nerve with vertices Core(X), W(m, a) is the string of m copies of ΣQ_a, and K_d X keeps the cells of dimension ≤ d. Let (F_i) be a family of diagrams J → V such that

    Nat_J(E_{Q_a} F_i, E_{Q_b} F_j) is a set for all i, j, a, b.                    (1)

By currying §1 all Nat_J(F_i, F_j) are sets, and so are all Nat_J(K_d F_i, K_d F_j).

> **Lemma 1.** Let φ, ψ : F_i → F_j with E_{Q_a} φ = E_{Q_a} ψ for every a. Then φ = ψ.

*Proof.* First K_d φ = K_d ψ, by induction on d, for all families with (1) at once.
- *d = 0.* K₀ is Core, which is E_{Q₀}.
- *d + 1.* The nerve is fully faithful and N_m K_{d+1} ≃ K_d N_m, so K_{d+1} φ is given by the map of simplicial diagrams with degrees K_d N_m φ. These diagrams lie in a full subcategory of Fun(J, V) whose homs are sets. There a map of simplicial diagrams is determined by its degrees. So it is enough that K_d N_m φ = K_d N_m ψ for each m. The family of the N_m F_i has (1), by currying §1. Moreover E_{Q_a}(N_m φ) is E_{W(m,a)} φ. For a retraction W → Q → W of W(m, a) from a cube, E_W φ is the composite E_W F_i → E_Q F_i → E_Q F_j → E_W F_j with E_Q φ in the middle. So E_W φ = E_W ψ, and the induction hypothesis applies.

Now F_i is the colimit of the K_d F_i, and φ restricted to K_d F_i is K_d φ followed by the counit of F_j. So φ = ψ. ∎

## 2. Tensors are seen on tuples of cubes

L_{a,r}(X₁, …, X_r) = Q_a ⊗ X₁ ⊗ … ⊗ X_r, bracketed to the left. By currying §2 all Nat(L_{a,r}, L_{b,r}) are sets.

> **Lemma 2.** Let φ, ψ : L_{a,r} → L_{b,r} agree at every tuple of cubes. Then φ = ψ.

*Proof.* Induction on r, for all a and b at once. At r = 0 there is one tuple, the empty one. At r + 1 write X for the first variable, U for the others, and R_a(U, Y) for the object with Map(X, R_a(U, Y)) ≃ Map(L_{a,r+1}(X, U), Y). By Yoneda φ is the same as a map φ♯ : R_b → R_a of diagrams on (Vʳ)ᵒᵖ × V, and this family has (1), by currying §2. By Lemma 1 it is enough to compare E_{Q_c} φ♯ and E_{Q_c} ψ♯ for each c. On Map(L_{b,r+1}(Q_c, U), Y) the first is composition with the component φ_{(Q_c, U)}. By Yoneda in Y it is therefore the transformation φ_{(Q_c, –)} between functors of U. Its source and target are L_{a+c,r} and L_{b+c,r}, by a fixed equivalence Q_a ⊗ Q_c ≃ Q_{a+c} and the same for b. At a tuple of cubes U it agrees with ψ_{(Q_c, –)}, by assumption. So the two are equal by the hypothesis for r. ∎

## 3. Proof of Theorem R

Let α : T_r → T_r. By rigidity §§1–3 its component at a tuple of cubes of total dimension N is an endomorphism of Q_N, up to a fixed equivalence, and it is the identity: by naturality and induction on N it is the identity on every face, and a map from Q_N into a gaunt N-thin object is determined by its faces. T_r is L_{0,r} up to the unit comparison. So α agrees with the identity at every tuple of cubes, and α = 1 by Lemma 2. Since Nat(T_r, T_r) is a set, it is contractible. All inductions allow r in ℕ as a parameter. ∎

## 4. One coherent structure

*Proof of Corollary 1. Existence.* This is the Proposition of `conjectures/outbox/directed-universe-oriented.md` §4, whose second check is Theorem R. For α : [m] → [n] let B_α : Vⁿ → Vᵐ be the block functor. The blocks note gives equivalences B_id ≃ 1 and B_β B_α ≃ B_{αβ}, merely. The space of self-equivalences of B_α is a product of those of the T_r of its blocks, so it is contractible. In Δᵒᵖ × Cat take the objects ([n], Vⁿ), and over α the component of B_α. By Theorem A of `objects-from-homs.md` these are the arrows of a category 𝓛. The projection 𝓛 → Δᵒᵖ is fully faithful and hits every object, so it is an equivalence. Its inverse followed by the projection to Cat is the structure M.

*Uniqueness.* Let M′ → Δᵒᵖ be any cocartesian fibration with M′₁ ≃ V and invertible Segal maps, with binary transport merely equivalent to ⊗. Its unit e has e ≃ e ⊗ 1 ≃ 1. Every transport is made from projections, binary tensors and units, so it is merely a B_α. So M′, with its identifications M′_n ≃ Vⁿ, is a section of 𝓛 → Δᵒᵖ, and the space of sections is contractible. The identifications are no extra choice: once M′₁ ≃ V is fixed, two choices at n differ by a self-equivalence of Vⁿ that commutes with the projections, merely, and the component of the identity among these is contractible, by Theorem R at r = 1. ∎

**Consequences for the outbox notes.**
1. *The three constructions of the coefficient agree:* by currying, by operators on tests, and by rigidity.
2. *The lax universe H is determined by the functor ⊗.* The recognition of H in pseudo-part §1 was stated relative to a chosen coherent coefficient. That choice is contractible.
3. *Change of level.* The larger coefficient restricted to the smaller V is a structure with the same binary tensor, so it is the smaller coefficient.
4. *The cartesian comparison* M_p ≃ M_× of pseudo-part §3 follows in the same way. A transformation from a product functor to one of its projections is a transformation of the identity of V. So Nat(Π_r, Π_r) is a power of Nat(T₁, T₁), which is contractible, and there is one structure with binary tensor ×.
5. *Formula (8) of the currying note* holds with μ the only natural equivalence there is. The marked comparison is that one, so the substitution formula is unchanged.

**In the relative setting** of currying §5 the proof is the same, with C in place of V: Lemmas 1 and 2 use only the tests listed there. For a family that does not pass these tests, the structure is restricted from the ambient one, and no uniqueness is claimed on the smaller family.

## 5. How large the family has to be

Currying §5 lists the closure needed for one family: the point, I, ⊗, both residuals, pullbacks, cores, mapping spaces, homs, nerve degrees, and realisations of Segal diagrams. In the full model this holds for the ω-categories of size < κ, for **any uncountable strong limit cardinal κ**, for example ℶ_ω:
- L(A, B), Map(A, B) and the other residual have size at most 2^λ for some λ < κ;
- a realisation has the vertices X₀ and the homs of X₁, so it is no larger than they are;
- ⊗ is generated by the pairs of cells.

Regularity of κ is not used. A universe needs it, for totals over a small base. So **the coherent lax structure does not need an inaccessible cardinal**. In the axiom for a universe, only closure under totals has that strength.

## 6. Reading

`reviews/gray-tensor-is-rigid-check-2026-12-27.md`. It checks Lemmas 1 and 2, Theorem R, Corollary 1 and §5.
