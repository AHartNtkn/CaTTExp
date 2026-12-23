# Three lost results that a user wants, proved with the present rules

*2026-12-23, ledger S108 (e). By "Find what was smuggled into the kernel", from the check of `lost-results-triage.md` (`reviews/lost-results-triage-check-2026-12-23.md`). Argument level, **read, and all results hold** (`reviews/colimits-fibre-by-fibre-check-2026-12-23.md`). The triage first sorted A and B under "not wanted", and C is a part of the old (T-init) and (T-coprod) that was not covered. I = ⟦D¹⟧. Core_k(Y) is the (∞,k)-core of `wanted-rows-derivations.md` §7, so Core₀ is the groupoid core. An n-category is `trunc n` in the sense of §4 there. (U1) is universality for pseudo pushouts, `descent-and-what-it-gives.md` §5, and (U1)⁻ is its form for cartesian fibrations.*

## 0. Outcome

| | Result | Example | Uses |
|---|---|---|---|
| A | An initial model built from (∞,k)-categories is an (∞,k)-category | a pushout, or a localisation, of (∞,1)-categories is one | Core_k only |
| B | Colimits and localisations of families are computed fibre by fibre | the fibre of Lan_f E at b is the colimit of E over f ↓ b | (U1)⁻ |
| C | Lists and finitely branching trees over n-categories form an n-category | lists of integers form a set; coproducts of sets are sets | descent, (gen), (img) |

No new rule is used.

## 1. Initial models of (∞,k)-categories

Let Δ be a signature with sorts X₁, …, X_m, k ≥ 0. Suppose that:
1. every fixed object of Δ that is the base of a sort, or occurs in the source of an operation, is an (∞,k)-category;
2. every operation into a sort has as its source a finite limit of fixed objects and sorts;
3. a cell entry of type → and dimension j ≤ k has a source S that is a groupoid built from fixed objects only;
4. all other cell entries are of type ≡, with any source.

> **Proposition A.** Every sort of μΔ is an (∞,k)-category. For k = 0 this is (O-init-g) at a groupoid. With no sort in a source it is (O-colim).

*Proof.* Write C_i := Core_k(X_i), with ι : C_i → X_i monic. A map from an (∞,k)-category to X_i factors through ι, uniquely.
1. *Bases.* A composite C_i → X_i → B is a map to the same base, so C is over the bases of Δ, and over the other cores by the factorisation.
2. *Operations.* The source F(C) is a finite limit of (∞,k)-categories, so it is one. So F(C) → F(X) → X_i factors through C_i.
3. *Cells of type →.* S ⊗ ⟦Dʲ⟧ ≃ S × ⟦Dʲ⟧, since S is a groupoid on the left (P(A, Dʲ) ≃ A × Dʲ, step 1 of Theorem 2 in `one-comparison-principle.md` §3, with `groupoid-on-the-left.md`; (C1′) is not used). That is a product of a groupoid and a j-category, so it is an (∞,k)-category, and the cell factors through C_i. Its boundary is the right one because ι is monic.
4. *Cells of type ≡* lift along ι because ι is monic. Nothing is asked of their source. Inverse data on operations are operations and cells of type ≡.
5. So C is a model and ι is a map of models. Initiality gives s : μΔ → C, and ι s ≡ 1 by uniqueness. ι is monic with a section, so it is an equivalence. ∎

*Examples.*
- *Pushouts and coequalisers* of (∞,k)-categories: conditions 3 and 4 hold with no cell of type →.
- *Localisation* A[w⁻¹], w : V ⊗ I → A: the entries are i : A → X, a cell c of type ≡ over V, and a filler |c| ≡ i ∘ w. The source of the filler is V ⊗ I, which need not be an (∞,k)-category. By step 4 this does not matter.
- *Free categories on a graph* with groupoids of vertices and edges, at k = 1.

*Why condition 3 is needed.* With A an (∞,1)-category, A ⊗ I has non-invertible squares. So the lax pushout of 1-categories is an (∞,2)-category in general, and not an (∞,1)-category.

*What it does not say.* "(∞,k)" bounds the directed cells and says nothing about truncation. A pushout of sets, such as S¹, is not a set.

## 2. Colimits of families, fibre by fibre

### 2.1 A fibre is a localisation

Let E → C be a fibration with transport α, and c : K → C any map. Put Q(E) := E ×_C (C ↓ c), with objects (e, k, u : p e → c k). There are maps

    R : Q(E) → c*E,  (e, k, u) ↦ (u_! e, k),        i : c*E → Q(E),  (e, k) ↦ (e, k, 1),

and a cell ζ : 1 → i R with components (ℓ_u, 1_k) : (e, k, u) → (u_! e, k, 1).

> **Lemma 1.** For every Z, precomposition with R is an equivalence from maps c*E → Z to the maps Q(E) → Z that invert ζ, with their cells of type ≡.

*Proof.* R i ≡ 1 by the unit a. R ζ is invertible, by Inv(α · ρ). So h R inverts ζ for every h. If g inverts ζ, then g ≡ g i R. The two assignments h ↦ h R and g ↦ g i are inverse to each other, on maps and on cells of type ≡. ∎

### 2.2 Colimits

> **Proposition B.** Let (E_v) be a finite diagram of fibrations over C and transport-preserving maps, with every index cell labelled. Let P be the colimit of the total objects.
> 1. P → C is a fibration, the maps E_v → P preserve transport, and a map P → F over C preserves transport iff its restrictions do. So P is the colimit in Fib(C).
> 2. For every c : K → C, c*P is the colimit of the c*E_v.

*Proof.* C ↓ c → C is a cartesian fibration, so Q(P) → P is one too, being its base change. By (U1)⁻, iterated over the index, Q(P) is the colimit of the Q(E_v).
1. Take c = 1_C, so that Q(E) = E ×_C [I, C]. The maps q_v α_v : Q(E_v) → E_v → P agree along the diagram, because its maps preserve transport. So they give α_P. The unit and associativity cells are glued in the same way. That α_P · ρ_P is invertible is a property, and it holds on every piece, so it holds on P: the object of invertible cells is monic in the object of cells. The last claim of 1 is the same argument.
2. A map g : Q(P) → Z inverts ζ_P iff each of its restrictions inverts ζ_v, by the same argument, since q_v preserves transport and so carries ζ_v to ζ_P. By Lemma 1, maps c*P → Z are the compatible families of maps c*E_v → Z. ∎

### 2.3 Localisation

Let w : V ⊗ I → E be a family of vertical arrows of E. For z in V over x and u : x → y in C, u_! w_z is an arrow of the fibre E_y. Suppose E → L := E[w⁻¹] inverts all of these too. (If not, add them to the family.)

> **Proposition B′.** L → C is a fibration, and c*L is the localisation of c*E at the arrows u_! w_z with u : x → c k.

*Proof.* L is the pushout of V ← V ⊗ I → E. By (U1)⁻, Q(L) is the pushout of V ×_C (C ↓ c) ← (V ⊗ I) ×_C (C ↓ c) → Q(E). The first map is the localisation in the direction of I, by (U1)⁻ for V ⊗ I → V (the step K2 of `reviews/yoneda-kan-check-2026-12-23.md`). So maps out of Q(L) are maps out of Q(E) that invert (w_z, u) for all z and u.
- At c = 1_C, q α sends (w_z, u) to u_! w_z, which L inverts by assumption. So α descends to L, and the laws hold as in Proposition B.
- For any c, Lemma 1 for L and for E says that maps c*L → Z are the maps c*E → Z that invert R(w_z, u) = u_! w_z. ∎

> **Corollary (pointwise Kan extension of families).** For f : A → B and a fibration E → A, the fibre of Lan_f E at b is E ×_A (f ↓ b), localised at the transport arrows of E. This is the colimit over f ↓ b of the fibres of E.

*Proof.* Lan_f E is the free fibration T_B(E) localised at the family W of `yoneda-kan-and-quotients.md` §3. The fibre of T_B(E) at b is E ×_A (f ↓ b). W consists of arrows w_{u,v}, and transport along v′ sends w_{u,v} to w_{u,v′v}, so W is closed under transport. Apply B′. ∎

> **Precisely (2026-12-23).** B′ uses (U1)⁻ for V ⊗ I → V, that is (C2)⁻, so descent at →, unless V is a groupoid. Without descent the corollary reads: the fibre at b is the pushout of E ×_A (f ↓ b) ← (V₀ ⊗ I) ×_B (B ↓ b) → V₀ ×_B (B ↓ b), with V₀ := T_A E. This is Proposition B, part 2, for the pushout of `yoneda-kan-and-quotients.md` §3. So a map out of the fibre inverts the transport arrows as a family over V₀ with v as a parameter. With (C2)⁻ the two agree (`reviews/kan-families-without-descent-check-2026-12-23.md` §3).

*What it is wanted for.* The corollary is the formula that people use to compute a Kan extension. `wanted-results.md` had it for functors into a category with colimits, and not for families.

## 3. Lists and trees

Let F(X) := ⊔ᵢ Aᵢ × X^{kᵢ}, a finite coproduct, with numerals kᵢ ≥ 0 and fixed objects Aᵢ. Let X := μF be the initial object with a map F(X) → X. Lists over A are F(X) = ⊤ ⊔ A × X. Binary trees with labels in A are ⊤ ⊔ A × X². A ⊔ B is the case with every kᵢ = 0.

> **Proposition C.** For n ≥ 0, if every Aᵢ is an n-category, then so is X.

When the Aᵢ are groupoids this is the Proposition of `descent-and-what-it-gives.md` §4.7 (P8), which also allows infinite branching and has been read. That covers n = 0, since a set is a groupoid. New here is the case of labels in a category.

*Proof for n ≥ 1.*
1. Let J be the initial model of the same signature with Core(Aᵢ) in place of Aᵢ. It is a groupoid by Proposition A. Recursion gives j : J → X.
2. *j is monic.* J → Core(X) is enough. Let D := J ×_{Core(X)} J over J. Both J and Core(X) are fixed points of the functor F for the Core(Aᵢ), since Core preserves products and coproducts. So over i(a, x₁, …, x_k) the fibre of D is the product of its fibres over the x_j. The locus where it is contractible is closed under the operations, so it is J.
3. *J ≃ Core(X).* Let M be the full image of J in X. By (img), Core(M) ≃ J. An operation Aᵢ × M^{kᵢ} → X sends the core Core(Aᵢ) × J^{kᵢ} into J. So it lands in M, by (gen) (`full-by-image.md` §3). So M is a model, M → X has a section, and it is monic. Hence M ≃ X and Core(X) ≃ J.
4. *The homs.* By §4.6 there, and since homs of a product are products, the homs from i(a, x₁, …, x_k) to i(b, y₁, …, y_k) are Hom(a, b) × ∏ Hom(x_j, y_j), and the homs between different summands are ∅.
5. Consider the x in J such that Hom_X(x, –), as a family over J, is `trunc (n − 1)`. This is a locus in J, a limit with entries over the groupoid J × J. By 4 it is closed under the operations, because ∅ and products of (n − 1)-categories are (n − 1)-categories for n ≥ 1. So it is J. By 3 and the definition of `trunc n`, X is an n-category. ∎

**More general signatures.** The same proof covers the following, with n ≥ 1.
- *Infinite branching:* sources A × [G, X] with G a groupoid and [–, –] the function object for ×. Core([G, X]) ≃ [G, Core(X)], since a map |W| × G → X from a groupoid lands in the core. So J in steps 1–3 is built with the same G. In step 4 the homs from x to y in [G, X] are the sections over g in G of Hom(x_g, y_g). This is a limit of (n − 1)-categories, so it is one.
- *Several sorts X₁, …, X_m, and sorts over a groupoid B* (vectors, over B = ℕ), with operations over given maps to B. Take all the cores J_i together. In step 2 the locus is over every J_i at once. It is a model over B, because the fibre of D over an operation is again made from the fibres at its arguments. In step 4 the operations over b ∈ B are A_b × ∏ (…), and the homs are taken over B, with a path in B as an extra factor. So they are families over the path objects of B, and the result is that X is `trunc n` over B. It is an n-category outright if B is an n-type too.

*Not covered:* branching over a G that is not a groupoid. There a map |W| × G → X need not land in the core, and step 3 fails as written. No wanted result has this shape.

## 4. Items

| Item | Owner |
|---|---|
| A reading of §§1–3 | done, `reviews/colimits-fibre-by-fibre-check-2026-12-23.md`. Its precisions for A and C: finite limits of (∞,k)-categories are (∞,k)-categories; Core preserves finite coproducts, since a map from a groupoid into A ⊔ B splits; the two fixed points in the proof of C are by Lambek's lemma; (gen) is derived from (cells) |
