# Sketched rows of the literature list, written out

*2026-12-23, ledger S125. "List wanted results from the literature", at the coordinator's request. By hand, argument level. **§§1 to 9 (Propositions and Theorems 1 to 17) are read** (`reviews/sketched-rows-check-2026-12-23.md`): they hold, with the points R-1, C-1, M-1 and M-2 there written in. **Theorem 13a and §§10 to 12 (Theorems 18 to 24 and Proposition 25) are read too** (`reviews/sketched-rows-check-2-2026-12-23.md`): they hold, with the points S-1 to S-5 there written in, of which Lemma 13b (S-1) is by the reader. It is read as well, with one step added, and so is the repair of Theorem 23 (`reviews/lemma-13b-and-theorem-23-reading-2026-12-23.md`). **§§13 to 15 are read** (`reviews/sketched-rows-13-15-check-2026-12-23.md`): they hold, and P30-1, P31-1, P38-1 and G12-1 are written in. **§§16 and 17 are read** (`reviews/sketched-rows-16-17-check-2026-12-23.md`): they hold, and P39-1, P41-1, P45-1 and P46-1 are written in. **§§18 and 19 are read** (`reviews/sketched-rows-check-3-2026-12-23.md`): they hold, and D-1, I-1, V-1 and K-1 to K-3 are written in. Proposition 35a is **read** (`reviews/sketched-rows-reals-and-bisimulation-check-2026-12-23.md`): it holds, and the lemma asked for there is written in. Theorem 38a was found open there (G38-1). The second version, Theorems 38a to 38c, is **read** (`reviews/cauchy-reals-second-version-check-2026-12-23.md`): it holds, and R-1 to R-6 are written in. The rows are those that `wanted-results-literature-compared.md` §0.2 counts as sketched, taken in the order of its §0.3. First batch, §§1–5: A9, A11, A12, A15, B12, B13, B17, B20, B22, E8, F4. Second batch, §§6–9: C1, C11, C14, E1, G4, H1. Third batch, §§10–15: A16, B8, B16, B18, B19, B28, C12, C13, E2, E21, F5, F10, F12, F14, F16, F20, G6, G9, G12, G13, H7, H9, H10. Fourth batch, §§16–19: A24, C10, C16, C20, C23, D13, D16, D23, E4, E9, E17, E20.*

No new rule. Categories are (∞,1)-categories. A *family* here has groupoids as fibres, and |X| is X with its arrows inverted. "Representable at each object" means that a family over Zᵒᵖ × C, or the dual, has a first object in each fibre over Z. Then it belongs to a functor of z (`pointwise-kan-extension.md`). This is used throughout.

## 1. Ends, modules, and Kan extension

### 1.1 Ends and Fubini (A11)

For T : Jᵒᵖ × J → C a **wedge** with vertex z is a map of families Hom_J → Hom_C(z, T(–, –)) over Jᵒᵖ × J. An **end** of T is an object e with a universal wedge, so Hom_C(z, e) ≃ wedges(z), naturally in z. Coends in C are ends in Cᵒᵖ.

> **Proposition 1 (Fubini).** Let T : Jᵒᵖ × J × Kᵒᵖ × K → C, and suppose that the end E(k, k′) over J exists for all k, k′. Then an end of E over K is the same as an end of T over J × K. So if the ends over K exist too, the two iterated ends agree.

*Proof.* E is a functor on Kᵒᵖ × K, as wedges over J are representable at each (k, k′). Hom_{J×K} is Hom_J × Hom_K. A map of families Hom_J × Hom_K → Hom_C(z, T) over the product of the bases is, by currying along the projection to Kᵒᵖ × K, a map Hom_K → W over Kᵒᵖ × K, with W(k, k′) the groupoid of J-wedges of T(–, –, k, k′) with vertex z. By hypothesis W ≃ Hom_C(z, E). So wedges of T over J × K are wedges of E over K, naturally in z. For the last sentence exchange J and K. ∎

### 1.2 Modules and their composition (A12)

A **module** P : A ⇸ B is a family over Aᵒᵖ × B. For Q : B ⇸ C let

    (P ⊗ Q)(a, c)  :=  | ∫P(a, –) ×_B ∫Q(–, c) | .

The total object ∫P(a, –) → B is covariant, and ∫Q(–, c) → B is contravariant. Localising the fibres of a family over Aᵒᵖ × C gives a family again (`localisation-of-families.md`). So P ⊗ Q is a module.

> **Proposition 2.** (a) Maps of modules P ⊗ Q → R are the maps P(a, b) × Q(b, c) → R(a, c) that are natural in a and c and form a wedge in b. (b) (P ⊗ Q) ⊗ R ≃ P ⊗ (Q ⊗ R), both being the localisation of the triple fibre product. (c) P ⊗ Hom_B ≃ P and Hom_A ⊗ P ≃ P.

*Proof.*
- (a) R has groupoids as fibres, so maps out of the localisation are maps out of ∫P(a, –) ×_B ∫Q(–, c). An object of this is a triple (p, b, q), and an arrow from (p, b, q′β) to (β p, b′, q′) for β : b → b′. So such a map is a family of maps P(a, b) × Q(b, c) → R(a, c) with a path between the two values for each β, and with all coherence. That is the wedge condition.
- (b) Localising a total object over a base at all arrows may be done first in the fibres. For ((P ⊗ Q) ⊗ R)(a, d) the base is ∫R(–, d) → C, and the family over it is c ↦ ∫P(a, –) ×_B ∫Q(–, c). So the result is |∫P(a, –) ×_B ∫Q ×_C ∫R(–, d)|. The other bracketing gives the same.
- (c) (P ⊗ Hom_B)(a, b) is |∫P(a, –) ×_B (B ↓ b)|. The inclusion of P(a, b), as the objects over 1_b, has a left adjoint: (p, β : b′ → b) ↦ β p. So the localisations agree (`literature-rows-written-out.md` §5, the remark on adjoints after Corollary 9), and P(a, b) is a groupoid. The other case is dual. ∎

*Not covered:* one object with all modules between the members of a given family of categories, with all coherence of ⊗. For algebras and bimodules it is `objects-from-homs.md` §2.3.

### 1.3 The two Yoneda lemmas for modules (B12)

> **Proposition 3.** Let E : A ⇸ B be a module. (a) Maps Hom_A(–, a) × Hom_B(b, –) → E are the points of E(a, b). (b) For f : A → B, maps Hom_B(f –, –) → E of modules are the maps Hom_A → E(–, f –) of modules A ⇸ A, by restriction along 1 × f. For g : B → A, maps Hom_A(–, g –) → E are the maps Hom_B → E(g –, –).

*Proof.* (a) Hom_A(–, a) × Hom_B(b, –) is the family represented by the object (a, b) of A × Bᵒᵖ. Use Yoneda. (b) Fix a. The family Hom_B(f a, –) is represented by f a, so maps from it to E(a, –) are the points of E(a, f a). With a as a variable, both sides are the wedges of (a, a′) ↦ E(a, f a′): on the left, maps natural in a out of a family that is represented in the second variable; on the right, maps out of Hom_A. ∎

### 1.4 The calculus of modules (B13)

A **cell** from a list P₁ : A₀ ⇸ A₁, …, P_n : A_{n−1} ⇸ A_n to Q : B₀ ⇸ B₁ along f : A₀ → B₀ and g : A_n → B₁ is a map of modules from P₁, …, P_n to Q(f –, g –): natural in A₀ and A_n, and a wedge in the others. For n = 0 it is a map Hom_{A₀} → Q(f –, g –).

> **Proposition 4.** (a) *Restriction.* Every cell along f, g factors in one way through the cell Q(f, g) → Q. (b) *Units.* Cells from a list with a unit Hom_A in some place are the cells from the list without it. (c) *Composites.* Cells from a list with neighbours P, P′ are the cells from the list with P ⊗ P′. (d) *Companions and conjoints.* For f : A → B the modules Hom_B(f –, –) and Hom_B(–, f –) are a companion and a conjoint of f, and Hom_B(f –, –) ⊣ Hom_B(–, f –).

*Proof.* (a) By definition. (b), (c) Proposition 2. (d) Both are restrictions of the unit of B, along (f, 1) and (1, f). The companion cells are the action of f on homs, Hom_A → Hom_B(f –, f –), and the identity of Hom_B(f –, –). Their two composites are identities, since f sends 1_a to 1_{f a}. The unit of the adjunction is Hom_A → Hom_B(f –, f –) ≃ Hom_B(f –, –) ⊗ Hom_B(–, f –), by Proposition 2(c) in the form (a restriction of Hom_B ⊗ Hom_B). The counit is composition in B, Hom_B(–, f –) ⊗ Hom_B(f –, –) → Hom_B, a wedge in A since f is a functor. The triangle laws are the unit laws of B. ∎

Here "virtual equipment" means these four properties for cells between given categories. One object with all cells needs a universe, or a given family.

### 1.5 Everything is a Kan extension (A9)

For f : A → B and T : A → C, Lan_f T is a functor with a cell T → (Lan_f T) f through which every cell T → S f factors in one way.

> **Proposition 5.**
> 1. *Colimits.* For p : J → ⊤, Lan_p T is the colimit of T.
> 2. *Yoneda.* For c : ⊤ → C the family Hom_C(c, –) is the Kan extension of the point along c. The universal property is Hom(Hom_C(c, –), F) ≃ F(c).
> 3. *Adjoints.* If f ⊣ R, then Lan_f T ≃ T R for every T. Conversely, R with η : 1 → R f is a right adjoint of f iff it is Lan_f 1 and f keeps this extension: f R is Lan_f f with the cell f η.

*Proof.* 1. A functor S : ⊤ → C is an object z, and a cell T → S p is a cocone on T with vertex z. 2. is the Yoneda lemma as stated. 3. Precomposition turns f ⊣ R into (– ∘ R) ⊣ (– ∘ f), with the unit T η. That is Lan_f T ≃ T R. For the converse, 1_f : f → 1_B f factors through f η, as ε f · f η = 1_f with ε : f R → 1. This is one triangle law. For the other, R ε · η R : R → R satisfies (R ε · η R) f · η = R ε f · η R f · η = R ε f · R f η · η = η. So it is 1 by uniqueness. ∎

## 2. Reflections and factorisations

### 2.1 Idempotent monads (B22)

> **Theorem 6.** Let T : C → C and η : 1 → T with η T and T η invertible. Let D be the full image of T. Then T : C → D is left adjoint to the inclusion, with unit η. Every reflective full subcategory arises in this way, and it is the category of the algebras of its monad.

*Proof.* Let c be in C and d in D. We need that P := (– ∘ η_c) : Hom(T c, d) → Hom(c, d) is invertible. η_d is invertible, as d is merely some T c′. This is a property, so "merely" is enough. Put S(g) := η_d⁻¹ · T g.
- P S(g) = η_d⁻¹ · T g · η_c = η_d⁻¹ · η_d · g = g.
- S P(h) = η_d⁻¹ · T h · T η_c. By naturality of η at h, η_d⁻¹ · T h = h · η_{T c}⁻¹. So S P(h) = h · θ with θ := η_{T c}⁻¹ · T η_c, which is invertible. So S P is invertible.

So P has a right inverse and a left inverse. An adjoint L follows from universal arrows at each object. On arrows it is T, by naturality of η. Conversely let L ⊣ U with U fully faithful. Then ε is invertible (`standard-results-written-out.md` Proposition 5), so for T := U L both η T and T η have invertible composites with U ε L, by the triangle laws, and are invertible. *Algebras.* The functor L is onto D, so the monad in the sense of `monads-and-fractions.md` §1 is D itself, with j := L. An algebra is a contravariant family P over D with P(j –) ≃ Hom_C(–, x). Then Hom_C(–, x) inverts η_x. So there is r : T x → x with r η_x = 1, and x is a retract of T x. Then η_x is a retract of η_{T x}, so it is invertible, and x is in D. The element of P(j x) for 1_x gives a map m : Hom_D(–, j x) → P over D. At j c it is Hom_D(j c, j x) ≃ Hom_C(c, T x) ≃ Hom_C(c, x), the last by η_x, which is invertible. So m is an equivalence, by Lemma M there. Hence algebras are the objects of D, and κ is fully faithful by Yoneda. ∎

### 2.2 Factorisation systems (A15)

Arrows l : a → b and r : x → y are **orthogonal** if Hom(b, x) → Hom(a, x) ×_{Hom(a, y)} Hom(b, y) is invertible. A **factorisation system** is a pair of loci 𝓛, ℛ of arrows of C, closed under equivalence, with each l in 𝓛 orthogonal to each r in ℛ, such that each arrow is merely r l with l in 𝓛 and r in ℛ.

> **Proposition 7.** The factorisation of an arrow is unique, with all higher cells. It is a functor on Ar(C), and the full subcategory of Ar(C) on ℛ is reflective.

*Proof.* Let g = r l with l : x → z, r : z → y, and let r′ : x′ → y′ be in ℛ. Compare Hom_{Ar}(r, r′) → Hom_{Ar}(g, r′), by composition with (l, 1) : g → r. Over a fixed y → y′ the fibre on the left consists of the maps z → x′ over y′. The fibre on the right consists of the maps x → x′ over y′. By orthogonality of l and r′ for the square with sides x → x′ and z → y → y′, they agree. So (l, 1) : g → r is a universal arrow from g to ℛ. Such arrows are unique, so the groupoid of factorisations of g is ⊤, and "merely" can be dropped. An adjoint follows from universal arrows at each object. ∎

*For a given class.* If S is a family of arrows, the objects x with x → ⊤ orthogonal to S are the S-local ones. If they are reflective, Theorem 6 applies. The existence of the factorisation for a given S is row A16.

## 3. Stable categories

### 3.1 Three definitions agree (B17)

Let C have a zero object, pushouts and pullbacks. ΣX is the pushout of 0 ← X → 0 and ΩX the pullback of 0 → X ← 0. So Σ ⊣ Ω.

> **Theorem 8.** These are equivalent: (a) Σ and Ω are inverse to each other; (b) a square is a pushout iff it is a pullback; (c) a sequence X → Y → Z with a zero homotopy is a fibre sequence iff it is a cofibre sequence.

*Proof.* (b) ⟹ (c) is a special case. (c) ⟹ (a): X → 0 → ΣX is a cofibre sequence, so it is a fibre sequence, which says X ≃ ΩΣX by the unit. The counit is dual.

(a) ⟹ (b). Let S be a pushout square, with corners S(∅) = A, S(1) = B, S(2) = B′, S(12) = Q. For T ⊂ {1, 2} let

    S′(T)  :=  lim over the non-empty U ⊂ {1, 2} of  S(T ∪ U) .

So S′(∅) = B ×_Q B′, S′(1) ≃ B, S′(2) ≃ B′ and S′(12) = Q. S′ is a pullback square. There are maps of squares S → S′ → ΩΣ S.
- The first is given by S(T) → S(T ∪ U).
- For the second, S(T ∪ {1, 2}) is the pushout of S(T ∪ {1}) and S(T ∪ {2}) under S(T), for each T, because S is a pushout. So there is a map S(T ∪ {1, 2}) → 0 ⊔_{S(T)} 0 = Σ S(T), together with S(T ∪ {1}) → 0 and S(T ∪ {2}) → 0. The limit over U of the targets is ΩΣ S(T).
- The composite S(T) → ΩΣ S(T) is the unit: the homotopy of the square S(T), S(T ∪ 1), S(T ∪ 2), S(T ∪ 12) goes to the one of the defining square of Σ S(T).

By (a) the composite is invertible. So S is a retract of the pullback square S′. A retract of a pullback square is one, since the comparison map is a retract of an invertible map. So S is a pullback. The other direction is the dual. ∎

This is C. Rezk's argument ([arXiv:0812.1324](https://arxiv.org/abs/0812.1324), Lemma 1.1) for the identity functor and squares: S(T ∪ U) is his 𝒳_U(T). In the literature the theorem is J. Lurie, *Higher Algebra*, Proposition 1.4.2.11 with 1.1.3.4. As there, *pushouts are pullbacks* needs only that X → ΩΣX is invertible, and *pullbacks are pushouts* only that ΣΩX → X is.

### 3.2 t-structures (B20)

A **t-structure** on a stable category C is a pair of loci of objects C_{≥0} and C_{≤−1}, closed under equivalence, with C_{≥0} closed under Σ and C_{≤−1} under Ω, such that Hom(X, Y) ≃ ⊤ for X in C_{≥0} and Y in C_{≤−1}, and for each X there is merely a fibre sequence X′ → X → X″ with X′ in C_{≥0} and X″ in C_{≤−1}.

> **Proposition 9.** The inclusion of C_{≥0} has a right adjoint τ_{≥0}, the inclusion of C_{≤−1} has a left adjoint τ_{≤−1}, and τ_{≥0} X → X → τ_{≤−1} X is a fibre sequence. The homs of the heart, C_{≥0} ∩ Σ C_{≤−1}, are sets.

*Proof.* Let Z be in C_{≥0}. Hom(Z, X′) is the fibre of Hom(Z, X) → Hom(Z, X″) ≃ ⊤, so X′ → X is a universal arrow. So it is unique, "merely" can be dropped, and the adjoint exists. The other case is dual, with the cofibre sequence. For X in C_{≥0} and Y = ΣY₁ with Y₁ in C_{≤−1}, Hom(X, Y) has the loops Hom(X, ΩY) ≃ Hom(X, Y₁) ≃ ⊤ at 0. Hom(X, Y) is a group up to homotopy, as Y ≃ ΩΣY, so all its loops are ⊤. So it is a set. ∎ That the heart is abelian is not part of the row.

## 4. The long exact sequence (F4)

Let f : X → Y be a pointed map of groupoids with fibre i : F → X over y₀. Write π_n(X) := ‖ΩⁿX‖₀.

> **Proposition 10.** The sequence … → π_n(F) → π_n(X) → π_n(Y) → π_{n−1}(F) → … → π₀(X) → π₀(Y) is exact at each place: a class goes to the base point iff it is merely in the image. For n ≥ 1 the maps between groups are homomorphisms.

*Proof.*
1. *One place.* Let x be in X with |f x| ≡ |y₀| in ‖Y‖₀. Paths in ‖Y‖₀ are ‖f x ≡ y₀‖₋₁ (Corollary 5a of `wanted-rows-second-batch.md`, or 5 there). So there is merely a point (x, p) of F over x. The other direction is the path p. As ‖X‖₀ is a set and the claim a property, this is exactness at π₀(X).
2. *The fibre of i.* The fibre of i : F → X over x₀ is the groupoid of paths f x₀ ≡ y₀, that is ΩY, by pasting pullbacks. Let ∂ : ΩY → F be the map. By the same argument its fibre is ΩX, and ΩX → ΩY is Ωf followed by the inverse of paths.
3. So each two neighbouring maps in … → ΩX → ΩY → F → X → Y are a fibre and a map, up to inverse of paths, which does not change images or kernels. Apply 1 to each, and to Ωⁿ of all, as Ω keeps fibres. For n ≥ 1 the maps are Ω of pointed maps, so they keep composition. This includes π_{n+1}(Y) → π_n(F), which is ‖Ωⁿ∂‖₀. ∎

## 5. Duals (E8)

Let V be a monoidal 1-category, or a monoidal (∞,1)-category given by the object 𝕍 with one point and hom V. A **right dual** of x is a right adjoint of the arrow x of 𝕍.

> **Proposition 11.** Dual data for x are a property. Let V^d be the full subcategory of the objects with a right dual. Then x ↦ x* is a functor (V^d)ᵒᵖ → V, it is fully faithful, and (x ⊗ y)* ≃ y* ⊗ x*.

*Proof.* The first sentence is the uniqueness of adjoint data for a given arrow (`standard-results-written-out.md` Proposition 2 and Theorem 1). For a dual pair the adjunction gives, for all z and w,

    Hom(z ⊗ x, w) ≃ Hom(z, w ⊗ x*) ,          Hom(x* ⊗ z, w) ≃ Hom(z, x ⊗ w) .

By the first at w := 1, the family (x, z) ↦ Hom(z ⊗ x, 1) over V^d × V, contravariant in both, is represented in z by x*. So x ↦ x* is a contravariant functor. On homs it is Hom(x, y) ≃ Hom(y* ⊗ x, 1) ≃ Hom(y*, x*), by the second for y and the first for x. So it is fully faithful. Adjoints compose in the opposite order (Proposition 3 there), which gives the last claim. ∎

*Not covered:* that the comparison (x ⊗ y)* ≃ y* ⊗ x* is coherent, for V not a 1-category.

## 6. In a 2-category

K is a 2-category (`⋆^{≤2}`), so interchange of 2-cells is invertible in K. Composites are written right to left.

### 6.1 Mates (C1)

Let l ⊣ r : x ⇄ y, l′ ⊣ r′ : x′ ⇄ y′, a : x → x′ and b : y → y′. For σ : l′ a ⇒ b l put

    m(σ)  :=  ( a r  →  r′ l′ a r  →  r′ b l r  →  r′ b ) ,          by η′, σ, ε .

> **Proposition 12.** m is a bijection from the cells l′ a ⇒ b l to the cells a r ⇒ r′ b. It sends identity squares to identity squares, and it is compatible with pasting in both directions.

*Proof.*
- *Bijection.* Hom(l′ a, b l) ≃ Hom(a, r′ b l) by l′ ⊣ r′, and this is Hom(a r, r′ b) by l ⊣ r, as precomposition with r is left adjoint to precomposition with l. The composite is m.
- *Side by side.* Let l″ ⊣ r″, a′, b′, and τ : l″ a′ ⇒ b′ l′. The pasted square is b′σ · τa. The pasting of the mates is m(τ)b · a′m(σ). Write it out, and move the cells that act on different factors past each other. What is left is r″ applied to (b′ b ε) · (b′ σ r) · (b′ ε′ l′ a r) · (b′ l′ η′ a r) · (τ a r), after η″. The two middle cells cancel by the triangle law of l′. That is m(b′σ · τa).
- *One above the other.* Let k ⊣ s with k : y → z, and k′ ⊣ s′, and a square ρ : k′ b ⇒ c k. The unit of k l ⊣ r s is (r η_k l) · η_l, and the counit is ε_k · (k ε_l s) (`standard-results-written-out.md` Proposition 3). Put these in the formula for the pasted square ρl · k′σ. The cells of the first and of the second adjunction act on different factors, so the formula splits as (r′ m(ρ)) · (m(σ) s).
- Identity squares: the triangle law. ∎

*For lax cells between maps* this is false (§4 of the comparison, row C1). There, interchange is directed.

### 6.2 Weighted limits from products, inserters and equifiers (C14)

An **inserter** of p, q : P ⇉ Q is the last I → P with a cell p i ⇒ q i. An **equifier** of two cells α, β : p ⇒ q is the last E → P on which they agree. A product may be indexed by a groupoid that is a 1-type.

> **Proposition 13.** Let T be a 1-category with a locus S of marked arrows, and D : T → K. If K has products indexed by the groupoids of chains of length ≤ 2 of T, inserters and equifiers, then K has the marked lax limit of D. So for a 1-category J, K has every limit of D : J → K weighted by a functor W from J to 1-categories.

*Proof.*
1. A marked lax cone with vertex z is a section over T of the family Hom_K(z, D –), with lifts over S. The fibres are 1-categories. So a section consists of an object c_t for each t, an arrow D(u) c_t ⇒ c_{t′} for each u : t → t′, and an equation for each identity and each pair of composable arrows. There is no more, since the next conditions are equations between equations of 2-cells. (T is presented by its nerve, Theorem E of `segal-families-by-modules.md`.)
2. Let P₀ be the product of the D t. Let P₁ be the inserter of the two maps P₀ ⇉ ∏_u D t′, with components D(u) p_t and p_{t′}. Let P₂ → P₁ be the equifier for the equations at identities and at pairs. For the marked arrows insert a cell p_{t′} ⇒ D(u) p_t as well, and equify its two composites with identities. An inverse is a property, so this only selects the cones with invertible cells over S. By 1 the maps z → P₃ are the marked lax cones.
3. *Weights.* A cone weighted by W is a map of families W → Hom_K(z, D –) over J, that is, a lax cone on D π for π : ∫W → J, marked at the lifts of ∫W. ∎

**Weights in any bounded dimension (J-1).** Proposition 13 is the case of a 1-category J. The general form has the same proof, one dimension of cells at a time. For x in K and a category A, the power x^A is the object with Hom(z, x^A) ≃ Fun(A, Hom(z, x)). D_k is the k-cell and ∂D_k its boundary, with ∂D₀ empty.

> **Theorem 13a.** Let K and J be (n+1)-categories, D : J → K, and W a functor from J to n-categories. Suppose K has pullbacks, products indexed by the groupoids that occur below, and powers by D_k and ∂D_k for k ≤ n + 1. Then K has the limit of D weighted by W. It is the end of a sequence of n + 2 pullbacks of the maps ∏ (D j)^{D_k} → ∏ (D j)^{∂D_k}.

*Proof.*
1. *W is built from cells.* Let W₋₁ be empty. For 0 ≤ k ≤ n + 1 let I_k be the groupoid of all (j, b, c) with j in Core(J), b : ∂D_k → W_{k−1}(j), and c : D_k → W(j) that extends the image of b. Let W_k be the pushout, in families over J, of W_{k−1} along the sum over I_k of Hom_J(j, –) × ∂D_k → Hom_J(j, –) × D_k. It has a map to W. Pushouts of these families are formed in the fibres, since transport is given by a functor on each term. For k ≤ n the map W_k(j) → W(j) has a filler for every cell of dimension ≤ k with a given boundary. Later steps keep this, as they add no cell of dimension ≤ k (Lemma 13b). The boundary of such a cell comes from W_{k−1}(j) by the same lemma, so it is among the data I_k. In step n + 1 two parallel n-cells with the same image are joined.
2. *The result is W, as seen by n-categories.* Let V(j) be the first n-category under W_{n+1}(j). Then V(j) → W(j) is an equivalence, by induction on n. For n = 0 it is a map of sets that is onto and injective. For n > 0 it hits every object, and on homs the same hypotheses hold with n − 1.
3. *Maps out of W.* Hom_K(z, D j) is an n-category. So maps of families W → Hom_K(z, D –) are maps W_{n+1} → Hom_K(z, D –). By Yoneda, maps from Hom_J(j, –) × A are the maps A → Hom_K(z, D j), that is z → (D j)^A. So with L₋₁ := ⊤ and L_k the pullback of L_{k−1} → ∏_{I_k} (D j)^{∂D_k} ← ∏_{I_k} (D j)^{D_k}, maps z → L_k are the maps W_k → Hom_K(z, D –). Then L_{n+1} is the limit. ∎

*Maps* in 3 can be read with all their cells: powers and pullbacks in K represent whole categories Hom(z, –), and Yoneda holds for families of categories. So Hom_K(z, L_{n+1}) is the category of the weighted cones, and not only its groupoid of objects.

> **Lemma 13b.** Let k ≥ 0, H an object, and P → Q the pushout of H × ∂D_k → H × D_k along a map H × ∂D_k → P, or the same for a sum of such maps. Then every cell of Q of dimension i < k whose boundary is given in P comes from a cell of P with that boundary.

*Proof* (by the reader). Suppose that P → Q factors as P → I → Q, where P → I has the property claimed, and I → Q has unique fillers for ∂D_k → D_k, in the form [D_k, I] ≃ [∂D_k, I] ×_{[∂D_k, Q]} [D_k, Q]. Then H × D_k → Q lifts to I, so there is s : Q → I under P and over Q. A cell c of Q as in the lemma gives s(c) in I, with boundary from P. So s(c) comes from a cell of P, and that cell goes to c.
The factorisation exists by induction on k. For k = 0 take I := Q. For k = 1 take the full image. For k ≥ 2 let I have the objects of P, and as homs the factorisations, for k − 1, of Hom_P(x, y) → Hom_Q(f x, f y). The factorisation for k − 1 is unique, as it is the one of Theorem 18 with unique fillers, and it keeps products, as [A, –] keeps unique fillers. So the homs with their composites form a Segal family, and I exists by Theorem C of `segal-families-by-modules.md`.
*Unique fillers with a parameter.* Let T be any object, Z := D_{k−1}, so D_k is ΣZ. By Theorem E there, with vertices Core(T) × {0, 1}, maps T × ΣZ → I are maps of nerves. Level by level the nerves of T × Σ∂Z and T × ΣZ have the same vertices, and differ by T_m × ∂Z → T_m × Z over the chains that go from 0 to 1. And N(I) → N(Q) has, level by level, unique fillers for these with a parameter, by the case k − 1. Maps of families over Δ are an end of the maps between levels, so the fillers are unique for the families too. For k = 1 it is that I → Q is fully faithful. ∎

*For n = 1:* the pullback for k = 0 is a product, for k = 1 an inserter, and for k = 2 an equifier. So this is the 2-category case, for every 2-category J. *Marked lax limits* over a 2-category T, written out as in Proposition 13: the cone data have one more equation, c_u ≡ c_{u′} · D(θ)c_t for each 2-cell θ : u ⇒ u′, which is one more equifier. *Without a bound on the dimension* the same construction gives a sequence W_∞ → W with fillers in every dimension. That such a map is invertible is F11, which is not derivable. So there the theorem holds for the weights that are built from cells, W ≃ W_∞.

*Comma objects* are the case T = (· → · ← ·), with cells in one direction only at one arrow. In a 2-category this is an inserter over a product.

### 6.3 The formal theory of monads (C11)

Let M := ⟦⊤, ⊤⟧ₗ, the free 2-category on a monad (`literature-rows-written-out.md` §3). **Mnd(K)** is the function object of ⊗ from M to K whose arrows are the lax transformations. So an object is a monad (x, t), and an arrow (x, t) → (x′, t′) is f : x → x′ with φ : t′ f ⇒ f t, compatible with the units and the multiplications. A 2-cell is a cell f ⇒ f′ that commutes with φ, φ′. The map M → ⊤ gives inc : K → Mnd(K), x ↦ (x, 1).

> **Proposition 14.** (a) Hom((z, 1), (x, t)) is the category of algebras of the monad t ∘ – on Hom_K(z, x). (b) An Eilenberg–Moore object of (x, t) is the same as a universal arrow from inc to (x, t). So if K has Eilenberg–Moore objects, they form a right adjoint of inc. (c) They exist if K has inserters and equifiers.

*Proof.* (a) An arrow is f : z → x with φ : t f ⇒ f and the two laws of an algebra, and a 2-cell is a map of algebras. (b) An Eilenberg–Moore object is an object x^t with Hom_K(z, x^t) ≃ the category in (a), naturally in z. That is a universal arrow. The adjoint comes from universal arrows at each object. (c) Insert a cell t p ⇒ p for p = 1_x, and equify the two laws. ∎

*For K with more dimensions* M is still the right source: a map M → K is a coherent monad. (a) holds with coherent algebras, and (b) with it. (c) needs infinitely many steps, or `monads-and-fractions.md`.

## 7. Mac Lane's coherence theorem (E1)

Let A be a groupoid. Let F be the first structure of: a 1-category X (`⋆^{≤1}`), a map A → X, a unit, a product on X, and invertible cells α, λ, ρ with the pentagon and the triangle.

> **Theorem 15.** F ≃ List(A). So the homs of F are the paths between lists. If A is a set, every two parallel arrows of F are equal, and every diagram of α, λ, ρ commutes.

*Proof.*
1. List(A) is a groupoid with a product that is associative and unital, with paths by induction on the first list that satisfy the pentagon and the triangle, so it is a structure. This gives a morphism w : F → List(A). (For A not 1-truncated take the 1-truncation of List(A). It is the same for A and its 1-truncation.)
2. Let n : List(A) → F be given by n([]) = 1 and n(a :: l) = a ⊗ n(l). Then w n = 1 by induction.
3. *n is monoidal.* Define φ_{l, l′} : n(l) ⊗ n(l′) ≅ n(l l′) by recursion on l: λ for l = [], and (a ⊗ φ_{l, l′}) · α for a :: l. The law for three lists is by induction on the first. For [] it is the law λ_{x ⊗ y} · α = λ_x ⊗ y, which follows from the pentagon and the triangle (Kelly). For a :: l it is the pentagon for a, n(l), n(l′), n(l″), naturality of α, and the case of l. *n respects A:* n([a]) = a ⊗ 1 ≅ a by ρ_a. The unit law on the left is the definition. The one on the right is by induction: for [] it is λ₁ = ρ₁, and for a :: l it is ρ_{x ⊗ y} = (x ⊗ ρ_y) · α, both again Kelly's.
4. So n w : F → F is a morphism of structures, and by uniqueness it is the identity. ∎

## 8. Trees with infinite branches (G4)

Let S be a groupoid and P a family of groupoids over S. A *coalgebra* is a groupoid X with a map X → Σ_{s : S} Fun(P_s, X). Write Φ(X) for the target. The last structure M of this last signature is the M-type. *Indexed:* the same over a groupoid I. The signature has the last entries s : X → S and t : X ×_S P → X, where the source is an extension of X (sheet §6). *M is a groupoid*, though the rule speaks of all objects X: S and the P_s are groupoids, so the structure of M restricts to Core(M). This gives a map M → Core(M), and M → Core(M) → M is the identity by uniqueness. As Core(M) → M is monic, it is an equivalence.

> **Proposition 16.** (a) M → Φ(M) is an equivalence. (b) Let R be a coalgebra with two coalgebra maps p, q : R → M. Then p ≡ q, and in one way as coalgebra maps. (c) Bisimilarity is identity: the last relation R → M × M with a lift of the structure, a map R → Φ(R) over Φ(M) × Φ(M), is the diagonal of M.

*Proof.* (a) Φ(M) is a coalgebra by Φ of the structure. Let c be the structure and h : Φ(M) → M the coalgebra map. Then c then h is a coalgebra map M → M, so the identity. And h then c is Φ(c) then Φ(h), which is Φ of the identity. (b) Uniqueness of maps into a last structure. (c) A relation with a lift is a coalgebra R with two coalgebra maps to M. Maps of such relations from R to the diagonal are the cells p ≡ q of coalgebra maps. By (b) there is exactly one. So the diagonal is last. ∎

*Example.* Two streams are equal if there is a relation R that contains the pair and is such that related streams have equal heads and related tails.

## 9. Structures up to isomorphism (H1)

> **Proposition 17.** Let Δ be a signature with one carrier, not necessarily first or last, and σ, τ structures on A and B. Let Iso(σ, τ) consist of an equivalence e : A ≡ B and, for each entry in turn, a cell of type ≡ between σ and τ moved along e. Then every statement or construction C(B, τ, e) in the context of a structure τ and an element e of Iso(σ, τ) follows from its case (A, σ, refl). In particular each property that σ has, τ has.

*Proof.* The context (B, τ, e : Iso(σ, τ)) contracts to σ: first B along e, and then each entry of τ along its cell, since each entry of τ is the free end of a cell of type ≡. So this is induction along ≡, once for each entry (sheet §4). An equivalence A → B given by a user is a cell of type ≡, by (eqv). ∎

*In a given family.* Let (A_k, σ_k) be a family of structures over a groupoid K that is monic, in the sense that paths k ≡ k′ are the elements of Iso(σ_k, σ_{k′}). This can be reached by completing K (`directed-classifier.md`). Then a property of the structures is a locus of K, and isomorphic structures are equal points of K. For algebraic structures on sets, Iso(σ, τ) is the set of isomorphisms in the usual sense, as the cells are equations.

## 10. Generated factorisations and localisations

### 10.1 The small object argument (A16)

> **Theorem 18.** Let u_k : S_k → T_k be a family of maps over a groupoid K, and g : X → Y a map. Then g = r l, where r has a chosen filler for every square from some u_k to r, and l has a filler against every map p : E → B that has such chosen fillers. If the fillers are asked to be unique, the factorisation is unique, and l is orthogonal to every p with unique fillers.

*What a chosen filler is.* It is a map on the object of all squares, [S_k, X] ×_{[S_k, Y]} [T_k, Y]. So it is natural in arrows between squares, for r and for p alike, and the unique fillers are the statement that [T_k, X] is that object. For groupoids this is a filler for each square. For categories it says more than that: a filler for each square alone would need the core of the object of squares in the source of an entry, which the sheet does not allow. The second construction below has fillers for each square alone.

*Proof.* Let X′ over Y be the first structure with X → X′ over Y, and with an entry that gives for each k, each s : S_k → X′ and each t : T_k → Y that agree on S_k over Y, a map T_k → X′ over Y that extends s. The source of the entry is the product of T_k with the object of these squares, which is made from [S_k, X′]. This is a first signature, since sources are open. Let l and r be the maps of X′.
- *Lifting.* Let p : E → B have fillers, with x : X → E and y : X′ → B, l ; y ≡ x ; p. Put E′ := X′ ×_B E, over Y through X′. It has fillers over Y: fill first in X′, by its structure, and then in E, over the result in B. So E′ is a structure, and E′ → X′ is a morphism. The map X′ → E′ from the first structure is a section of it, by uniqueness. This is the filler X′ → E.
- *Unique fillers.* Add entries that make each filler unique: for two maps T_k → X′ that agree on S_k and over Y, a cell of type ≡, and its laws. In one line: the entry says that [T_k, X′] → [S_k, X′] ×_{[S_k, Y]} [T_k, Y] has an inverse on each side. Then the map X′ → E is unique too, since two of them give two morphisms X′ → E′. Uniqueness of the factorisation is Proposition 7. ∎

*Inside a given category C* with coproducts over the groupoids that occur, pushouts, and colimits of sequences, let Hom(S_k, –) keep colimits of sequences. Put X₀ := X, and let X_{n+1} be the pushout of X_n along the sum of the u_k over all squares from u_k to X_n → Y. This is an endofunctor of X/C/Y with a map from 1, iterated over ℕ. A square into colim X_n → Y factors through some X_n, and has a filler in X_{n+1}. This filler depends on n, so for r the fillers merely exist, and are not chosen. A lift against a p with chosen fillers is built one step at a time. *Left:* sources that are not small for sequences.

### 10.2 Localisation at a map, and separated objects (F14)

> **Proposition 19.** Let u_k : S_k → T_k be a family of maps of groupoids. The local groupoids, those with Fun(T_k, Z) ≃ Fun(S_k, Z) for all k, are reflective: every X has a first map X → L X to a local one. Local groupoids are closed under limits and under Fun(A, –). For each X there is X → L′X that hits every point, with (x ≡ y) → (η x ≡ η y) the reflection L of the paths, and it is the first map to a groupoid with local paths.

*Proof.* L is the case Y = ⊤ of Theorem 18 with unique fillers. Closure is clear from the definition. L′ is Proposition 5 of `remaining-literature-rows.md` with R := L, and its universal property is Proposition 5a there: "local" is the datum of a first signature, and it passes to Fun(A, –). ∎ A statement about all modalities needs a universe.

## 11. Joins, base change, twisted arrows

### 11.1 Join and slice (B8)

> **Proposition 20.** Let A ⋆ B be the first (∞,1)-category X with maps from A and B and a cell over A × B from the first to the second. Then maps A ⋆ B → C that restrict to p : B → C are the maps A → C/p, where C/p is the category of cones over p. Hom(a, b) ≃ ⊤ for a in A and b in B, there are no arrows from B to A, and the other homs are those of A and B.

*Proof.* A map out of A ⋆ B that restricts to p is a map a : A → C with a cell over A × B from a to p. By currying it is a map from A to the limit of pairs of an object c and a cell const_c → p, that is C/p. (By Theorem 11 of `literature-rows-written-out.md` lax and pseudo cells into an (∞,1)-category agree.) A ⋆ B is the collage of the module with constant value ⊤, so its homs are known (sheet §11, and `descent-and-what-it-gives.md` §4). ∎

### 11.2 Base change (B16)

Let p : B′ → B and f : A → B, with pullback f′ : A′ → B′ and q : A′ → A, and T : A → C such that the pointwise extensions exist. There is a comparison Lan_{f′}(T q) → (Lan_f T) p.

> **Proposition 21.** The comparison is invertible if p is a contravariant fibration, for every f. It is also invertible if f is a covariant fibration, for every p.

*Proof.* The value of Lan_f T at b is the colimit of T over A ↓ b.
- *p contravariant.* Let b′ be in B′. The projection π : A′ ↓ b′ → A ↓ p b′ has the right adjoint R(a, v : f a → p b′) := (a, v*b′, the lift): a map from (a₁, x₁, u₁) to R(a, v) is a map from (a₁, p u₁) to (a, v), by the property of the lift. And π R = 1. A right adjoint is final, since x ↓ R ≃ π x ↓ (A ↓ p b′) has a first object. So colim T q = colim (T π) = colim (T π R) = colim T.
- *f covariant.* The inclusion of the fibre A_b in A ↓ b has a left adjoint, transport. So it is final, and Lan_f T at b is the colimit over A_b. The fibres of f′ at b′ and of f at p b′ are the same. ∎

### 11.3 Twisted arrows (B28)

**Tw(C)** is the total object of the family Hom_C over Cᵒᵖ × C. Its objects are the arrows of C, and an arrow from f to f′ is a pair (u, v) with f′ ≡ v f u. By definition Tw(C) → Cᵒᵖ × C is a family of groupoids, covariant on Cᵒᵖ × C, that is, a two-sided discrete fibration. Families over Cᵒᵖ × C that are represented in one variable are functors, so this is the hom functor. Nothing is left to prove. An end of T is the limit of T over Tw(C): a wedge is a section over the total object of Hom.

## 12. Stable categories, continued

### 12.1 Spectra (B19)

> **Theorem 22.** Let D be a category with a zero object and pullbacks, and Ω invertible, with inverse Σ. Then D is stable.

*Proof.* We need pushouts, and then Theorem 8 applies.
1. *Cofibres.* For f : A → B let K be its fibre. Put T(f) := (0 → ΣK), an endofunctor of Ar(D). There is u_f : f → T(f): under Ω it is the map from ΩA → ΩB to 0 → K given by the connecting map ΩB → K. The square with corners ΩA, 0, ΩB, K is a pullback, by pasting.
   - T(u) is invertible: a pullback square induces an equivalence on the fibres of its two parallel sides.
   - u at 0 → Z is invertible: there K = ΩZ and the connecting map is the identity.
   
   So by Theorem 6 the arrows of the form 0 → Z are reflective, by T. A map f → (0 → Z) is a map B → Z with a zero homotopy on A. So **ΣK is the cofibre of f.**
2. *Fibre and cofibre sequences agree.* The fibre of B → ΣK is A, by the pullback square in 1. Conversely let A → B → C be a fibre sequence, and c : ΣK → C the map from the cofibre of A → B. The fibres of B → ΣK and of B → C are both A, by c. So the fibre F of c has ΩF ≃ 0, and F ≃ 0. The pullback square of 1 for c then says that ΣK is the pullback of 0 → ΣF ← C, where ΣF ≃ 0. So c is invertible.
3. *Sums.* B → B × B′ → B′ is a fibre sequence, so it is a cofibre sequence by 2. So Hom(B′, Z) → Hom(B × B′, Z) → Hom(B, Z) is a fibre sequence of groups up to homotopy (Z ≃ ΩΣZ), and it is split by the projection. So Hom(B × B′, Z) ≃ Hom(B, Z) × Hom(B′, Z), and B × B′ is the sum.
4. *Pushouts.* A map from the pushout of B ← A → B′ to Z is a pair g, g′ with a homotopy g f ≡ g′ f′, that is, a zero homotopy of g f − g′ f′ in the group Hom(A, Z). So the cofibre of (f, −f′) : A → B × B′ is the pushout. ∎

> **Theorem 23.** Let C have a zero object and finite limits, and let Sp(C) be the limit of … → C → C along Ω. Then Sp(C) is stable, and for every stable E, functors E → Sp(C) that keep finite limits are the functors E → C that do, by composition with Ω^∞.

*Proof.* Objects are sequences (X_n) with X_n ≃ ΩX_{n+1}. Limits are formed at each n. *Ω is invertible.* The sequence ΩX has ΩX_{n+1} ≃ X_n, so it looks like the inverse of the shift X ↦ (X_{n+1}). But its structure maps differ by the exchange of the two loops of Ω²X_{n+1}, and this exchange is −1. So compare Ω² with the inverse of the double shift. The structure maps then differ by moving one loop of Ω³ past two others. That is two exchanges. Each is the inverse of loops, in any one of the three directions, so together they are the identity. An equivalence of sequences is a path for each n, with no further condition. So Ω² is the inverse of the double shift, and Ω is invertible. Use Theorem 22. A functor E → Sp(C) is a sequence F_n : E → C with F_n ≃ ΩF_{n+1}. Limits in Sp(C) are levelwise, so F keeps finite limits iff all F_n do. Then ΩF_{n+1} ≃ F_{n+1}Ω, so F_{n+1} ≃ F_n Σ. So F_0 determines the sequence, with all cells, and every F_0 gives one, F_n := F_0 Σⁿ. ∎ The universal property among all stable categories at once needs a universe.

### 12.2 The homotopy category (B18)

> **Theorem 24.** Let C be stable, and hC the first 1-category under C. Then hC is additive. With the shift Σ, and as triangles the images of the sequences X → Y → Z → ΣX with Z the cofibre of X → Y, it is triangulated.

*Proof.* The homs of hC are the ‖Hom(X, Y)‖₀, and Hom(X, Y) ≃ Ω²Hom(X, Σ²Y). So they are abelian groups, and composition is bilinear. Sums are products by 3 above.
- *TR1.* Every map has a cofibre, X = X → 0 is a triangle, and triangles are closed under isomorphism by definition.
- *TR2 (rotation).* Let Z be the cofibre of f : X → Y. By pasting pushouts the cofibre of Y → Z is ΣX, and the next map ΣX → ΣY is Σf followed by the exchange of the two cones of ΣY. The exchange is −1 on Hom(ΣY, W) ≃ ΩHom(Y, W), since it reverses loops. So the map is −Σf. For the other direction let (g, h, −Σf) be a triangle. Compare (f, g, h) with the triangle on the cofibre of f, by TR3 after rotating, and use that Σ is invertible and that a map of triangles with two invertible parts is invertible.
- *TR3.* A commuting square in hC is one in C after a homotopy is chosen, merely. Cofibres are functorial on squares of C.
- *TR4.* For X → Y → Z paste the pushout squares of X → 0, Y → 0 and Z → 0 along the rows: Y/X → Z/X → Z/Y is a cofibre sequence, and the four triangles commute because all squares are in one diagram in C. ∎

### 12.3 Cohomology theories (F20)

A **prespectrum** is a sequence of pointed groupoids with maps X_n → ΩX_{n+1}. Its **spectrum** is n ↦ colim_k ΩᵏX_{n+k}. It is a spectrum as Ω keeps colimits of sequences (`filtered-colimits-finality-lax-adjoints.md` Theorem 1). For a spectrum E put Eⁿ(X) := ‖Map_*(X, E_n)‖₀.

> **Proposition 25.** Eⁿ(X) is an abelian group, contravariant in X, with Eⁿ⁺¹(ΣX) ≃ Eⁿ(X). A cofibre sequence X → Y → Z gives a long exact sequence, and Eⁿ(X ∨ Y) ≃ Eⁿ(X) × Eⁿ(Y).

*Proof.* Map_*(X, E_n) ≃ Ω²Map_*(X, E_{n+2}). Map_*(ΣX, E_{n+1}) ≃ Map_*(X, ΩE_{n+1}). Map_*(–, E_n) sends a cofibre sequence to a fibre sequence; use Proposition 10, extended to the right through E_{n+1}, E_{n+2}, …. Maps out of a sum are pairs, and ‖–‖₀ keeps finite products. ∎ For a sum over an infinite set, "‖–‖₀ keeps the product" is a form of choice. It is not derived.

## 13. Homotopy

### 13.1 Joins and smash products (F16)

> **Proposition 26.** For groupoids: (a) pushouts commute with each other (the 3 × 3 lemma). (b) X ∗ – keeps colimits over diagrams J with |J| ≃ ⊤. So X ∗ ΣY ≃ Σ(X ∗ Y), and (X ∗ Y) ∗ Z ≃ X ∗ (Y ∗ Z). (c) For pointed groupoids (X ∧ Y) ∧ Z ≃ X ∧ (Y ∧ Z).

*Proof.* (a) Colimits commute, `standard-results-written-out.md` Corollary 8(b). (b) X ∗ Y is the pushout of X ← X × Y → Y. X × – keeps colimits, and the colimit over J of the constant X is X × |J| ≃ X. So the first claim is (a). ΣY is the pushout of ⊤ ← Y → ⊤, and X ∗ ⊤ ≃ ⊤, so X ∗ ΣY ≃ Σ(X ∗ Y). Expand Y ∗ Z as a pushout in X ∗ (Y ∗ Z): the result is the colimit of the products of the members of the non-empty subsets of {X, Y, Z}, with the projections. The other bracketing gives the same. (c) Map_*(X ∧ Y, W) ≃ Map_*(X, Map_*(Y, W)), as both are maps X × Y → W with a constant value on X ∨ Y. So both sides have the pointed maps to W given by Map_*(X, Map_*(Y, Map_*(Z, W))), naturally in W. ∎

### 13.2 The Hopf fibration (F5)

> **Theorem 27.** There is a family over S² with fibre S¹ and total object S³. So π₃(S²) ≃ ℤ, and π_n(S³) ≃ π_n(S²) for n ≥ 3.

*Proof.* S¹ has a multiplication μ with y ↦ μ(y, –) invertible, and also μ(–, z) (step 1 of Lemma 2a in `blakers-massey-and-pi4.md`, at M = ℤ). S² = ΣS¹. Glue the constant families S¹ over the two poles along (y, z) ↦ (y, μ(y, z)) over S¹, by (effective) at ≡. The total object is the pushout of S¹ ← S¹ × S¹ → S¹ along the second projection and μ, by descent. The map (y, z) ↦ (μ(y, z), z) is an equivalence and turns this span into the one of the two projections. So the total object is S¹ ∗ S¹. By Proposition 26, S¹ ∗ S¹ ≃ Σ(S¹ ∗ S⁰) ≃ ΣΣS¹ = S³, as S¹ = ΣS⁰ and X ∗ S⁰ ≃ ΣX. Now use Proposition 10, with π_n(S¹) = 0 for n ≥ 2, and π₃(S³) ≃ ℤ (`wanted-rows-second-batch.md` Theorem 10). ∎

### 13.3 Eilenberg–Mac Lane spaces and cellular cohomology (F10)

The spaces K(M, n), and K(M, n) ≃ ΩK(M, n+1), are Lemma 2a of `blakers-massey-and-pi4.md`, read. So they form a spectrum HM, and Hⁿ(X; M) is the theory of Proposition 25. Its value on S⁰ is M in degree 0, and 0 in the others.

> **Proposition 28.** Let X₀ → X₁ → … → X_N be groupoids with X₀ a finite set and X_n the pushout of X_{n−1} ← C_n × S^{n−1} → C_n, for finite sets C_n. Then Hⁿ(X_N; M) is the cohomology of the complex M^{C_0} → M^{C_1} → …, with the coboundary M^{C_n} ≃ H̃ⁿ(X_n/X_{n−1}) → Hⁿ(X_n) → H̃ⁿ⁺¹(X_{n+1}/X_n) ≃ M^{C_{n+1}}.

*Proof.* X_n/X_{n−1} is a wedge of n-spheres over C_n, so its reduced cohomology is M^{C_n} in degree n and 0 elsewhere, by Proposition 25. By the long exact sequences, Hᵏ(X_n) → Hᵏ(X_{n−1}) is invertible for k < n − 1 and injective for k = n − 1, and Hᵏ(X_n) = 0 for k > n. So Hⁿ(X_N) ≃ Hⁿ(X_{n+1}), which is the kernel of Hⁿ(X_n) → M^{C_{n+1}}. And Hⁿ(X_n) is the cokernel of Hⁿ⁻¹(X_{n−1}) → M^{C_n}, on which M^{C_{n−1}} has the same image, because M^{C_{n−1}} → Hⁿ⁻¹(X_{n−1}) is surjective. As the map M^{C_n} → Hⁿ(X_n) is surjective, the kernel is the cohomology at C_n. ∎

### 13.4 Higher groups (F12)

A **higher group** is a pointed connected groupoid BG, with G := ΩBG. By Theorem 10 of `filtered-colimits-finality-lax-adjoints.md` at n = 1 it is the same as a grouplike A∞-monoid. A homomorphism is a pointed map.

> **Proposition 29.** Actions of G on groupoids, that is families over BG, correspond to maps into the classifier of their fibres. For a family X over BG let X_{hG} be its total object and X^{hG} its object of sections. Then maps X_{hG} → Z are the maps of actions from X to the constant Z, and maps from a constant W to X are the maps W → X^{hG}. The action of G on itself has X_{hG} ≃ ⊤. For φ : H → G, families over BH and BG are related by φ_! ⊣ φ* ⊣ φ_*, with X_{hG} and X^{hG} the case of the map from G to the trivial group.

*Proof.* The classifier: `wanted-rows-derivations.md` §5. The two universal properties are those of total objects and of sections. The action of G on itself is x ↦ (pt ≡ x), whose total object is contractible. The adjoints are pushforward along Bφ, by first and by last structures (Lemma 2a of `wanted-rows-second-batch.md`). ∎

## 14. More on monads

### 14.1 Lax-idempotent monads (C13)

Let (T, η, μ) be a monad on a 2-category K, with T a 2-functor, and λ : T η ⇒ η T a modification with λ · η = 1 and μ · λ = 1.

> **Proposition 30.** μ_x ⊣ η_{T x} with identity counit. A pseudo-algebra structure on x with a η_x ≅ 1 is the same as a left adjoint a of η_x with invertible counit. So it is a property of x.

*Proof.* The unit 1 → η_{T x} μ_x is T μ_x · λ_{T x}. The triangle laws are the two equations for λ, by naturality.
- *From an algebra.* Put u := (1 ≅ T a · T η_x → T a · η_{T x} = η_x a), by λ_x. Then a u ≅ a · T a · λ_x ≅ a · μ_x · λ_x = 1, and u η_x = T a · λ_x · η_x = 1. That the first composite is exactly the unit cell is the axiom of a pseudo-algebra that relates the associativity cell at T η_x to the unit cell. So a ⊣ η_x.
- *From an adjoint.* Let a ⊣ η_x with invertible counit. T a ⊣ T η_x, so a · T a ⊣ T η_x · η_x. And a · μ_x ⊣ η_{T x} · η_x. The two right adjoints are equal by naturality of η. So a · T a ≅ a · μ_x by uniqueness of adjoints. The laws of a pseudo-algebra are equations between cells of left adjoints with the same right adjoints, and mates are unique.
- *The two are inverse.* An adjoint goes to an algebra with the same a and counit, and adjunction data with these are unique. An algebra goes back to one with the same a and unit cell. Its associativity cell is the mate of the identity of the two right adjoints, and so is the given one, by the axiom just used. So the groupoid of structures is that of the reflections of η_x, which is a proposition. ∎

### 14.2 Distributive laws (C12)

M is the free 2-category on a monad, as in §6.3.

> **Proposition 31.** An object of Mnd(Mnd(K)) is a map M ⊗ M → K, up to the order of the factors. It consists of two monads s, t on one object x with a cell ℓ : s t ⇒ t s that is compatible with both units and both multiplications. Then t s is a monad, with unit η η and multiplication μ μ · t ℓ s. In a 3-category as target, a map M ⊗ M ⊗ M → K has three such cells and a 3-cell between the two composites r s t ⇒ t s r. In a 2-category this is the Yang–Baxter equation.

*Proof.* Mnd(K) is a function object of ⊗, so the first claim is currying. By Corollary 3 of `tensor-of-first-structures.md`, M ⊗ M has one object, the arrows s and t, their cells, the cell ℓ from s ⊗ t, and the cells of dimension 3 from pairs of a generating arrow and a generating 2-cell. In a 2-category these are the four equations. The arrow t s with the given cells satisfies the laws: associativity uses the two equations for μ, and associativity of s and t, and the unit laws use the two for η. The equations hold in the 2-truncation of M ⊗ M, since ⊗ has 3-cells in their place. So there is a map from M to this truncation, and it gives the composite monad for every 2-category K. The top cell of s ⊗ t ⊗ r is the last claim. ∎ In a 3-category K the four compatibilities are directed 3-cells: a map M ⊗ M → K is a lax distributive law, and t s is a monad only with more conditions, such as that these cells are invertible and coherent.

### 14.3 Monoidal functors and adjoints (E2)

> **Proposition 32.** Let L ⊣ R between monoidal 1-categories. Oplax monoidal structures on L correspond to lax monoidal structures on R. If L is strong, L ⊣ R is an adjunction of lax monoidal functors.

*Proof.* An oplax structure is a pair of cells L ⊗ ⇒ ⊗(L × L) and L 1 ⇒ 1. By Proposition 12, with the adjunctions L × L ⊣ R × R and 1 ⊣ 1, they correspond to cells ⊗(R × R) ⇒ R ⊗ and 1 ⇒ R 1. The laws are equations between pastings of these cells with α, λ, ρ. Mates are compatible with pasting, so the laws correspond. If L is strong, the unit and counit are monoidal, because the structure on R is the mate. ∎ For monoidal n-categories the structure has more cells than α, λ and ρ. That case is not claimed.

### 14.4 Monoidal categories up to equivalence (E21)

> **Proposition 33.** For monoidal 1-categories V and W, Iso(V, W) of Proposition 17 is the groupoid of strong monoidal equivalences. So a statement that holds for V holds for W.

*Proof.* An element is an equivalence e of categories, cells of type ≡ for ⊗ and 1, and equations for α, λ and ρ. That is a strong monoidal functor that is an equivalence. Categories are complete in the kernel, so e is a cell of type ≡, by (eqv). ∎

## 15. Data and algebra

### 15.1 Hedberg's theorem (G13)

> **Proposition 34.** Let X be a groupoid with a map d : X × X → (x ≡ y) ⊔ ¬(x ≡ y) over X × X. Then X is a set.

*Proof.* From d one gets a map c_{x,y} : (x ≡ y) → (x ≡ y) whose value does not depend on the path: if d(x, y) is a path take it, and otherwise the case is empty. By induction on p, p ≡ c_{x,x}(refl)⁻¹ · c_{x,y}(p). The right side does not depend on p. So all paths x ≡ y are equal. ∎

### 15.2 Interaction trees (G9)

For a set of events E with answers A_e, let ITree(R) be the last X with X → R ⊔ X ⊔ Σ_e Fun(A_e, X). By (a) of Proposition 16 this is an equivalence, with inverse maps ret, tau, vis.

> **Proposition 35.** ITree is a monad up to ≡: there is one map bind(–, k) : ITree(R) → ITree(R′) for k : R → ITree(R′), with bind(ret r, k) ≡ k r, that keeps tau and vis, and the three monad laws hold.

*Proof.* Take the coalgebra ITree(R) ⊔ ITree(R′): on the second part it is the structure, on the first part tau and vis step in the first part, and ret r steps as k r in the second. The lift is bind on the first part and the identity on the second, by uniqueness. For each law both sides are maps of coalgebras out of one coalgebra of this kind. ∎

**Weak bisimulation.** Let E, the A_e and R be sets. For a locus Q of ITree(R) × ITree(R) let step_Q be the (−1)-truncation of the first family with the following clauses (two derivations of one pair may differ, and all inductions below have propositions as values): (ret r, ret r); (vis_e k, vis_e k′) if (k a, k′ a) is in Q for all a; (tau t, tau u) if (t, u) is in Q; (tau t, u) if step_Q(t, u); (t, tau u) if step_Q(t, u). Then ≈ is the last locus with t ≈ u ⟹ step_≈(t, u). It is a nested structure, and allowed, since targets of a last entry are open.

> **Proposition 35a.** ≈ is an equivalence relation, tau t ≈ t, and bind keeps ≈ in both arguments.

*Proof.* ≈ is a locus, since a last structure in propositions has those of step as its fibres. To show Q ⊂ ≈ it is enough that Q(t, u) gives step_{Q ∪ ≈}(t, u). Reflexivity and symmetry are clear.
1. *tau t ≈ u iff t ≈ u.* From right to left it is the fourth rule. From left to right use induction on step(tau t, u). If u = tau u′ with t ≈ u′, then step(t, u′), so step(t, tau u′). If step(t, u), nothing is to do. If u = tau u′ with step(tau t, u′), use induction and the last rule.
2. *Transitivity.* Let Q(t, w) say that merely t ≈ u ≈ w for some u. We show step_Q(t, w) by induction on step(t, u).
   - *ret or vis:* a second induction, on step(u, w), gives it.
   - *t = tau t′ and step(t′, u):* by induction step_Q(t′, w).
   - *u = tau u′ and step(t, u′):* u′ ≈ w by 1, and use induction.
   - *t = tau t′, u = tau u′, t′ ≈ u′:* u′ ≈ w by 1. We show step_Q(tau t′, w) for all t′ ≈ v, by induction on step(v, w).
     - *v = ret or vis:* use the lemma below, and then the fourth rule.
     - *v = tau v′ and w = tau w′ with v′ ≈ w′:* then t′ ≈ v′ by 1, so Q(t′, w′), and the rule for two tau applies.
     - *v = tau v′ and step(v′, w):* then t′ ≈ v′, and use induction.
     - *w = tau w′ and step(v, w′):* use induction and the last rule.

   *Lemma.* If v is not a tau, step(t′, v) and v ≈ w, then step_Q(t′, w). *Proof:* induction on step(t′, v). As v is not a tau, the derivation ends in the rule for ret, for vis, or in the fourth one. These are the first two cases above, which do not use the present one. ∎ (It is a separate induction, since step(t′, v) is not a part of the derivation of step(t, u).)
3. *bind.* Let Q be the pairs (bind(t, k), bind(t′, k′)) with t ≈ t′ and k r ≈ k′ r for all r. Induction on step(t, t′) gives step_{Q ∪ ≈}: at ret by k r ≈ k′ r, and in the other cases since bind keeps vis and tau. ∎

### 15.3 Stream processors (G6)

Let SP(A, B) be the last X with X → μY. ((B × X) ⊔ Fun(A, Y)).

> **Proposition 36.** There is eval : SP(A, B) × Str(A) → Str(B) that writes b for (b, x), and reads one letter for Fun(A, Y).

*Proof.* The state is SP(A, B) × Str(A). One step has to give a letter b and a new state. Unfold the first component to a point of the first structure μY, and use recursion on it, with values in Fun(Str(A), B × SP(A, B) × Str(A)): for (b, x) take s ↦ (b, x, s), and for h take s ↦ h(head s)(tail s). Then use corecursion into Str(B). ∎ That every continuous function is of this form is open, and not expected to follow.

### 15.4 Fixed points (H9)

> **Proposition 37.** Let L be a poset in which every map from a set to L that is a locus of L has a meet, and f : L → L monotone. Then f has a least fixed point. If L is a poset with a least element and joins of sequences x₀ ≤ x₁ ≤ …, and f keeps these, then the join of fⁿ(⊥) is the least fixed point.

*Proof.* Let P be the locus of the x with f x ≤ x, and p its meet. For x in P, f p ≤ f x ≤ x, so f p ≤ p. So f p is in P, and p ≤ f p. The second part is the usual one. ∎ No universe is used: P is one object, and the hypothesis is asked for loci that are given. A frame, a dcpo and a lattice are posets with such data.

### 15.5 Algebraic theories (H7)

Let 𝒯 be a category with finite products and an object x such that every object is merely a power xⁿ, and homs that are sets. A model in a category C with finite products is a functor that keeps them.

> **Proposition 38.** Let 𝔹 be the object of the maps between the sets Hom_𝒯(xⁿ, xᵐ) (`directed-classifier.md`). It has finite products, as products of these sets are again of this form. F(n) := Hom_𝒯(xⁿ, –) is the free model in 𝔹 on n generators, and n ↦ F(n) makes 𝒯ᵒᵖ the full subcategory of the free models on finite sets. So 𝒯 is determined by its free models.

*Proof.* A representable functor keeps products. Maps of models F(n) → N are N(xⁿ) ≃ N(x)ⁿ by Yoneda. The second claim is that Yoneda is fully faithful. ∎ The correspondence with all finitary monads, as an equivalence of categories, needs a universe.

### 15.6 The reals and basic algebra (G12, H10)

These rows ask for definitions, and the point is that the signatures are allowed.
- *Cauchy reals (G12).* Two carriers: R, and N over ℚ₊ for closeness, with two first operations π₁, π₂ : N → R. A point of N over ε is read as "π₁ and π₂ are ε-close". (N over ℚ₊ × R × R would not be allowed, as R is a carrier.) Entries: rat : ℚ → R; lim from the object of all x : ℚ₊ → R with, for all δ and ε, a point of N over δ + ε with π₁ ≡ x_δ and π₂ ≡ x_ε; the closure rules for closeness, each an entry into N with two cells of type ≡ that fix π₁ and π₂; closeness for every ε gives u ≡ v; and two points of N with the same image in ℚ₊ × R × R are joined. The sources are limits of the carriers, which are open places. So this is a first signature. With the four closure rules of the HoTT book, ch. 11, its structures are those of the book, since a family over ℚ₊ × R × R is a map to it. §15.7 uses other closure rules, which are entries of the same kind.
- *Groups, rings, modules (H10)* are sets with finitely many operations and equations, and their categories come from Theorem 6 of `literature-rows-written-out.md`. The tensor product of modules over a commutative ring is the first set with a bilinear map from A × B, and Hom(A ⊗ B, C) ≃ Hom(A, Hom(B, C)) is (lift). Kernels are limits and quotients are effective. So "exact" can be stated and tested on elements, merely.

### 15.7 The Cauchy reals: completion, order and field (G12)

*Second version. The first one used the book's four closure rules for ∼. Its steps 2 and 3 needed u ∼_{ε−δ} y_δ ⟹ u ∼_ε lim y for every real u, and the triangle inequality, and the four rules give these only for rational u* (G38-1 of `reviews/sketched-rows-reals-and-bisimulation-check-2026-12-23.md`). *The book gets them by a recursion into propositions, which needs a universe. The repair is in the declaration: closeness is a premetric by definition.*

Write u ∼_ε v for "there is a point of N over ε with images u, v". It is a proposition, by the last entry. The closure rules are, for all points of R:

    |q − r| < ε            ⟹   rat q ∼_ε rat r
    u ∼_ε v                ⟹   v ∼_ε u
    u ∼_ε v,  v ∼_δ w      ⟹   u ∼_{ε+δ} w                      (source N ×_R N)
    x an approximation     ⟹   x_δ ∼_{δ+θ} lim x   for all δ, θ

An *approximation* is an x with x_δ ∼_{δ+η} x_η for all δ, η. A **complete premetric space** is a set Y with loci ∼_ε that are symmetric and satisfy the triangle inequality, where closeness for every ε gives ≡, and with a map lim from approximations that satisfies the last rule. These are the premetric spaces of G. Gilbert, [*Formalising real numbers in homotopy type theory*](https://arxiv.org/abs/1610.05072), without the condition that ∼ is rounded, which is proved here for R (step 1). So R is the first complete premetric space with a map from ℚ that is *short*: |q − r| < ε ⟹ f q ∼_ε f r. A map between premetric spaces is short if it keeps every ∼_ε.

> **Theorem 38a.**
> 1. Every short map from ℚ to a complete premetric space extends in exactly one way to a short map from R.
> 2. The order, absolute value, sum and product of ℚ extend to R. With them R is a commutative lattice-ordered ring, u ∼_ε v iff |u − v| < ε, and every approximation x has the limit lim x.
> 3. Between u < v there is a rational. If u < v then u < z or z < v, for every z. An element u has an inverse iff |u| > 0.
>
> **Theorem 38b.** These are equivalent: (i) rat 0 ≢ rat 1 in R; (ii) rat keeps and reflects the order; (iii) there are a complete premetric space Y and a short map f : ℚ → Y with f 0 ≢ f 1. They hold if there is a set of truth values that is closed under countable joins (below). There is one if ℕ has a set of covers that refine all others, so also if countable choice holds.

So R is a complete Archimedean ordered field, given one of the conditions of 38b. Whether they hold with no hypothesis is open (G38-2).

*Proof of 38a.* Here u ≤ v means max(u, v) ≡ v, and u < v means that merely u ≤ rat q and rat r ≤ v for some q < r.
1. *Induction.* A locus of R that contains the rat q, and lim x whenever it contains all x_δ, is all of R. A locus of N that is closed under the four rules is all of N. In both cases the locus gives a structure of the signature that lies in (R, N), and the composite of the lift with the inclusion is the identity, by uniqueness. From this:
   - *∼ is reflexive.* At lim x use lim x ∼_{δ+θ} x_δ ∼_{δ+θ} lim x. So it is monotone in ε, by the triangle inequality.
   - *R is a set.* ∼ for all ε is a reflexive proposition that implies ≡.
   - *∼ is rounded:* if u ∼_ε v then u ∼_{ε′} v for some ε′ < ε. The locus of N where this holds is closed under each rule. In the last one replace θ by θ/2.
   - *Rationals are dense:* for u and θ there is merely a q with u ∼_θ rat q. For lim x take one for x_{θ/4} at θ/4.
2. *Extension.* A short map to Y makes Y a structure of the signature, and a morphism R → Y is a short map that keeps lim. This is (lift). Every short map h keeps lim, as h(lim x) ∼_{δ+θ} h(x_δ) ∼_{δ+θ} lim(h x) for all δ, θ. So the extension is unique, and 1 of the theorem holds.
   - *Lipschitz maps.* If f has a rational constant L > 0, use Y with ∼_ε replaced by ∼_{Lε} and lim x by the limit of δ ↦ x_{δ/L}.
   - *Two variables.* The short maps g : R → R form a complete premetric space: put g ∼_ε h if for some ε′ < ε, g v ∼_{ε′} h v for all v. Limits are taken at each v. The limit of short maps is short: for u ∼_{ε′} v with ε′ < ε, lim g(u) ∼_{δ+θ} g_δ u ∼_{ε′} g_δ v ∼_{δ+θ} lim g(v), with 2δ + 2θ ≤ ε − ε′. And g_δ ∼_{δ+θ} lim g, with ε′ = δ + θ/2. Let f : ℚ × ℚ → ℚ be short in each variable. Each f(q, –) extends to R. For |q − r| < ε the extensions are close: take ε′ with |q − r| < ε′ < ε. The locus of the v with f(q, v) ∼_{ε″} f(r, v) for all ε″ > ε′ contains ℚ and is closed under lim. So f extends to R × R. This gives u + v, max, min, −u, |u| and |u − v|.
3. *Equations.* If two maps are Lipschitz in each variable and agree on ℚ, they agree on R, by 1 in each variable: at lim x both are close to their equal values at x_δ. So R is an abelian group with a lattice order that is kept by +, and |–| has its usual laws. If φ(w) ≡ ψ(w) at all w = x_η with η small, then also at w = lim x. So inequalities between such maps go to limits. The extended maps have the old values on ℚ, so rat commutes with max, + and |–|. And ≤ is closed: if u ≤ rat(c + θ) for all θ > 0, then u ≤ rat c, since max(u, rat(c + θ)) is short in θ.
4. *u ∼_ε v gives |u − v| < ε.* First |u − v| ≤ ε, by induction on N. The first three rules are clear. For the last one, the hypothesis is |x_δ − x_η| ≤ δ + η for all η. For η ≤ θ this is ≤ δ + θ, and by 3 it holds at lim x. As ∼ is rounded, |u − v| ≤ ε′ < ε.
5. *|u − v| < ε gives u ∼_ε v.* Let |u − v| ≤ rat ε′ with ε′ < ε, and θ := (ε − ε′)/5. Take rationals q, r with u ∼_θ rat q and v ∼_θ rat r. Then rat |q − r| ≤ rat(ε′ + 2θ), by 4. If |q − r| ≤ ε′ + 2θ in ℚ, then rat q ∼_{ε′+3θ} rat r, so u ∼_ε v. If not, two different rationals have the same image. Subtract one and multiply by rationals: all rationals have the same image, and u ∼_θ rat q ≡ rat r ∼_θ v. So ∼_ε is |u − v| < ε. By the last rule |x_δ − lim x| < δ + θ for all θ, so |x_δ − lim x| ≤ δ, as ≤ is closed.
6. *Order.* If u ≤ rat q and rat r ≤ v with q < r, then rat((q + r)/2) lies between. For z take a rational s with |z − s| ≤ (r − q)/4. If s ≥ (q + r)/2 then z > u, and otherwise z < v.
7. *Product.* Let c_n(q) := min(max(q, −n), n). The map q ↦ c_n(q)² is Lipschitz with constant 2n. So it extends to S_n : R → R. For m ≥ n, S_m ∘ c_n = S_n ∘ c_n by 3, so S_m and S_n agree on [−n, n]. Every u lies in one of these intervals, by density. So the value S_n(u), for any n with |u| ≤ n, does not depend on n. As R is a set, it defines u² although n exists only merely. Put u v := ((u + v)² − u² − v²)/2. Each law is an equation between Lipschitz maps once its variables are replaced by their c_n, so it holds by 3 for all variables in [−n, n].
8. *Inverse.* For rational c > 0 the map q ↦ 1/max(q, c) is Lipschitz with constant 1/c². It extends, and u · (1/max(u, c)) = 1 for u ≥ c, by 3 with u replaced by c_n(u). So every u > 0, and every u < 0, has an inverse. *|u| > 0 gives u > 0 or u < 0:* let |u| ≥ rat r with r > 0, and s rational with |u − s| < r/4. If s ≥ r/2 then u > 0, and if s ≤ −r/2 then u < 0. If |s| < r/2 then rat r ≤ |u| ≤ rat(3r/4). Then all rationals have the same image, by the end of step 5, and both hold. Conversely let u v = 1, and |v| ≤ n. Then 1 ≤ n |u|, so |u| ≥ 1/n > 0. ∎

*Proof of 38b.* (i) gives (ii): if rat a ≤ rat b and b < a, then rat a ≡ rat b, and by the end of step 5 rat 0 ≡ rat 1. (ii) gives (i), and (i) gives (iii) with Y := R. (iii) gives (i), since f extends to R.

*Truth values.* Let Σ be a set with a locus T, the true elements, such that s ≡ s′ if T(s) ⟺ T(s′). It is *closed under countable joins* if there are elements for true and false, and a map ⋁ from sequences to Σ with T(⋁ s) iff merely T(s_n) for some n. Given such a Σ, let Y be the set of the maps U : ℚ → Σ with: U(q) iff merely U(q′) for some q′ < q. (These are the upper cuts, among them the two without an end.) Put U ∼_ε V if for some ε′ < ε, U(q) ⟹ V(q + ε′) and V(q) ⟹ U(q + ε′), for all q.
- *Symmetry and the triangle inequality* are clear. *Separation:* U(q) gives U(q′) with q′ < q, and with ε := q − q′ this gives V(q).
- *Limits:* (lim U)(q) := ⋁_δ U_δ(q − δ). It is an upper cut. To see U_η ∼_{η+θ} lim U take ε′ := η + 2θ/3 for both directions. If (lim U)(q), then U_δ(q − δ) for some δ, so U_η(q + η) as U_δ ∼_{δ+η} U_η, and so U_η(q + ε′), as cuts are closed upwards. If U_η(q), take δ := θ/3. Then U_δ(q + δ + η), so (lim U)(q + 2δ + η), and 2δ + η = ε′.
- *From ℚ:* f(r) is the cut q ↦ (r < q), which is decidable. It is short, and f 0 ≢ f 1, since only the first is true at 1.

*With countable choice* let Σ be the set of the loci {n | s_n = 1}, merely inhabited or not: the quotient of the maps s : ℕ → Bool by "both or neither have a value 1". Quotients of sets are effective, and choice picks the s for a sequence of elements, which gives ⋁. ∎

> **Theorem 38c.** Suppose there is a family of surjections C_i → ℕ, i in a set I, such that every surjection Y → ℕ from a set is refined by some C_i: there is merely a map C_i → Y over ℕ. Then there is a set of truth values closed under countable joins. So R is a complete Archimedean ordered field.

*Proof.*
1. *Codes.* Let W be the first set with points ⊤, ⊥ and an operation sup from the pairs of an i and a map w : C_i → W. It has no equations, so its structure map ⊤ ⊔ ⊤ ⊔ Σ_i Fun(C_i, W) → W is an equivalence. Let T → W be the image of the first family with a point over ⊤, and a point over sup(i, w) for each c in C_i and each point over w_c. Its structure map is an equivalence too, so with the one of W: ⊤ is true, ⊥ is not, and sup(i, w) is true iff merely some w_c is.
2. *Quotient.* Let Σ be the quotient of W by "a is true iff b is". Quotients of sets are effective, so truth is a locus of Σ, and Σ is extensional.
3. *Joins.* Let s : ℕ → Σ. The set Y of the pairs (n, a) with a in W over s_n is a cover of ℕ. So merely there are an i and a map C_i → Y over ℕ, that is w : C_i → W with w_c over s_{n(c)}. The class of sup(i, w) is true iff merely some s_{n(c)} is, so iff merely some s_n is, as C_i → ℕ is surjective. By extensionality it does not depend on the choices. So ⋁ s is defined, since a map with one value from something that exists merely, into a set, gives that value. ∎

The hypothesis is the case of ℕ of the axiom WISC ("weakly initial sets of covers"). Under countable choice the one cover ℕ → ℕ is enough. *Why the proof does not give the hypothesis itself:* the covers Y that occur in step 3 are a family over the set of all s : ℕ → Σ. If the C_i were these, nothing more would be needed. But Σ is made from the C_i.

> **Corollary 38d** (from a researcher's answer, read in `truth-values-without-a-universe.md` §1). 0 ≢ 1 in R as soon as there is one poset with suprema of increasing sequences and elements x ≤ y with x ≢ y. Nothing is asked about when a supremum is true.

*What is left* (G38-2). The question is whether 0 ≢ 1 holds with no hypothesis, so whether such a poset exists (`truth-values-without-a-universe.md`). The kernel has no set of all truth values. The classifier of a given family of propositions (`directed-classifier.md`) is one for these propositions, but a sequence in it is a sequence of propositions each of which is *merely* a member. To write the join as a member one has to choose. This is where a universe, a subobject classifier or covers as in 38c are used. *Where a counterexample would have to be.* The hypothesis of 38c can fail in a topos (D. M. Roberts, [arXiv:1311.3074](https://arxiv.org/abs/1311.3074), already at ℕ). But a topos has a subobject classifier, so 0 ≢ 1 holds there. So a counterexample has all first structures, and neither a subobject classifier nor such covers of ℕ. Models by setoids, and the usual ones by realizability, satisfy countable choice, so by 38b they are none. The first set with ⊤, ⊥ and countable joins exists too, as a first structure. That ⋁ s = ⊤ gives merely s_n = ⊤ for some n is the same question for it. So the first proof's claim that R contains ℚ was a gap as well, and the reading did not list it. The book's R maps to this R. Where propositions can be classified, the book's argument (Gilbert's Theorem 3.16) gives its relation ∼ the triangle inequality, and the two agree.

## 16. Adjunctions and equivalences from part of the data

### 16.1 Adjunction cores (C23)

*Source:* R. Street, [*The core of adjoint functors*](https://arxiv.org/abs/1112.0094), Theorem 2.

> **Proposition 39.** Let A and X be 1-categories, U : Core(A) → Core(X) and F : Core(X) → Core(A) maps, and π : Hom_A(F x, a) ≃ Hom_X(x, U a) over Core(X) × Core(A). Put α_a := π⁻¹(1_{U a}). If
> (N) π(g f) ≡ π(g α_a) · π(f) for all f : F x → a and g : a → b,
> then U and F extend to functors with F ⊣ U and π as its equivalence, in exactly one way.

*Proof.* Put U g := π(g α_a). Then U 1 = π(α_a) = 1. By (N) at f := g α_a, U(h g) = π(h g α_a) = π(h α_b) · π(g α_a) = U h · U g. On isomorphisms this is the given U, since π is a map over Core(A). So U is a functor (Theorem 6a of `literature-rows-written-out.md`), and (N) says that π is natural in a. So π⁻¹ makes F x a representing object of Hom_X(x, U –) for each x, and Theorem A of `pointwise-kan-extension.md` extends F. On isomorphisms the extended F is the given one, since π is natural over Core(X). Any extension has U g = π(g α_a) by naturality, so U is unique, and then F is. ∎ By duality it is also enough that π is natural in x. In a poset (N) is empty. For (∞,1)-categories (N) has higher coherences, and the statement is Theorem A itself, for a functor U.

> **Proposition 40.** Let f : x → a, u : a → x, η : 1 → u f and ε : f u → 1 be cells in a 2-category with εf · fη ≡ 1. Then e := uε · ηu is an idempotent on u. If e = i r with r i = 1 through u′, then f ⊣ u′. If e is invertible, f ⊣ u.

*Proof.* By interchange e e = uε · ufuε · ηufu · ηu = uε · uεfu · ufηu · ηu = uε · u(εf · fη)u · ηu = e. With η′ := r f · η and ε′ := ε · f i: ε′f · fη′ = εf · f(e f) · fη. As (e f) · η = uεf · ηuf · η = uεf · ufη · η = η, this is εf · fη = 1. And u′ε′ · η′u′ = r · (uε · ηu) · i = r e i = 1, by naturality of r and i. An invertible idempotent is 1. ∎

### 16.2 Biadjunctions become coherent (C16)

*Sources:* N. Gurski, *Biequivalences in tricategories* (TAC 26, 2012), and P. Pstrągowski, [arXiv:1411.6691](https://arxiv.org/abs/1411.6691), Theorem 2.7, for dual pairs in a monoidal bicategory.

> **Theorem 41.** Let K be a 3-category with f : x → a, g : a → x, η : 1 → g f, ε : f g → 1, and invertible 3-cells s : εf · fη ≅ 1 and t : gε · ηg ≅ 1. Then there is exactly one s′ with the first swallowtail equation for (s′, t). The second one holds for it too. If f is a biequivalence with inverse g, there are such η, ε, s, t with η and ε equivalences.

*Proof.* For p : z → x and q : z → a let Φ : Hom(f p, q) → Hom(p, g q) be φ ↦ gφ · ηp. By s and t it is an equivalence of categories, with inverse ψ ↦ εq · fψ.
1. *s′.* Φ sends the cells εf · fη → 1_f to the cells gεf · gfη · η → η. One such cell is the interchange gfη · η ≅ ηgf · η followed by t f. Let s′ be the cell that Φ sends to it. That Φ(s′) is this cell is the first swallowtail equation. Since Φ is fully faithful, s′ exists, is unique, and is invertible.
2. *The second equation.* It compares two cells ε · fgε · fηg → ε: one is ε · f t, and the other is the interchange ε · fgε ≅ ε · εfg followed by ε · s′g. Apply Φ. The source becomes gε · gfgε · gfηg · ηg ≅ T T, for T := gε · ηg, by interchange. The first cell becomes T t. By 1 the second becomes t T. Now t · T t = t · t T by interchange, both being t ∗ t, and t is invertible. So T t = t T, and Φ is faithful.
3. *Biequivalences.* Let η : 1 → g f and ε₀ : f g → 1 be equivalences. Then Φ is an equivalence, as g on homs and composition with ηp are. Let ε be the arrow with Φ(ε) ≅ 1_g, by a cell t. So ε is an equivalence, since gε · ηg ≅ 1 and g reflects them. And s is the cell that Φ sends to the one in 1. ∎

*For K with cells of all dimensions above 3 that are invertible,* the same argument shows that the data (ε, t, s′, first swallowtail) over (f, g, η) form a contractible groupoid if Φ is an equivalence: each step takes the fibre of an equivalence. Theorem 1 of `last-literature-rows.md` then gives all higher coherence.

### 16.3 Two forms of coinductive invertibility (D23)

A *two-sided system* in Y is as a system of ω-equivalences (`literature-rows-written-out.md` §1), but with one inverse v and cells u v → 1 and v u → 1 in the system.

> **Proposition 42.** An arrow lies in a two-sided system merely iff it lies in a system with a left and a right inverse.

*Proof.* From left to right take g := h := v. For the other direction take the system P of all ω-equivalences of all iterated homs of Y, that is, of all maps from E. Let d be in P, with g, h and l : (d then g) → 1, r : (h then d) → 1 in P. By Proposition 3b of that note g is in P. The cell (g then d) → (h then d then g then d) → (h then d) → 1 uses an inverse of r, then l, then r. All are in P by 3a and 3b, and so are whiskerings and composites. So d has the one inverse g with both cells in P. These choices, merely made at each d, give the property. *A chosen system* needs them as a function of d, and here they are one: the formula above starts from the data g, h, l, r of d and the inverses that 3b constructs. ∎

*As data the two differ.* A map from E is an arrow with left and right inverses, and the data are unique in a complete object. A two-sided system carries more: already in a groupoid, u v ≡ 1 and v u ≡ 1 without a further law add a loop.

## 17. Functor categories, commas, double categories, fibrations

### 17.1 Homs of a functor category (D16)

*Definition.* For f, g : A → C the **lax end** of Hom_C(f –, g –) is the last W with W → Hom_C(f a, g a) at each a, and for each arrow and each cell of A the square of lax naturality. That is, maps Z → W are the maps A → [ΣZ, C] whose ends are f and g. Here ΣZ is the object with two points and one hom Z, so that the fibre of [ΣZ, C] over (c, c′) is the maps Z → Hom_C(c, c′).

> **Proposition 43.** Hom_{[A, C]}(f, g) is the lax end of Hom_C(f –, g –), for the function object whose arrows are lax transformations. For the function object of × and an (∞,1)-category C it is the end.

*Proof.* A map Z → Hom_{[A, C]}(f, g) is a map ΣZ → [A, C] with ends f and g. This is a map A ⊗ ΣZ → C, or ΣZ ⊗ A → C, on the side that belongs to [A, C], with given ends. By the other residual it is a map A → [ΣZ, C]. For × and C an (∞,1)-category, a family of groupoids Hom_C over Cᵒᵖ × C, sections over Tw(A) are natural transformations (§11.3 and Theorem 11 of `literature-rows-written-out.md`). ∎ This is (lift→) with a parameter: an arrow into a limit is given by its legs, on W ⊗ ⟦D¹⟧.

### 17.2 The comma is a functor of lax triangles (D13)

Let C be an object, and 𝔹 the object of functors between the members of a given family of categories (`directed-classifier.md`), to which C belongs. 𝔹 // C has as objects the f : A → C. An arrow from f to f′ is a : A → A′ with φ : f′ a ⇒ f. For g : B → C take b : B → B′ with ψ : g ⇒ g′ b, and call this C ∖ 𝔹.

> **Proposition 44.** If the commas f ↓ g are in 𝔹, there is a functor (𝔹 // C) × (C ∖ 𝔹) → 𝔹 with values f ↓ g. On arrows it sends (x, y, h : f x → g y) to (a x, b y, ψ_y · h · φ_x).

*Proof.* A map Z → f ↓ g is a pair p : Z → A, q : Z → B with a cell κ : f p ⇒ g q. Let M be the family over 𝔹ᵒᵖ × (𝔹 // C) × (C ∖ 𝔹) of these data. An arrow of the last two factors acts by pasting, κ ↦ ψq · κ · φp, and pasting is composition in Hom_𝔹(Z, C). So M is a pullback of composites of representable families, and it is covariant in the last two factors. At each object it is represented by f ↓ g, by (lift). By Theorem A of `pointwise-kan-extension.md`, in the other variance, the representing objects form a functor. The formula is the case of a point Z. ∎ Triangles with φ and ψ in the other direction do not act on commas.

### 17.3 Framed bicategories (C20)

A **double category** is a Segal family X over Δ whose X_n are 1-categories, with V := X₀. It is **framed** if every vertical arrow v has a companion v_* and a conjoint v^*. A conjoint is a companion after the order of the horizontal arrows is reversed: v^* in X₁(y, x) with squares 1_x → v^* over (v, 1) and v^* → 1_y over (1, v), and the two laws.

*Source:* M. Shulman, [*Framed bicategories and monoidal fibrations*](https://arxiv.org/abs/0706.1286), Appendix C, against Wood's proarrow equipments, where j is bijective on objects. Here it is essentially surjective, the univalent form.

> **Theorem 45.** Framed double categories are the maps j : V → L, from a 1-category to a 2-category, that hit every object merely and send each arrow to a left adjoint. Maps of them, up to ≡, are the squares from j to j′. So an equivalence of framed double categories is an equivalence V ≃ V′ with one L ≃ L′ over it.

*Proof.* By Theorem 3 of `objects-from-their-squares.md` the double categories with companions are the maps j, with X = Q_V(L) and v_* = j v. Its homs are the X₁(x, y), so L is a 2-category iff X₁ has 1-categories as fibres over V × V. As V is a 1-category, X₁ is one then too. In Q_V(L) a square f → f′ over (v, w) is a cell f · j w → j v · f′ (Lemma 4 there, composition written in the order of the arrows). So the two squares of a conjoint are cells 1_x → j v · v^* and v^* · j v → 1_y, and the two laws are the triangle equations. So a conjoint of v is a right adjoint of j v. The part on maps is Theorem 3. ∎ *Examples:* spans, bimodules and relations, with L from `objects-from-homs.md` and V → L the graph of a map.

### 17.4 Fibred bicategories (C10)

*Source:* M. Buckley, [*Fibred 2-categories and bicategories*](https://arxiv.org/abs/1212.6283), Definition 3.1.5. Its variance is contravariant in arrows and 2-cells. By the dualities of the sheet (§7, *Variance* and *Side*) the four variances are treated alike. The text is for Fib⁺ at ◁, covariant in both.

> **Proposition 46.** Let p : E → B be a map of 2-categories. It is in Fib⁺ iff
> (a) for each e and f : p e → x there is a cocartesian arrow e → f_! e over f;
> (b) each E(e, e₁) → B(p e, p e₁) is a cartesian fibration;
> (c) cartesian 2-cells are closed under whiskering on both sides.
> For a family F of 1-categories over a groupoid K, such p with fibres merely among the F_k are the functors from B to the 2-category of the F_k.

*Proof.* *From Fib⁺.* (a) is part of the definition. An arrow g : e → e₁ over f is a vertical arrow f_! e → e₁. A 2-cell β : f ⇒ f′ gives β_! : f_! e → f′_! e, since α is a functor on T E. For g′ over f′ the arrow f_! e → f′_! e → e₁ is g with a cartesian cell g ⇒ g′ over β. So a 2-cell over β is cartesian iff it is of this form. This form is kept by composition with h over k, as k_!(β_!) is the transport along k β, and by composition with m : e₀ → e, by naturality of β_! in e. These are (b) and (c).

*To Fib⁺.* Let R be the family over (T E)ᵒᵖ × E whose fibre at ((e, f), e₁) is the category of m : e → e₁ and k : x → p e₁ with p m ≡ k f. An arrow (e₀, f₀) → (e, f) of T E is n : e₀ → e and b : x₀ → x with a cell σ : b f₀ ⇒ f · p n. It sends (m, k) to the arrow over k b f₀ that is the cartesian lift of kσ at m n, and to k b. This exists by (b), and it is functorial by (c). So R is a family. By (a) it is represented at each object of T E by f_! e. Here "cocartesian" is meant in the sense of the sheet, by homs: E(f_! e, e₁) ≃ E(e, e₁) ×_{B(pe, pe₁)} B(x, pe₁) as categories, not only on arrows. By Theorem A of `pointwise-kan-extension.md` there is α : T E → E with α ↓ E ≃ R. The arrow ℓ is the image of 1, and the equivalence says that ℓ is cocartesian.

The last statement is Theorem 2 of `directed-classifier.md`. Its homs are Fun(F_k, F_{k′}), 1-categories, so the classifying object is a 2-category. ∎ That all fibred bicategories over B together form a tricategory equivalent to one of functors needs a universe (J3).

## 18. Monoidal categories, continued

### 18.1 Doubly degenerate tricategories (E4)

> **Theorem 47.** Let T be a 3-category with a point pt such that every object is merely pt and every arrow pt → pt is merely 1. Then V := Hom(1_pt, 1_pt) is a braided monoidal 1-category. This is an equivalence between the groupoid of the (T, pt) with V in a given family and that of the braided monoidal 1-categories.

*Proof.*
1. (T, pt) is the same as a Segal family over Δ with X₀ = ⊤, X_n = Mⁿ and M := Hom(pt, pt), by Theorems C to E of `segal-families-by-modules.md`. The 2-category M has every object merely the unit.
2. The same theorem with parameters (Theorem F there, for the base Δ) applies to each Mⁿ with its unit. Its hypothesis holds: the structure maps Mⁿ → Mᵐ keep the unit, so they give maps of nerves. So (T, pt) is a family over Δ × Δ with the values V^{mn} and both Segal conditions. That is a monoidal structure ⊗ on V, with a second one, ⊡, whose functors are strong monoidal for ⊗. Both have the same unit 1, as X_{0,n} = ⊤.
3. a ⊡ b ≅ (a ⊗ 1) ⊡ (1 ⊗ b) ≅ (a ⊡ 1) ⊗ (1 ⊡ b) ≅ a ⊗ b. This carries ⊡ to ⊗ with its unit cells. So the groupoid of the ⊡ is that of the strong monoidal structures (a ⊗ b) ⊗ (c ⊗ d) ≅ (a ⊗ c) ⊗ (b ⊗ d) on ⊗ that are 1 when b or c does not occur, with an associator for ⊡. That associator is no choice: it respects ⊗ and is the identity when two of its three entries are 1, and (a, b, c) is (a, 1, 1) ⊗ (1, b, 1) ⊗ (1, 1, c). So it is that of ⊗. Such a cell is determined by c_{b,c}, its value at a = d = 1. The two hexagons are the compatibility with the associators in the two directions, and conversely a braiding gives such a cell. These are finitely many equations in a 1-category: A. Joyal, R. Street, *Braided tensor categories*, §5, where these are the "multiplications" on V. That the associator of ⊗ does respect the cell is a consequence of the hexagons. ∎

*The extra structure.* E. Cheng and N. Gurski, [*The periodic table of n-categories II*](https://arxiv.org/abs/0706.2307), find that a doubly degenerate tricategory has more data than a braiding, and that the comparison with braided categories is not faithful. There the one object and the one arrow are not part of what maps must keep, and structure cells at them are free choices. Here pt is a point that maps keep, and "the only arrow is 1" is the property above. Then nothing is left over.

### 18.2 The Int construction (E9)

Let V be a symmetric traced monoidal 1-category, with Tr^v : V(a ⊗ v, b ⊗ v) → V(a, b). Let K := Core(V) × Core(V), and H((a, u), (b, v)) := V(a ⊗ v, b ⊗ u). Symmetries are not written.

> **Theorem 48.** H is the family of homs of a compact closed 1-category Int(V), and a ↦ (a, 1) is a fully faithful strong monoidal functor V → Int(V) that keeps the trace. For a compact closed W, the groupoid of symmetric strong monoidal functors Int(V) → W is that of the traced symmetric monoidal functors V → W.

*Proof.* The composite of f in V(a ⊗ v, b ⊗ u) and g in V(b ⊗ w, c ⊗ v) is Tr^v of a ⊗ w ⊗ v → b ⊗ u ⊗ w → c ⊗ v ⊗ u, by f and then g. The unit at (a, u) is 1 on a ⊗ u.
- *Unit laws:* move the other map out of the trace by naturality. What is left is the trace of a symmetry, which is 1 (yanking).
- *Associativity:* by superposing and naturality both sides are Tr^w Tr^v and Tr^v Tr^w of the same map, and both are Tr^{v ⊗ w} (vanishing, and sliding for the symmetry).

So Theorem 6 of `literature-rows-written-out.md` gives Int(V), and Theorem 6a gives functors out of it. Put (a, u) ⊗ (b, v) := (a ⊗ b, u ⊗ v), and f ⊗ f′ on arrows. It keeps composites, as Tr^v f ⊗ Tr^{v′} f′ = Tr^{v ⊗ v′}(f ⊗ f′) by superposing and vanishing. Associators and symmetries are those of V.
- *Duals.* (a, u)* := (u, a). The unit 1 → (a ⊗ u, u ⊗ a) and the counit are symmetries u ⊗ a → a ⊗ u, and the triangle equations are yanking.
- *V → Int(V).* H((a, 1), (b, 1)) = V(a, b), and composites have a trace over 1, which is nothing. The trace of f : a ⊗ v → b ⊗ v made in Int(V) with the duals is Tr^v f.
- *Universal property.* Every object is (a, 1) ⊗ (u, 1)*. So a functor G has G(a, u) ≅ G a ⊗ (G u)*, and on arrows it is given by the mates of G f. This defines G from a traced functor V → W: it keeps composites because the trace of W is made from duals. An invertible monoidal transformation of traced functors extends in one way, by its mates. ∎

*Only for groupoids.* Every monoidal transformation between functors Int(V) → W is invertible, since all objects have duals. Between traced functors V → W that is false. *Example:* V is the category of finite sets and bijections, with the trace by feedback, W the finite-dimensional vector spaces. A line L gives a traced functor n ↦ L^{⊗n}. The family that is 1 at n = 0 and 0 for n > 0 is a monoidal transformation of it.

*Source:* A. Joyal, R. Street, D. Verity, *Traced monoidal categories* (from memory).

### 18.3 Day convolution (E17)

Let V be a monoidal (∞,1)-category. Families are covariant over V, with groupoids as fibres. F ∗ G is the free family on ∫F × ∫G → V × V → V, that is, Lan of F ⊠ G along ⊗.

> **Theorem 49.** (a) Maps F ∗ G → H are the maps F(x) × G(y) → H(x ⊗ y), natural in x and y. (b) (F ∗ G) ∗ K and F ∗ (G ∗ K) are both the free family on ∫F × ∫G × ∫K → V, Hom(1, –) is a unit, and Hom(x, –) ∗ Hom(y, –) ≃ Hom(x ⊗ y, –). (c) If K is a groupoid of families that contains, merely, Hom(1, –) and with F and G also F ∗ G, then there is a monoidal (∞,1)-category with these families as objects, their maps as arrows, and ∗ as product, with all coherence.

*Proof.* (a) is the property of the free family. (b) Fix a point of ∫F over x. Maps G ∗ K → H(x ⊗ –) are the maps from ∫G × ∫K, by (a), and all of this is natural in the point. The unit: the free family on the point 1 is Hom(1, –), so maps from ∫F × ∫Hom(1, –) to H(– ⊗ –) are maps F → H(– ⊗ 1). For representables use the point (x, y).

(c) Let Mul(F₁, …, F_n; H) be the groupoid of maps ∏∫F_i → H over ⊗ : Vⁿ → V. We need one object with these as homs.
1. For [n] in Δ let Int[n] be the poset of its intervals J, with an arrow J → J′ for J ⊃ J′. A map α : [m] → [n] gives Int[m] → Int[n].
2. Let 𝔹 be the object of the functors between the products of the ∫F_k and the powers of V (`directed-classifier.md`), and Y → Δᵒᵖ the covariant family with fibres Fun(Int[n], 𝔹). V gives a section 𝒱 of Y, with 𝒱_n(J) := V^J. Along α it has the maps V^{α(J)} → V^J that multiply. *With all coherence:* the pairs (n, J) with J in Int[n] are the objects of a category E, the total object of the Int[n], and 𝒱 is the composite of E → Δᵒᵖ, (n, J) ↦ J, with the functor Δᵒᵖ → 𝔹 of V^⊗.
3. A list F = (F₁, …, F_n) gives the object J ↦ ∏_{i in J} ∫F_i of Y over [n], with a map to 𝒱_n. Let 𝒫^⊗ be the full image of the lists in the slice Y / 𝒱 over Δᵒᵖ.
4. *Homs.* An arrow over α from F to G is a map ∏_{α(J)} ∫F_i → ∏_J ∫G_j for each J, over V^{α(J)} → V^J, natural in J. As it commutes with the projections to the one-step intervals, it is the product of its components there. So it is one element of Mul(F_i, i in α(j); G_j) for each j.
5. So 𝒫^⊗ → Δᵒᵖ has cocartesian lifts of inert maps, by restriction of lists, and it satisfies the Segal condition. It has lifts of active maps, by (a) and (b): the lift is the list of the convolutions of the intervals, and a composite of two lifts is one. So it is a monoidal category. ∎

### 18.4 Polynomial functors and comonads (E20)

A **polynomial** is a map B → A of groupoids, with functor P(X) := Σ_a Fun(B_a, X). In several variables, I ← B → A → J acts on families over I by base change, function objects over A, and sums over J. By Yoneda at the families B_a, maps P → P′ are the pairs of φ : A → A′ and φ♯ : B′_{φ a} → B_a. Composites of polynomials are polynomials, with positions (a, k : B_a → A′) and directions Σ_{b in B_a} B′_{k b}.

> **Theorem 50.** Let A be a set and B_a sets. Comonad structures on P are the category structures with A as the set of objects and B_a as the set of arrows out of a.

*Proof.* A counit P → X is a point 1_a in each B_a. A comultiplication P → P P sends a to (a₀, cod : B_{a₀} → A) with a map comp : Σ_{b in B_{a₀}} B_{cod b} → B_a. The first counit law says a₀ = a and comp(b, 1_{cod b}) = b. The second says cod(1_a) = a and comp(1_a, b) = b. Coassociativity on positions is cod(comp(b, c)) = cod(c), and on directions it is associativity of comp. These are the laws of a category. ∎ Theorem 6 of `literature-rows-written-out.md` makes it an object C with a map A → C that hits every object, with homs {b in B_a : cod b = a′}. Maps of comonads go to pairs (φ, φ♯) that keep units, codomains and composites, which are the cofunctors.

**With coherences, for groupoids.** Let 𝔹 be the object of the groupoids in a given family (`directed-classifier.md`) that contains the B_a and is closed under finite limits, under sums over A, and under sections over the B_a. (Without the B_a the functor P on 𝔹 need not determine them, and step 3 needs cod_a as an object of 𝔹_A.) A comonad on 𝔹 is a comonadic functor U : 𝒬 → 𝔹 with a right adjoint R, as in `monads-and-fractions.md` §1 with directions reversed. Its functor is U R. Write 𝔹_A for the families over A with members in 𝔹, and Σ_A : 𝔹_A → 𝔹 for the total object.

> **Theorem 50a.** Comonads on 𝔹 with functor P(X) = Σ_a Fun(B_a, X) are the Segal families X over Δ with X₀ = A and X₁ → A, the source, equal to B → A. The coalgebras are the covariant families of groupoids over the category L_X.

*Proof.*
1. *From a category to a comonad.* Let j : A → L be the map to L := L_X, and U the functor M ↦ Σ_A j\*M from covariant families over L. It has the right adjoint that sends Y to j_* of the constant family Y. Its value at j a is Fun(B_a, Y), since B_a is the groupoid of the arrows out of j a with an end in A. So U R = P. U is conservative, as j hits every object. Let M^• be a cosimplicial family that is split after U, with value x in 𝔹. Its limit exists: at j a it is the limit of the M^•(j a), which is the fibre of x → A at a, since Σ_A keeps limits over connected diagrams. So it is in 𝔹, and U keeps the limit. So U is comonadic, by the dual of Theorem 2a of `monads-and-fractions.md`.
2. *From a comonad to one on 𝔹_A.* Let U ⊣ R be comonadic with U R = P. The object R(⊤) is last in 𝒬, and U R(⊤) = P(⊤) = A. So U factors as Σ_A U′ with U′ : 𝒬 → 𝔹_A, U′(W) := (U W → A). P keeps pullbacks, so 𝒬 has them and U keeps them: the pullback of the cofree resolutions R Pⁿ U W_i is formed at each n, where it is cofree, and it is split after U, so it has a limit that U keeps. For E in 𝔹_A let R′(E) := R(ΣE) ×_{R(A)} R(⊤), along the map R(⊤) → R(A) that belongs to the identity of A. Then Hom(W, R′E) is the groupoid of the maps U W → ΣE over A. So U′ ⊣ R′. The map A = P(⊤) → P(A) gives cod_a : B_a → A, and K := U′R′ is K(E)_a = the maps B_a → ΣE over cod_a, that is the sections of cod_a\*E over B_a. U′ is comonadic, by the same Theorem 2a: it is conservative as U is. If a cosimplicial object is split after U′, it is so after U, so its limit exists and U keeps it, and U′ keeps it because Σ_A detects limits over connected diagrams.
3. *A category on A.* For a in A let ω_a : 𝒬 → 𝔹 be W ↦ U′(W)_a, and let L be the full image of a ↦ ω_a in Fun(𝒬, 𝔹). As U′ ⊣ R′, maps ω_a → ω_{a′} are the maps K(–)_a → (–)_{a′} of functors on 𝔹_A. By 2, K(–)_a is Hom(cod_a, –), with cod_a : B_a → A as a point of 𝔹_A. So by Yoneda Hom_L(a, a′) = {b in B_a : cod_a b = a′}. The nerve of L with vertices A is a Segal family with X₀ = A and X₁ = B, over A by the source.
4. *Coalgebras.* W ↦ (a ↦ ω_a(W)) is a functor G from 𝒬 to the covariant families over L with members in 𝔹, over 𝔹_A. Both are comonadic over 𝔹_A, by 2 and 1. At a, the comonad of the families over L is E ↦ sections of E over the arrows out of a, which is K(E)_a, and G induces this identification. So G is an equivalence on the cofree objects. By the dual of `monads-and-fractions.md` §1 and Theorem 2 a comonadic functor is determined by the full image of the cofree objects. So G is an equivalence.
5. *Both ways round.* From X, the functors ω_a on families over L_X are the values at j a, and by Yoneda the maps between them are the arrows of L_X. So step 3 gives L_X back, with its vertices. From a comonad, G is an equivalence over 𝔹, so step 1 gives U back. ∎

## 19. Dold–Kan for 1-categories (A24)

> **Theorem 51.** Let C be an additive 1-category in which idempotents split. Then Fun(Δᵒᵖ, C) is equivalent to the category of chain complexes N₀ ← N₁ ← … in C.

*Proof.* Chain complexes form a limit over ℕ.
1. *N.* N X_n is the common kernel of d₁, …, d_n on X_n, with ∂ := d₀. It exists: for 0 ≤ j ≤ n let N^j_n be the common kernel of the d_l with l > n − j. For i := n − j ≥ 1 the map s_{i−1} takes N^j_{n−1} to N^j_n, because d_l s_{i−1} = s_{i−1} d_{l−1} for l > i. And d_i s_{i−1} = 1. So N^j_n = N^{j+1}_n ⊕ s_{i−1} N^j_{n−1}, where N^{j+1}_n is split off by the idempotent 1 − s_{i−1} d_i. By induction N^n_n = N X_n exists. ∂∂ = d₀d₀ = d₀d₁ = 0.
2. *X from N X.* Unfolding the sums in 1, X_n ≅ ⊕ N X_k over the surjections σ : [n] → [k], by the maps σ*. Each surjection occurs once: the largest i with σ(i − 1) = σ(i) is the first s_{i−1} that is used.
3. *Γ.* For a complex N let Γ(N)_n be the sum of the N_k over the surjections σ : [n] → [k]. For θ : [m] → [n] write σ θ = δ τ, with τ onto and δ : [j] → [k] injective. Send the summand σ to the summand τ, by 1 if δ = 1, by ∂ if δ = d⁰ : [k − 1] → [k], and by 0 otherwise. *It keeps composites:* it is enough to see this for δ δ′. If neither is 1, δ δ′ misses two elements, so the value is 0. One by one the value is 0 too, as it is ∂∂ or contains a 0. So it is a functor Δᵒᵖ → C, by Theorem 6a of `literature-rows-written-out.md` (Δ has sets of arrows).
4. *Both composites.* In Γ(N)_n the common kernel of d₁, …, d_n is the summand of σ = 1: on it these d_i are 0, and by 2 the other summands are the images of degeneracies, a complement. On it d₀ is ∂. So NΓ ≅ 1. The maps in 2 give Γ(N X) → X. It commutes with θ, because δ* on N X_k is ∂ for δ = d⁰, and is 0 if δ misses an element i ≥ 1. It is invertible by 2. Both are natural. ∎

## 20. Open items

| Item | Owner |
|---|---|
| A reading of §§1 to 9 | done (`reviews/sketched-rows-check-2026-12-23.md`) |
| J-1 of that reading, weights in a bounded dimension | done: Theorem 13a in §6.2, read (`reviews/sketched-rows-check-2-2026-12-23.md`) |
| A reading of Lemma 13b and of the repair of Theorem 23 | done (`reviews/lemma-13b-and-theorem-23-reading-2026-12-23.md`) |
| A reading of §§13 to 15 | done (`reviews/sketched-rows-13-15-check-2026-12-23.md`), points written in |
| A reading of §§16 and 17 | done (`reviews/sketched-rows-16-17-check-2026-12-23.md`), points written in |
| A reading of §§18 and 19, Theorem 50a included, and of the step added to Lemma 13b | done (`reviews/sketched-rows-check-3-2026-12-23.md`), points written in |
| A reading of Theorem 2a of `monads-and-fractions.md` (monadicity with split simplicial objects), which Theorem 50a uses | done (`reviews/theorem-2a-monadicity-reading-2026-12-23.md`): it holds, and Theorem 50a uses it within its hypotheses |
| A reading of Proposition 35a | done (`reviews/sketched-rows-reals-and-bisimulation-check-2026-12-23.md`), points written in |
| G38-1, the triangle inequality for ∼ and closeness to a limit | repaired in §15.7 by the declaration of ∼. Theorems 38a to 38c are read (`reviews/cauchy-reals-second-version-check-2026-12-23.md`), points written in |
| G38-2: rat 0 ≢ rat 1 with no hypothesis, and in general recursion into families for first structures with infinitely many arguments and equations | this note's author. For researchers: `conjectures/outbox/truth-values-from-initial-algebras-r2.md`, read, ready to send |
