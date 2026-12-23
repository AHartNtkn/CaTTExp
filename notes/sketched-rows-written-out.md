# Sketched rows of the literature list, written out

*2026-12-23, ledger S125. "List wanted results from the literature", at the coordinator's request. By hand, argument level. **§§1 to 9 (Propositions and Theorems 1 to 17) are read** (`reviews/sketched-rows-check-2026-12-23.md`): they hold, with the points R-1, C-1, M-1 and M-2 there written in. **Theorem 13a and §§10 to 12 (Theorems 18 to 24 and Proposition 25) are read too** (`reviews/sketched-rows-check-2-2026-12-23.md`): they hold, with the points S-1 to S-5 there written in, of which Lemma 13b (S-1) is by the reader and unread. §§13 to 15 are **unread**. The rows are those that `wanted-results-literature-compared.md` §0.2 counts as sketched, taken in the order of its §0.3. First batch, §§1–5: A9, A11, A12, A15, B12, B13, B17, B20, B22, E8, F4. Second batch, §§6–9: C1, C11, C14, E1, G4, H1. Third batch, §§10–15: A16, B8, B16, B18, B19, B28, C12, C13, E2, E21, F5, F10, F12, F14, F16, F20, G6, G9, G12, G13, H7, H9, H10.*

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
The factorisation exists by induction on k. For k = 0 take I := Q. For k = 1 take the full image. For k ≥ 2 let I have the objects of P, and as homs the factorisations, for k − 1, of Hom_P(x, y) → Hom_Q(f x, f y). The factorisation for k − 1 is unique, as it is the one of Theorem 18 with unique fillers, and it keeps products, as [A, –] keeps unique fillers. So the homs with their composites form a Segal family, and I exists by Theorem C of `segal-families-by-modules.md`. ∎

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

> **Proposition 28.** Let X₀ → X₁ → … → X_N be groupoids with X₀ a finite set and X_n the pushout of X_{n−1} along a map from C_n × S^{n−1} → C_n, for finite sets C_n. Then Hⁿ(X_N; M) is the cohomology of the complex M^{C_0} → M^{C_1} → …, with the coboundary M^{C_n} ≃ H̃ⁿ(X_n/X_{n−1}) → Hⁿ(X_n) → H̃ⁿ⁺¹(X_{n+1}/X_n) ≃ M^{C_{n+1}}.

*Proof.* X_n/X_{n−1} is a wedge of n-spheres over C_n, so its reduced cohomology is M^{C_n} in degree n and 0 elsewhere, by Proposition 25. By the long exact sequences, Hᵏ(X_n) → Hᵏ(X_{n−1}) is invertible for k < n − 1 and injective for k = n − 1, and Hᵏ(X_n) = 0 for k > n. So Hⁿ(X_N) ≃ Hⁿ(X_{n+1}), which is the kernel of Hⁿ(X_n) → M^{C_{n+1}}. And Hⁿ(X_n) is the cokernel of Hⁿ⁻¹(X_{n−1}) → M^{C_n}, on which M^{C_{n−1}} has the same image, because M^{C_{n−1}} → Hⁿ⁻¹(X_{n−1}) is surjective. As the map M^{C_n} → Hⁿ(X_n) is surjective, the kernel is the cohomology at C_n. ∎

### 13.4 Higher groups (F12)

A **higher group** is a pointed connected groupoid BG, with G := ΩBG. By Theorem 10 of `filtered-colimits-finality-lax-adjoints.md` at n = 1 it is the same as a grouplike A∞-monoid. A homomorphism is a pointed map.

> **Proposition 29.** Actions of G on groupoids, that is families over BG, correspond to maps into the classifier of their fibres. For a family X over BG let X_{hG} be its total object and X^{hG} its object of sections. Then maps X_{hG} → Z are the maps of actions from X to the constant Z, and maps from a constant W to X are the maps W → X^{hG}. The action of G on itself has X_{hG} ≃ ⊤. For φ : H → G, families over BH and BG are related by φ_! ⊣ φ* ⊣ φ_*, with X_{hG} and X^{hG} the case G = 1.

*Proof.* The classifier: `wanted-rows-derivations.md` §5. The two universal properties are those of total objects and of sections. The action of G on itself is x ↦ (pt ≡ x), whose total object is contractible. The adjoints are pushforward along Bφ, by first and by last structures (Lemma 2a of `wanted-rows-second-batch.md`). ∎

## 14. More on monads

### 14.1 Lax-idempotent monads (C13)

Let (T, η, μ) be a monad on a 2-category K, with T a 2-functor, and λ : T η ⇒ η T a modification with λ · η = 1 and μ · λ = 1.

> **Proposition 30.** μ_x ⊣ η_{T x} with identity counit. A pseudo-algebra structure on x with a η_x ≅ 1 is the same as a left adjoint a of η_x with invertible counit. So it is a property of x.

*Proof.* The unit 1 → η_{T x} μ_x is T μ_x · λ_{T x}. The triangle laws are the two equations for λ, by naturality.
- *From an algebra.* Put u := (1 ≅ T a · T η_x → T a · η_{T x} = η_x a), by λ_x. Then a u ≅ a · T a · λ_x ≅ a · μ_x · λ_x = 1, and u η_x = T a · λ_x · η_x = 1. So a ⊣ η_x.
- *From an adjoint.* Let a ⊣ η_x with invertible counit. T a ⊣ T η_x, so a · T a ⊣ T η_x · η_x. And a · μ_x ⊣ η_{T x} · η_x. The two right adjoints are equal by naturality of η. So a · T a ≅ a · μ_x by uniqueness of adjoints. The laws of a pseudo-algebra are equations between cells of left adjoints with the same right adjoints, and mates are unique. ∎

### 14.2 Distributive laws (C12)

M is the free 2-category on a monad, as in §6.3.

> **Proposition 31.** An object of Mnd(Mnd(K)) is a map M ⊗ M → K, up to the order of the factors. It consists of two monads s, t on one object x with a cell ℓ : s t ⇒ t s that is compatible with both units and both multiplications. Then t s is a monad, with unit η η and multiplication μ μ · t ℓ s. In a 3-category as target, a map M ⊗ M ⊗ M → K has three such cells and a 3-cell between the two composites r s t ⇒ t s r. In a 2-category this is the Yang–Baxter equation.

*Proof.* Mnd(K) is a function object of ⊗, so the first claim is currying. M ⊗ M has one object, the arrows s and t, their cells, the cell ℓ from s ⊗ t, and the cells of dimension 3 from pairs of a generating arrow and a generating 2-cell. In a 2-category these are the four equations. In M ⊗ M the arrow t s with the given cells satisfies the laws: associativity uses the two equations for μ, and associativity of s and t, and the unit laws use the two for η. So there is a map M → M ⊗ M, and it gives the composite monad for every K. The top cell of s ⊗ t ⊗ r is the last claim. ∎

### 14.3 Monoidal functors and adjoints (E2)

> **Proposition 32.** Let L ⊣ R between monoidal 1-categories. Oplax monoidal structures on L correspond to lax monoidal structures on R. If L is strong, L ⊣ R is an adjunction of lax monoidal functors.

*Proof.* An oplax structure is a pair of cells L ⊗ ⇒ ⊗(L × L) and L 1 ⇒ 1. By Proposition 12, with the adjunctions L × L ⊣ R × R and 1 ⊣ 1, they correspond to cells ⊗(R × R) ⇒ R ⊗ and 1 ⇒ R 1. The laws are equations between pastings of these cells with α, λ, ρ. Mates are compatible with pasting, so the laws correspond. If L is strong, the unit and counit are monoidal, because the structure on R is the mate. ∎ The proof is the same for n-categories with n fixed.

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

*Weak bisimulation* is the last relation X → μY.(…) in which finitely many tau may be dropped on each side. It is a nested structure and allowed, as targets of a last entry are open. That it is an equivalence relation and a congruence for bind is **not written**.

### 15.3 Stream processors (G6)

Let SP(A, B) be the last X with X → μY. ((B × X) ⊔ Fun(A, Y)).

> **Proposition 36.** There is eval : SP(A, B) × Str(A) → Str(B) that writes b for (b, x), and reads one letter for Fun(A, Y).

*Proof.* The state is SP(A, B) × Str(A). One step has to give a letter b and a new state. Unfold the first component to a point of the first structure μY, and use recursion on it, with values in Fun(Str(A), B × SP(A, B) × Str(A)): for (b, x) take s ↦ (b, x, s), and for h take s ↦ h(head s)(tail s). Then use corecursion into Str(B). ∎ That every continuous function is of this form is open, and not expected to follow.

### 15.4 Fixed points (H9)

> **Proposition 37.** Let L be a poset in which every map from a set to L that is a locus of L has a meet, and f : L → L monotone. Then f has a least fixed point. If L is a poset with a least element and joins of sequences x₀ ≤ x₁ ≤ …, and f keeps these, then the join of fⁿ(⊥) is the least fixed point.

*Proof.* Let P be the locus of the x with f x ≤ x, and p its meet. For x in P, f p ≤ f x ≤ x, so f p ≤ p. So f p is in P, and p ≤ f p. The second part is the usual one. ∎ No universe is used: P is one object, and the hypothesis is asked for loci that are given. A frame, a dcpo and a lattice are posets with such data.

### 15.5 Algebraic theories (H7)

Let 𝒯 be a category with finite products and an object x such that every object is merely a power xⁿ, and homs that are sets. A model in a category C with finite products is a functor that keeps them.

> **Proposition 38.** F(n) := Hom_𝒯(xⁿ, –) is the free model in sets on n generators, and n ↦ F(n) makes 𝒯ᵒᵖ the full subcategory of the free models on finite sets. So 𝒯 is determined by its free models.

*Proof.* A representable functor keeps products. Maps of models F(n) → N are N(xⁿ) ≃ N(x)ⁿ by Yoneda. The second claim is that Yoneda is fully faithful. ∎ The correspondence with all finitary monads, as an equivalence of categories, needs a universe.

### 15.6 The reals and basic algebra (G12, H10)

These rows ask for definitions, and the point is that the signatures are allowed.
- *Cauchy reals (G12).* Two carriers: R, and N over ℚ₊ × R × R for closeness. Entries: rat : ℚ → R; lim from the object of all x : ℚ₊ → R with N(δ + ε, x_δ, x_ε) for all δ, ε; the four closure rules of N; N(ε, u, v) for all ε gives u ≡ v; and two elements of N(ε, u, v) are joined. The sources are limits of expressions in R and N, which are open places. So this is a first signature. Its recursion principle is the one in the HoTT book, ch. 11. That R is a complete ordered field is not written here.
- *Groups, rings, modules (H10)* are sets with finitely many operations and equations, and their categories come from Theorem 6 of `literature-rows-written-out.md`. The tensor product of modules over a commutative ring is the first set with a bilinear map from A × B, and Hom(A ⊗ B, C) ≃ Hom(A, Hom(B, C)) is (lift). Kernels are limits and quotients are effective. So "exact" can be stated and tested on elements, merely.

## 16. Open items

| Item | Owner |
|---|---|
| A reading of §§1 to 9 | done (`reviews/sketched-rows-check-2026-12-23.md`) |
| J-1 of that reading, weights on a 2-category | done: Theorem 13a in §6.2, read (`reviews/sketched-rows-check-2-2026-12-23.md`) |
| A reading of Lemma 13b in §6.2, and of the invertibility of Ω in Theorem 23, both by the reader | "List wanted results from the literature" |
| A reading of §§13 to 15. The places to press: Proposition 28; Proposition 30 | "Check kernel derivations and decidability" |
| The next rows, in the order of `wanted-results-literature-compared.md` §0.3 | "List wanted results from the literature" |
