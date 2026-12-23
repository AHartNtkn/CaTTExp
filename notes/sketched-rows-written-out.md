# Sketched rows of the literature list, written out

*2026-12-23, ledger S125. "List wanted results from the literature", at the coordinator's request. By hand, argument level. **§§1 to 9 (Propositions and Theorems 1 to 17) are read** (`reviews/sketched-rows-check-2026-12-23.md`): they hold, with the points R-1, C-1, M-1 and M-2 there written in. Anything later is unread. The rows are those that `wanted-results-literature-compared.md` §0.2 counts as sketched, taken in the order of its §0.3. First batch, §§1–5: A9, A11, A12, A15, B12, B13, B17, B20, B22, E8, F4. Second batch, §§6–9: C1, C11, C14, E1, G4, H1.*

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

## 10. Open items

| Item | Owner |
|---|---|
| A reading of §§1 to 9 | done (`reviews/sketched-rows-check-2026-12-23.md`) |
| J-1: Proposition 13 for a 2-category J, and so for weights on a 2-category. The cone data then also have an equation c_u = c_{u′} · D(θ)c_t for each 2-cell θ : u ⇒ u′, one more equifier | "List wanted results from the literature" |
| The next rows, in the order of `wanted-results-literature-compared.md` §0.3 | "List wanted results from the literature" |
