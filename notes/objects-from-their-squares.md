# Objects from their squares

*2026-12-23, ledger S125 item H, row D34. Thread "Check the strict inner interchange proof", at the coordinator's request. Argument level, by hand, **read** (`reviews/objects-from-their-squares-check-2026-12-23.md`: holds, with R-1 to R-3 written in). It uses Theorems C and D of [`segal-families-by-modules.md`](segal-families-by-modules.md) and the evaluation family of [`directed-classifier.md`](directed-classifier.md). No new rule. f ; g is f first, I is ⟦D¹⟧.*

## 0. Outcome

A chain of lax squares in C is a cell of C/[n], the object with entries (W, [n] ▸ C). *(Corrected: the first version had [n]\C, with W after the chain. The nerve N(C)_n = [[n], C] of the module note has W first, and its homs are those of C. With W after the chain the homs have their arrows reversed, so everything below would be about C with its 2-cells reversed: O-2 of `reviews/mates-with-modifications-and-span-fibres-check-2026-12-23.md`. The proofs do not depend on the side.)*

> **Theorem 1.** Let C and D be any objects. The maps C/[–] → D/[–] over Δ that preserve cartesian arrows are the maps C → D, by restriction to n = 0.

> **Theorem 2.** Let X be a Segal family of ω-categories over Δ such that X₀ = V is an (∞,1)-category and every arrow of V has a companion (§2). Then there are an object L_X and a map j : V → L_X with X ≃ Q_V(L_X), where
> Q_V(C)_n := C/[n] ×_{C^{n+1}} V^{n+1}, for a map V → C.
> Every object of L_X is merely some j(v).

> **Theorem 3.** X ↦ (V → L_X) and (V → C) ↦ Q_V(C) are inverse to each other, between the Segal families of Theorem 2 and the maps V → C that merely hit every object, with V an (∞,1)-category. Maps X → X′ over Δ are the same as squares from V → L_X to V′ → L_{X′}.

"Inverse" is meant for families over groupoids: no object of all Segal families is formed. Consequences (§5):
- **The squares functor is fully faithful:** for 2-categories, and in a form for all ω-categories.
- **Its image** is the double categories in which every vertical arrow has a companion and every horizontal arrow is the companion of exactly one vertical arrow.
- **Its universal property:** maps from the squares of C to a double category Y are the maps from C, placed vertically, whose arrows go to arrows with a companion.
- **The nerve is fully faithful** (V a groupoid). So L_X is the Gray-weighted coend of X, which was open at the end of §4 of the module note.

*Literature.* Loubaton and Ruit, *On the squares functor and the Gaitsgory–Rozenblyum conjectures*, [arXiv:2507.07807](https://arxiv.org/abs/2507.07807): the universal property is their Corollary 3.11 and Theorem 3.14, and companions are their Definition 3.6. Full faithfulness and the image are cited there from earlier papers. I read these statements in an extract of the paper and not in the paper itself. The proofs here are not theirs.

## 1. Theorem 1

Write M(C)_n := C/[n], so M(C)₀ = C. Every Φ : C → D gives M(Φ), and M(Φ)₀ = Φ. Let S : M(C) → M(D) be a map over Δ that preserves cartesian arrows, with a groupoid of parameters if wanted, and Φ := S₀. The claim is S ≡ M(Φ).

**1. A square between S and Φ.** The map max : [n] ⊗ [n] → [n], through [n] × [n], is natural in [n], since monotone maps preserve maxima. Precomposition gives a functor
M(C)_n → M(C)_n/[n], σ ↦ (i ↦ σ(max(i, –))).
Compose with S_n/[n]. The result is a functor σ ↦ τ_σ from M(C)_n to the object of maps [n] ⊗ [n] → D, natural over Δ. As S commutes with restriction:
- the row i = 0 of τ_σ is S(σ);
- the column j is Φσ(max(–, j)), so the column j = 0 is Φσ.

**2. What τ_σ inverts.** Look at i ≤ i + 1 and j ≤ j + 1.
- If i + 1 ≤ j, the path i ↦ σ(max(i, –)) on [j, j + 1] is constant. S preserves constant paths, so the square is constant in i.
- If j + 1 ≤ i, each σ(max(i, –)) is degenerate on [j, j + 1]. S preserves degenerate elements, so the square is constant in j.
- For i = j the edges into (i + 1, i + 1) are inverted, by the columns and the rows just named.

[n] ⊗ [n] is glued from these squares. Inverting what is listed collapses all but the n squares on the diagonal, and each of those becomes a 2-cell. So what is left is Λ_n, the chain of n two-cells
s_i ⇒ φ_i : i → i + 1.
It is a 2-category whose homs are posets, and [n] ⊗ [n] → Λ_n is natural in n. So are the two maps s, φ : [n] → Λ_n, as maps between such objects are determined by their values, and the naturality is a property. *(The row i = 0 alone is not natural, since θ(0) need not be 0. In Λ_n it is.)*

So S and M(Φ) are the two restrictions, along s and φ, of one map U : M(C) → D/Λ_– over Δ, σ ↦ (β_σ : S(σ) ⇒ Φσ, the identity at the vertices).

**3. β is invertible.** Invertibility is asked for each of the n two-cells, so n = 1 is enough. Let f : x → y in C. Use min in place of max. The square S(f(min(i, –))) has row 0 and column 0 constant, column 1 equal to Φf and row 1 equal to S(f). So it is a cell β′ : Φf ⇒ S(f), where for max it was β : S(f) ⇒ Φf.
- *In the direction i.* The path 1_x → f → 1_y in M(C)₁, first min and then max, composes to i ↦ 1_{f(i)}, a path of degenerate elements. S₁ is a functor, so β′ · β ≡ 1.
- *In the direction j.* The path in M(C)₂ from (1_x, f) to (f, 1_y) has min and max as its faces, and its long face is the constant path at f. S is a map over Δ, so β · β′ ≡ 1.

**4.** So U lands in the locus where the β are invertible. That locus is D/[–], and both restrictions to it are the identity. Hence S ≡ M(Φ). ∎

*What is used:* first and last structures, the family [n] ⊗ [n] over Δ (`fibrewise-tensor.md` §3), and Inv. Neither Theorem A nor Theorem C is used, and C and D are arbitrary.

*Why Theorem 1 is not yet the squares functor.* The squares functor to double (∞,1)-categories keeps the arrows of C as X₀, but not its 2-cells. So it is Q_V(C) with V the underlying (∞,1)-category of C, and S does not act on M(C)_n/[n]. The 2-cells of C have to be recovered from the squares. §§2 to 4 do that.

## 2. Companions

Let X be a Segal family with X₀ = V an (∞,1)-category. The X_n may be ω-categories. Arrows of V are called vertical, objects of X₁ horizontal arrows, and arrows of X₁ squares: f → f′ over (v, w) has v : x → x′ and w : y → y′. X₁(x, y) is the fibre of X₁ over (x, y).

A **companion** of v : x → y is v_* in X₁(x, y) with squares
- λ : 1_x → v_* over (1_x, v), and ρ : v_* → 1_y over (v, 1_y),
- λ ; ρ ≡ 1_v (the degenerate square at v), and λ ∗ ρ ≡ 1_{v_*}, where ∗ is the composition along X.

> **Lemma 4.** Pasting with λ and ρ is an equivalence between squares f → f′ over (v, w) and cells f ∗ w_* → v_* ∗ f′ in X₁(x, y′). So companions are unique, and having one is a property.

*Proof.* A square α goes to λ_v ∗ α ∗ ρ_w, which is a square from 1 ∗ f ∗ w_* to v_* ∗ f′ ∗ 1 over identities. A cell κ goes back to (1_f ∗ λ_w) ; κ ; (ρ_v ∗ 1_{f′}). The two laws and interchange in X₂ and X₃ give the two composites. All of this is done with a parameter, so it is an equivalence of homs of every dimension. For uniqueness take f = 1_x, v = 1_x and w = v: squares 1_x → g over (1_x, v) are the cells v_* → g, which is Yoneda for v_*. ∎

*Example.* In Q_V(C) the companion of v is its image in C, with the two squares that have an identity on two adjacent sides.

## 3. Theorem 2

Take the modules D^x of the module note: D^x_n = {τ ∈ X_{n+1} : τ_{n+1} = x}, over ∫X. Its §§1 and 2 and Lemma Y do not use that X₀ is a groupoid: M(x, y) ≃ X₁(x, y), where the fibres are taken over points of V.

**1. D is a family over V.** Let ∫D → V be the last vertex.
- For τ in D^x and v : x → y there is the arrow τ ≡ τ ∗ 1_x → τ ∗ v_*, which is 1_τ ∗ λ_v, composed at the last edge. It lies over the identity of the image of τ in ∫X and over v.
- It is cocartesian: by the Segal condition this is a statement on X₁, that squares f → f′ over (u, v ; w) are the squares f ∗ v_* → f′ over (u, w). That is Lemma 4.
- V is an (∞,1)-category, so lifts of arrows are all that is asked.
- Restriction along θ ⋆ [0] keeps the last edge, so the lifts are compatible with Δ, and the transport preserves arrows cartesian over Δ.

**2. The object.** Let B be made as in §3 of the module note from the ∫D^x, for x in Core(V), and F_* = ∫X. By 1 and Theorem 2 of `directed-classifier.md` the family ∫D → V with its map to ∫X is a map V → L = Fun(I, B) ×_B {j(*)}, and it lands in L_X := L_S. This is j. On homs it is v ↦ v_*.

**3. Mixed chains.** Let q ≥ 0 and let c be a chain in Q_V(L_X)_q, that is, x₀ → … → x_q in L_X with vertices in V. For p, q ≥ 0 let C(p, q) be the object of the pairs (c, τ ∈ D^{c₀}_p). Put C(p, −1) := X_p and C(−1, q) := Q_V(L_X)_q.
- *In q.* The pairs (c, τ) are the lax chains [q] → El of transports whose image in B is c. By the lifting property of El → B, which holds for 2-cells and higher cells of B too, such a chain is its image and its first point. ("Of transports" is asked for every cell of the parameter: the maps W ⊗ [q] → El that are transports along [q]. So the mixed cells of El are the transported ones, which is an Inv condition. R-1 of the reading.) In this form restriction in q is restriction of chains. On arrows: let c → c′ be an arrow with u₀, u₁ at the first two vertices. Then a cell τ ∗ u₀_* → τ′ goes to τ ∗ c₀₁ ∗ u₁_* → τ ∗ u₀_* ∗ c′₀₁ → τ′ ∗ c′₀₁, by the 2-cell of the square.
- *In p.* All families are cartesian over Δ₊ and all maps preserve that.

So C is a cartesian family over Δ/[1], and Ĉ, its total object over Δ, is a Segal family with Ĉ₀ = V ⊔ V.

**4. Prisms.** As in the module note, T_k is the object of maps Δ[k] × Δ[1] → Ĉ over Δ[1] whose edges {i} × [1] are 1_x ∈ C(0, 0). Here x ↦ 1_x is the functor V → X₁ of degenerate squares, so x may move along V. Restriction gives X ← T → Q_V(L_X), and all three are Segal with V at k = 0. For k = 1 a point of T is (f, F, d) with two triangles:
- the triangle in C(1, 0) is an element of X₂ whose last edge is degenerate. Such elements are X₁, so T₁ is the pullback of X₁ and Q_V(L_X)₁ over the diagonal d;
- the triangle in C(0, 1) is F with its value on 1_x. So the map to d is ev : Q_V(L_X)₁ → X₁, F ↦ F(1_x).

The projection T₁ → Q_V(L_X)₁ is invertible, since d ≡ f. The other is invertible iff ev is. ev is over V × V. On the fibres it is Lemma Y. An arrow F → F′ over (v, w) is a cell F ; j(w) → j(v) ; F′ in L_X, which is a cell f ∗ w_* → v_* ∗ f′, and that is a square f → f′ by Lemma 4. So ev is an equivalence on objects and on homs. ∎

*For V a groupoid* this is Theorem D.

## 4. Theorem 3

**1. L of Q_V(E) is E.** Let j : V → E merely hit every object, and X := Q_V(E). It has companions (§2). Let P → E have over e the chains x₀ → … → x_n → e with the x_i in V. It is a family over E by composition at the end, with a map to ∫X, and P over j(v) is ∫D^v. So it gives a map Y : E → L, and Y lands in L_X. On homs it is E(jx, jy) → M(x, y), g ↦ (– ; g), whose value at 1_x is g. By Lemma Y it is an equivalence. So Y is fully faithful and hits every object, and it is an equivalence under V.

**2. From a map S to a functor.** Let S : X → X′ be a map over Δ, for X and X′ as in Theorem 2, and S₀ : V → V′. It sends companions to companions, since these are given by squares and equations. Put
Z(p, q) := X_p ×_{X′_p} X′_{p+1+q}, Z(p, −1) := X_p, Z(−1, q) := X′_q.
This is the pullback along S of the family (p, q) ↦ X′_{p+1+q} over Δ/[1], so *no coherence has to be written*. Its total object over Δ is a Segal family with Z₀ = V ⊔ V′. It has companions, since X and X′ do and there are no vertical arrows between V and V′. Let L_Z be its object.
- By 1, applied to the full sub-objects on V and on V′, these are L_X and L_{X′}.
- For v in V, the degenerate edge at S₀v is an arrow e_v : v → S₀v of L_Z. Composition with it, L_Z(S₀v, y) → L_Z(v, y), is the identity of X′₁(S₀v, y), for y in V′.
- So every object has a universal arrow to L_{X′}, and L_{X′} ⊂ L_Z has a left adjoint r (adjoints from universal arrows, `wanted-rows-derivations.md`). It is the identity on L_{X′}.

Let Φ_S be r restricted to L_X.

**3. S is Q(Φ_S).** For σ in X_p take the element (σ, S(σ) ∘ m) of Z(p, p), where m : [p] ⋆ [p] → [p] is the identity on both parts. It is functorial in σ and natural in p, as m is. By Theorem 2 it is a chain [p] ⋆ [p] → L_Z, with σ on the first part, S(σ) on the second, and e at the edges i → i. Apply r. This gives a chain in L_{X′} with Φ_S(σ) on the first part and S(σ) on the second. Its edges i → i are r(e), which are invertible. Restrict it to [1] × [p] → [p] ⋆ [p], (0, i) ↦ i in the first part, (1, i) ↦ i in the second. The result is an isomorphism Φ_S(σ) ≅ S(σ), functorial in σ and natural in p. At p = 0 it is the square Φ_S ∘ j ≡ j′ ∘ S₀.

**4. The functor of Q(Φ) is Φ.** Let Φ : E → E′ and S₀ : V → V′ with a square, and S := Q(Φ). By `directed-classifier.md`, for the two fibres E and E′, Φ is an arrow of the classifier, and so there is a fibration E_Φ → I with the fibres E, E′ and the transport Φ. Transport to the end is a map E_Φ → E′. With it, chains in E_Φ with p + 1 vertices in V and q + 1 in V′ are the elements of Z(p, q): a chain σ in E and a chain in E′ that begins with Φσ. This is a map Q_{V ⊔ V′}(E_Φ) → Z of Segal families over Δ, an equivalence at n = 0 and at n = 1, so it is an equivalence. By 1, L_Z ≃ E_Φ. There r is the transport, whose restriction to E is Φ.

Steps 3 and 4 hold with a groupoid of parameters. So S ↦ (Φ_S, S₀) and Φ ↦ Q(Φ) are inverse to each other. ∎

## 5. The squares functor

For a 2-category C (`grpd_3`) let C₁ → C be its underlying (∞,1)-category, and **Sq(C)** := Q_{C₁}(C). Its elements are the maps [m] ⊗ [n] → C: for fixed n the chains of m arrows in Sq(C)_n. By Theorem B of `objects-from-homs.md`, done over Δ with `localisation-of-families.md`, a family of complete Segal families of groupoids over Δ is the same as a family of (∞,1)-categories over Δ. So the bisimplicial form and the form Sq(C) carry the same data.

> **Corollary 5 (full faithfulness).** For C and D 2-categories, maps Sq(C) → Sq(D) are the functors C → D.

*Proof.* By Theorem 3 they are the functors C → D with a lift C₁ → D₁. The lift exists and is unique, as C₁ is an (∞,1)-category. ∎

For an ω-category C the same holds with the object Sq(C) := Q_{C₁}(C), whose homs keep the higher cells.

> **Corollary 6 (image).** Let X be a Segal family of (∞,1)-categories over Δ. X is Sq(C) for a 2-category C iff every vertical arrow has a companion and v ↦ v_* is an equivalence from V(x, y) to the core of X₁(x, y), for all x, y in V. Then C is L_X.

*Proof.* By Theorem 2, X ≃ Q_V(L_X). The homs of L_X are the X₁(x, y), so it is a 2-category. V → (L_X)₁ merely hits every object and is given on homs by v ↦ v_*. So the condition says that it is fully faithful, and then it is an equivalence. ∎

> **Corollary 7 (universal property).** Let C be a 2-category and Y a Segal family of (∞,1)-categories over Δ, in its bisimplicial form.
> 1. *Vertical.* Maps Sq(C) → Y are the maps from C, placed vertically, to Y whose arrows go to vertical arrows with a companion.
> 2. *Horizontal.* If v ↦ v_* is monic on the arrows of Y with a companion (Y is locally complete), maps Sq(C) → Y are the maps from the nerve N(C) to Y whose arrows go to companions.

*Proof.* S sends vertical arrows of Sq(C) to arrows with a companion. These contain the identities and are closed under composition. Let V′ ⊂ V_Y have them as its arrows, by (img), and Y^c be Y with the vertices restricted to V′. S factors through Y^c, uniquely. By Theorem 2, Y^c ≃ Q_{V′}(L) with L := L_{Y^c}. By Theorem 3, maps Sq(C) → Y^c are the squares from C₁ → C to V′ → L.
1. A map from C placed vertically is a map of the 2-cells of C to the squares of Y^c with degenerate horizontal sides. By Lemma 4 the squares with left side v and right side v′ are the cells v′_* → v_* of L. So a 2-cell v ⇒ v′ of C is placed as the square with left side v′ and right side v (R-2 of the reading). Now exchange the two directions of the bisimplicial forms (R-3). C placed vertically becomes N(C), with vertices in Core(C). A map from it to Y^c lands in the part with degenerate horizontal arrows. That part is a Segal family with vertices Core(V′) and homs V′(x, y), with the cells of L between the v_*. So it is the nerve of an object P, with a map P → L that is fully faithful on 2-cells. By Corollary 8 below, whose proof does not use this one, such maps are the functors C → P, that is, the functors C → L with a lift C₁ → V′. That is the same square.
2. A map N(C) → Y is a map to Q_{Core(V_Y)}(L_Y°), where L_Y° is the object of Y with its vertices restricted to the core. By Theorem 3 it is a functor C → L_Y°. Its arrows go to companions iff C₁ → L_Y° factors through V′, and the factorisation is unique as V′ is monic on homs over L_Y°. That is the same square again. ∎

> **Corollary 8 (the nerve).** For X with X₀ a groupoid and any object E, maps X → N(E) over Δ, for N(E) := Q_{Core(E)}(E), are the functors L_X → E.

*Proof.* Theorem 3, with the lift X₀ → Core(E) unique. ∎ So L_X is the coend of X_n ⊗ [n], as N is the right adjoint of that coend (`objects-from-homs.md` §4.2). This answers the question left at the end of §4 of the module note.

## 6. Standard 14

No rule is added or asked for. Theorem 1 uses first and last structures over Δ. Theorems 2 and 3 use what Theorem C uses.

## 7. To be read

1. §1 step 2: that Λ_n is what is left of [n] ⊗ [n], and that s and φ are natural there. §1 step 3, the two composites.
2. Lemma 4, and §3 step 1 (the family over V).
3. §3 step 3: the family C(p, q) when the vertices move along V.
4. §4 step 2 (Z and the reflection) and step 3 (the chain [p] ⋆ [p] → L_Z).
5. §5, Corollary 7 part 1, which is the shortest proof here and is given through the bisimplicial form.
