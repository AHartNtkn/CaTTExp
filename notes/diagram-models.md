# Diagram models: a full proof of H2(b)

*2026-12-28, ledger E11. Thread "Prove the kernel sound in Rocq". By hand, argument level, **read, holds** (`reviews/diagram-models-independent-reading-2026-12-28.md`; its D-1 to D-4 are written in). It replaces the sketch of H2(b) in `theorem-r-proof.md` §0 and Lemma 2.1 there. It writes out, and extends, Lemmas A and B of `reviews/kernel-soundness-48-check-2026-12-22.md`. The published statements that are used were opened and are listed in §8. This note is about maps with one input and cells on one side; `multimap-presentation.md` extends it to lists of inputs and cells in every gap.*

## 0. Outcome

**H2(b) holds.** For an ordinary category J, the model 𝒱^{(J)} of J-diagrams with strong naturality is the exponential of 𝒱 by J in the ∞-category of oriented categories. It has a strict presentation: if Y is a fibrant object that presents 𝒱, then the presheaf exponential Y^{NJ} is fibrant and presents 𝒱^{(J)}. So functoriality in J and the product law hold strictly, by definition, and no rectification is needed.

**One correction comes first (§1).** 𝓜_or was defined by a theorem of Gepner and Heine about enriched categories that need not be univalent: two objects joined by an invertible arrow need not be joined by a path. H2(a) said that its fibrant objects are complete. With the definition as it stood that is false, and H6a (𝔼 ≃ pt) and Lemma 2.3 as it is used are false with it. The repair is to localise further. The two facts that Theorem L needs, (H1) and (H2) of `models-comparison-extensions.md` §B.3, still hold.

| Statement | Where |
|---|---|
| 𝓜_or, corrected; Theorem L still applies | §1 |
| − × NX preserves local equivalences, for every simplicial set X | Theorem 3 |
| 𝔼 is a point: Y → Y^{N𝔼} is an equivalence | Theorem 4 |
| **H2(b)**: 𝒱^{(J)}, functorial in J, with the product law | Theorem 5 |
| The strict Reedy fibrant diagram on □ (Lemma 2.1 of `theorem-r-proof.md`) | Theorem 6 |
| Homs of 𝒱^{(J)} are ends | Theorem 7 |
| Limits, colimits, ⊗ and residuals in 𝒱^{(J)} (part of H3) | §6 |
| What of H3 is not covered | §7 |

## 1. The model category, corrected

**The site.** W_Θ is the closure of Θ under finite Gray products: gaunt strict ω-categories, with unit ∗. An object of Θ^or is a wedge θ = S(w₁) ∨ … ∨ S(w_k) with wᵢ in W_Θ and k ≥ 0. It is a strict oriented category with objects 0, …, k and homs
```
θ(a, b) = w_{a+1} ⊗ … ⊗ w_b   for a ≤ b      (∗ for a = b),          θ(a, b) = ∅   for a > b,
```
and composition is the canonical isomorphism θ(a, b) ⊗ θ(b, c) ≅ θ(a, c). Θ^or is a 1-category, and it is full in oriented categories. Every wᵢ is nonempty, so a functor θ → θ′ is monotone on objects. This gives a functor
```
p : Θ^or → Δ,   θ ↦ [k],        with a right adjoint  j : [n] ↦ S(∗)^{∨n},
```
since a functor θ → S(∗)^{∨n} is just a monotone map [k] → [n].

**Notation.** P is the category of simplicial presheaves on Θ^or, with the injective model structure. For a simplicial set or simplicial space X put NX := p\*X. For a category J, NJ is p\* of its nerve, so NJ(θ) is the set of functors [k] → J. As p\* = j_!, we have NΔ[n] = y(j[n]), and p\* is left adjoint to restriction along j. For Z in P write UZ := j\*Z, the *underlying simplicial space*, with (UZ)_n = Z(S(∗)^{∨n}).

For a simplicial presheaf A on W_Θ let S(A) in P be
```
S(A)(θ)  :=  {0} ⊔ {1} ⊔ ⨆_{i = 1..k} A(wᵢ)            (constant maps, and maps [k] → [1] that jump at i).
```
It is functorial in A, and it is a presheaf because S(yw) = y S(w): a functor θ → S(w) that jumps at i is determined by a map wᵢ → w. S preserves monomorphisms and levelwise equivalences, and it preserves homotopy colimits as a functor to objects under {0} ⊔ {1}. For a presheaf Z and points a, b of Z(∗), let Z(a, b) be the presheaf on W_Θ of maps S(w) → Z with ends a, b.

**Definition.** Let F be a small set of maps of presheaves on W_Θ such that the F-local presheaves are the nerves of univalent (∞,ω)-categories. **𝓜_or is the left Bousfield localisation of P at the following maps.**
- *(Segal)* y S(w₁) ∪_∗ … ∪_∗ y S(w_k) → y θ, for each θ;
- *(hom)* S(f), for f in F;
- *(univalence)* N𝔼 → ∗, where 𝔼 is the category with two objects and one map between any two.

> **Proposition 1.** 𝓜_or is combinatorial, left proper and simplicial, and its cofibrations are the monomorphisms. It presents the ∞-category **Or** of univalent categories enriched in univalent (∞,ω)-categories with the lax Gray tensor.

*Proof.* The first sentence is HTT Prop. A.3.7.3. A presheaf Z is local for (hom) iff every Z(a, b) is F-local, since Map(S(A), Z) is the sum over (a, b) of Map(A, Z(a, b)).
1. Let 𝒲 be the ∞-category of univalent (∞,ω)-categories. It is a localisation of the flagged ones that is compatible with the Gray tensor (Campion, Cor. 3.15). So it is presentably monoidal. The objects of W_Θ are gaunt, so they lie in 𝒲, and they are dense in it since they are dense in the larger category.
2. By Gepner–Heine Thm 2.4.8 for W_Θ ⊂ 𝒲, the presheaves local for (Segal) and (hom) are the nerves of 𝒲-enriched categories. In that theorem enriched categories need not be univalent (their §2.1).
3. For such a Z, Map(N𝔼, Z) = Map(N_Δ𝔼, UZ), and UZ is the Segal space of the underlying category. An enriched category is univalent iff its underlying category is, and that is locality for 𝔼 → ∗ (Gepner–Haugseng, Def. 5.2.2 and §5.4; Rezk §6). ∎

**Input (G) of `models-comparison-extensions.md` §B.3 is not needed.** (G) says that the Gray tensors of Campion and of Gepner–Heine are the same. Here ⊗ is Campion's throughout, on flagged (∞,ω)-categories and on their Rezk completion, and the two places that seemed to need the other one do not:
- *Thm 2.4.8* of Gepner–Heine holds for every presentably monoidal 𝒲 with a small dense full monoidal subcategory. Take 𝒲 with Campion's tensor, and W_Θ, which is closed under it: on these shapes it is the strict one (Campion, Cor. 3.5).
- *Θ^or is a 1-category.* A map from S(w) to θ is a pair of objects a, b with a map w → θ(a, b), and maps between strict gaunt shapes form a set, since the nerve of strict ω-categories is fully faithful. The rest is the wedge formula.

*The orientations agree as well* (looked up 2026-12-28). In Gepner–Heine, Rem. 3.2.3, for α : f → f′ in Mor(X, Y) and β : g → g′ in Mor(Y, Z) the square of α ⊠ β goes from (f, then β) ; (α, then g′) to (α, then g) ; (f′, then β). This is the interchanger of `conventions.md` §4, with composition Mor(X, Y) ⊠ Mor(Y, Z) → Mor(X, Z) in execution order as there. In the version read (v2 of June 2026) "oriented" means *right* enriched, Def. 3.2.1.

**Theorems 3 to 7 hold for any small set F.**

**The model D.** 𝒲 is the ∞-category of univalent (inductive) (∞,ω)-categories throughout. The coinductively complete categories D are an object of the same Or: their homs lie in 𝒲 by the inclusion, which is lax monoidal, since D's tensor is the reflection of C's. So one 𝓜_or serves both models.

**Why the third class is needed.** Without it N𝔼 is local and is not equivalent to a point. Then the presentation has two objects that are joined by an invertible arrow and by no path, Y → Y^{N𝔼} is not an equivalence, and a path in Map(R, Y) is more than an equivalence of tuples.

> **Proposition 2 (Theorem L still applies).** For every θ in Θ^or, yθ is a discrete fibrant object of 𝓜_or, and for every pasting context Γ the spine inclusion Sp Γ → yΓ is a weak equivalence.

*Proof.* yθ is discrete since Θ^or is a 1-category. It is local for (Segal) and (hom), because it is the nerve of θ, whose homs are gaunt and so lie in 𝒲. It is local for (univalence): a functor from 𝔼 to the underlying category of θ is constant, since θ(a, b) is empty for a > b and θ(a, a) = ∗. The spine inclusions were weak equivalences before the last localisation or by F-locality of homs, and they remain so. The proof in §B.3 of the note uses nothing else about 𝓜_or. ∎

## 2. Pieces over a wedge

Fix θ with k = p(θ). For a simplicial set X with a map to Δ[k] put
```
X_θ  :=  yθ ×_{NΔ[k]} NX.
```

**Lemma 2.1.** (a) X ↦ X_θ preserves colimits and monomorphisms. (b) For α : Δ[m] → Δ[k], X_θ is y(α\*θ), where α\*θ is the wedge with objects 0, …, m and homs α\*θ(i, j) = θ(αi, αj) for i ≤ j. (c) (X × X′)_θ = X_θ × NX′ for a simplicial set X′, with X × X′ over Δ[k] through X. In particular (Δ[k] × X′)_θ = yθ × NX′.

*Proof.* (a) p\* preserves colimits, and colimits in presheaves are stable under pullback. (b) α\*θ is a wedge: its homs between neighbours are θ(αi, α(i+1)), which are Gray products of the wᵢ, or ∗ if αi = α(i+1), and the other homs are their products. A map θ′ → α\*θ is a monotone map β : [k′] → [m] with maps θ′(a, b) → θ(αβa, αβb) that respect composition. That is a map θ′ → θ over a factorisation of p of it through α. (c) is clear. ∎

*(In other words, p is the cartesian fibration that encodes the monoidal category W_Θ.)*

**Lemma 2.2.** If u : X → X′ is an inner anodyne map over Δ[k], then u_θ is a local equivalence.

*Proof.* Let 𝒜 be the class of monomorphisms u of simplicial sets such that for every map from the target to Δ[k], u_θ is a local equivalence. By Lemma 2.1 (a), and because trivial cofibrations of 𝓜_or are closed under these operations, 𝒜 is closed under pushouts, transfinite compositions and retracts. If u and vu are in 𝒜 then so is v, by two out of three. For the spine inclusion Sp[m] → Δ[m] and α : Δ[m] → Δ[k], u_θ is the Segal map of α\*θ. So 𝒜 contains the spine inclusions. By Joyal–Tierney, Lemma 3.5, it contains the inner anodyne maps. ∎

## 3. Products with an ordinary category

> **Theorem 3.** For every simplicial set X, the functor − × NX : P → P preserves local equivalences. So for a monomorphism K → X of simplicial sets and a (trivial) cofibration A → B of 𝓜_or, the map (A × NX) ∪_{A × NK} (B × NK) → B × NX is a (trivial) cofibration. For a fibration Y → Z of 𝓜_or, the map Y^{NX} → Y^{NK} ×_{Z^{NK}} Z^{NX} is a fibration, and it is a trivial one if Y → Z is.

*Proof.* The functor − × NX preserves levelwise equivalences and homotopy colimits. The maps g for which g × NX is a local equivalence therefore form a class closed under two out of three and homotopy colimits, which contains the levelwise equivalences. The local equivalences are the smallest such class that contains the three generating kinds (HTT 5.5.4.15). So it is enough to treat these.

*(Segal).* Let k = p(θ). The Segal map times NX is u_θ for u : Sp[k] × X → Δ[k] × X, by Lemma 2.1 (c). The product of an inner anodyne map with any simplicial set is inner anodyne (HTT 2.3.2.4), and Sp[k] → Δ[k] is inner anodyne. So Lemma 2.2 applies.

*(hom).* Let f : A → B be a local equivalence of presheaves on W_Θ. For a simplicial set T over Δ[1] put T_{S(A)} := S(A) ×_{NΔ[1]} NT. This preserves colimits in T and monomorphisms, and S(A) × NX = (Δ[1] × X)_{S(A)}. As a simplicial set is the homotopy colimit of its simplices, it is enough that T_{S(A)} → T_{S(B)} is a local equivalence for T = Δ[m] with a map α to Δ[1].
- *α is constant.* Then T_{S(A)} = NΔ[m] for every A.
- *α jumps between i − 1 and i.* There is a natural map
  ```
  s_A :  NΔ[i − 1] ∪_∗ S(A) ∪_∗ NΔ[m − i]  →  T_{S(A)},
  ```
  where Δ[i − 1] and Δ[m − i] are the parts over 0 and 1 and S(A) lies over the edge (i − 1, i). It is a local equivalence. For A = yw this is Lemma 2.2: T_{S(w)} = y(S(∗)^{∨(i−1)} ∨ S(w) ∨ S(∗)^{∨(m−i)}), and source and target both receive its spine. For A = ∅ both sides are NΔ[i − 1] ⊔ NΔ[m − i]. A general A is the homotopy colimit of representables. Both sides send this to the homotopy colimit under their value at ∅. The source of s_A is a homotopy pushout along points, which are monomorphisms, so S(A) → S(B) gives a local equivalence of sources. By two out of three, T_{S(A)} → T_{S(B)} is one.

*(univalence).* N𝔼 × NX → NX is p\* of 𝔼 × X → X. The functor p\* sends equivalences of complete Segal spaces, that is the maps that every complete Segal space sees as equivalences, to local equivalences: its right adjoint U = j\* sends a local Z to a complete Segal space, since j\*Z has the Segal condition by the (Segal) maps for wedges of S(∗), and is complete by (univalence). And 𝔼 × X → X is such an equivalence, because Rezk's model structure is compatible with products (Rezk Thm 7.2).

*The consequences.* The cofibration is clear, since cofibrations are the monomorphisms. If A → B is trivial, then A × NX → B × NX and A × NK → B × NK are trivial cofibrations. So the pushout A × NX → (A × NX) ∪ (B × NK) is one, and two out of three gives the claim. The statement about fibrations is the adjoint one. ∎

*Simplicial spaces.* A simplicial space is the homotopy colimit of its rows, which are simplicial sets. So the first statement holds for a simplicial space X as well.

*What is not claimed:* that 𝓜_or is cartesian closed. For a general B in P the product with B need not preserve local equivalences, because the Gray tensor is not the product. Ordinary categories work because their homs are sets, and S ⊗ w = S × w for a set S.

## 4. The interval 𝔼

> **Theorem 4.** For every B in P, B × N𝔼 → B is a local equivalence. So for fibrant Y the map Y → Y^{N𝔼} and both evaluations Y^{N𝔼} → Y are equivalences.

*Proof.* Both sides preserve homotopy colimits in B, so let B = yθ. By Theorem 3 applied to the Segal map of θ, it is enough to take B = S(w), or B = ∗. The case ∗ is a generating map. Let B = S(w), let Y be fibrant, and consider the simplicial space T with T_n := Map(S(w) × NΔ[n], Y).

1. *T is a Segal space.* S(w) × NSp[n] → S(w) × NΔ[n] is u_{S(w)} for the inner anodyne map Δ[1] × Sp[n] → Δ[1] × Δ[n].
2. *T₁.* Δ[1] × Δ[1] is two triangles glued along the diagonal. By Lemma 2.2, S(w) × NΔ[1] is, up to local equivalence, S(w) ∨ S(∗) and S(∗) ∨ S(w) glued along S(w). So a point of T₁ is a *square*: points a, b, a′, b′ of Y, arrows u : a → a′ and v : b → b′, maps f : w → Y(a, b) and f′ : w → Y(a′, b′), and a path v ∘ f ≃ f′ ∘ u in Map(w, Y(a, b′)).
3. *The part of T₁ where u and v are invertible is T₀.* Let E be this union of components. The map E → {(f, u, v) : u, v invertible} is an equivalence: over (f, u, v) the choice of f′ with its path is contractible, because composition with u is an equivalence. By univalence of UY the space of (f, u, v) is equivalent to that of f, by u = 1 and v = 1. So the degeneracy T₀ → T₁ is an equivalence onto E.
4. *Homotopy equivalences of T lie in E,* because restriction to the ends of S(w) is a map of Segal spaces T → UY × UY. Those of the form 1_f are homotopy equivalences, and a component of T₁ consists of homotopy equivalences if one point does. By step 3 every component of E contains such a point. So T_{hoequiv} = E ≃ T₀.
5. By Rezk Thm 6.2, Map(N_Δ𝔼, T) ≃ T_{hoequiv}. The left side is Map(S(w) × N𝔼, Y), since both send homotopy colimits of simplicial spaces in the place of 𝔼 to limits. So the projection gives Map(S(w), Y) ≃ Map(S(w) × N𝔼, Y). ∎

> **Corollary 4.1.** Let B be in P. (a) For fibrant Y, the simplicial space T^B with T^B_n := Map(B × NΔ[n], Y) is a complete Segal space, and Map(B × NX, Y) ≃ Map(X, T^B) for every simplicial space X. (b) If X → X′ is an equivalence of complete Segal space theory, then B × NX → B × NX′ is a local equivalence.

*Proof.* (a) *Segal:* B × NSp[n] → B × NΔ[n] is a local equivalence. By homotopy colimits let B = yθ. Then it is u_θ for the inner anodyne map Δ[k] × Sp[n] → Δ[k] × Δ[n]. *Complete:* by Theorem 4 and Rezk Thm 6.2. The formula holds for X = Δ[n] and both sides send homotopy colimits to limits. (b) By (a), Map(–, T^B) sends X → X′ to an equivalence, for every fibrant Y. ∎

## 5. H2(b)

**Ordinary categories as objects of Or.** For a complete Segal space K, NK is local, in the sense that its fibrant replacement is a levelwise equivalence. (p\*K need not be injectively fibrant, and only derived mapping spaces are used.) *Proof:* NK(θ) = K_k, so (Segal) is the Segal condition of K. The presheaf NK(a, b) is constant with value the space K(a, b). It is the nerve of that space as an ω-groupoid, since every w in W_Θ has a contractible classifying space, so it is F-local. (The classifying space functor is monoidal: |A ⊗ B| → |A| × |B| is a map of functors that preserve colimits in each variable, both sides are points at cubes, and cubes are dense. So it takes Gray products of objects of Θ to products of points.) And U(NK) = K, because p ∘ j = 1. ∎ So for a category J, with completion Ĵ, the object of Or that J presents is NĴ, and NJ → NĴ is a local equivalence by Corollary 4.1 (b). For J = Λ and its powers, Ĵ = J. For 𝔼 it is the point.

> **Theorem 5.** Let J be a small category, and let 𝒱 in Or be presented by a fibrant Y.
> 1. *(Exponential.)* The product functor − × J : Or → Or has a right adjoint 𝒱 ↦ 𝒱^{(J)}, and Y^{NJ} is fibrant and presents 𝒱^{(J)}.
> 2. *(Functor.)* J ↦ Y^{NJ} is a strict functor from the opposite of small categories to fibrant objects of 𝓜_or. It presents the ∞-functor J ↦ 𝒱^{(J)}, and it sends 𝔼 → pt to an equivalence.
> 3. *(Product law.)* Y^{N(J × K)} = (Y^{NJ})^{NK}, an isomorphism natural in J, K and Y. So 𝒱^{(J×K)} ≃ (𝒱^{(J)})^{(K)}.
> 4. *(Strong naturality.)* The underlying ∞-category of 𝒱^{(J)} is Fun(J, U𝒱). A map from W to L of shape w, a point of 𝒱^{(J)}(W, L) at w, is a map S(w) × J → 𝒱 in Or with ends W and L. For J = [1] it is a square as in step 2 of Theorem 4, which commutes up to a given equivalence.

*Proof.*
1. By Theorem 3, (− × NJ, (−)^{NJ}) is a Quillen pair on 𝓜_or, so Y^{NJ} is fibrant and presents the value of a right adjoint of B ↦ L(B × NJ). If B is local, then B × NJ → B × NĴ is a local equivalence by Corollary 4.1 (b), and B × NĴ is local as a product of local objects. So L(B × NJ) is the product in Or of B with the object that J presents.
2. N and the exponent of presheaves are functors. The last statement is Theorem 4.
3. N preserves products. The rest is the exponential law in presheaves.
4. U(Y^{NJ})_n = Map(NΔ[n] × NJ, Y) = Map(Δ[n] × N_ΔJ, UY), which is the n-th space of Fun(J, UY). The second statement is the definition of (Y^{NJ})(S(w)) with Corollary 4.1. ∎

The sketch's C ⊠ J, with homs C(a, a′) × J(j, j′), is the product C × J of enriched categories. So no central action of spaces on (∞Cat, Gray) has to be constructed, and "strong naturality" is not extra structure: 𝒱^{(J)} is a universal construction in Or.

> **Theorem 6 (replaces Lemma 2.1 of `theorem-r-proof.md`).** For J in the cube category □ put Y_J := Y^{NJ}. Then Y_• : □^op → 𝓜_or is a strict functor with Y_pt = Y and Y_{J×K} = (Y_J)^{NK}, it presents J ↦ 𝒱^{(J)}, and it is Reedy fibrant. If π : Y → Z is a fibration between fibrant objects, then π_• is a Reedy fibration.

*Proof.* The matching object of Y_• at J is the limit of Y_U over the proper end faces U of J, that is, over the products in which at least one coordinate is an end. In the nerve N_ΔJ, two such faces meet in a face or in ∅. So for each simplex of the union ∂J, the faces that contain it have a least element. Hence ∂J is the colimit of the N_ΔU over the poset of proper faces, and the matching object is Y^{N∂J}, as p\* preserves colimits. The matching map is Y^{NJ} → Y^{N∂J}, and the relative one is Y^{NJ} → Y^{N∂J} ×_{Z^{N∂J}} Z^{NJ}. Both are fibrations by Theorem 3 at K = ∂J. ∎

*Enlarged shapes.* For fixed K, the map Y_{J×K} → Y^{N((∂J × K) ∪ (J × ∂K))} is a fibration for the same reason. This is the statement after Lemma 2.1 there. The apex of a span is a vertex and not an end face, so nothing is prescribed there, as that note uses.

> **Theorem 7 (homs are ends).** For W, L in 𝒱^{(J)} there is an equivalence in 𝒲
> ```
> 𝒱^{(J)}(W, L)  ≃  lim over Tw(J) of 𝒱(W_j, L_{j′}),       Tw(J) the category of arrows j → j′ of J,
> ```
> compatible with restriction along functors J′ → J.

*Proof.* Fix w. For a simplicial space X over Δ[1] let Φ(X) := S(w) ×_{NΔ[1]} NX. It preserves homotopy colimits. So X ↦ Map(Φ(X), Y) is represented by a simplicial space M over Δ[1], with M_n over α equal to Map(Φ(Δ[n], α), Y).
- M is a Segal space, by Lemma 2.2. Over a constant α, Φ(Δ[n], α) = NΔ[n]. So both fibres of M are UY. An invertible arrow of M lies over an identity of [1], so M is complete. The arrows from a over 0 to b over 1 are Map(w, Y(a, b)). So M is the ∞-category over [1] that belongs to the profunctor H(a, b) := Map(w, Y(a, b)) on UY.
- Φ(Δ[1] × N_ΔJ) = S(w) × NJ. So maps S(w) × NJ → Y with ends W and L are functors [1] × J → M over [1] with ends W and L.
- ∞-categories over [1] with fibres A and B are the same as functors A^op × B → spaces (HTT §2.3.1; Ayala–Francis, *Fibrations of ∞-categories*), and [1] × J belongs to Map_J. So these functors are the natural transformations Map_J → H(W, L) on J^op × J.
- The left fibration of Map_J is Tw(J) → J^op × J. So natural transformations out of Map_J are the limit of H(W_j, L_{j′}) over Tw(J) (Gepner–Haugseng–Nikolaus, the proof of Prop. 5.1).

All steps are natural in w and J, and maps out of all w detect limits in 𝒲. ∎

*Example.* For the span Λ = (e⁻ ← r → e⁺), 𝒱^{(Λ)}(W, L) is the limit of
```
𝒱(W₋, L₋) → 𝒱(W_r, L₋) ← 𝒱(W_r, L_r) → 𝒱(W_r, L₊) ← 𝒱(W₊, L₊).
```

## 6. What follows for the formers (part of H3)

> **Proposition 8.** (a) An adjunction A ⇄ B in Or, with unit and counit strong transformations, gives an adjunction A^{(J)} ⇄ B^{(J)}, computed at each j. (b) If 𝒱 has all limits (colimits) indexed by a small category K, as an object of Or, then so has 𝒱^{(J)}, and they are computed at each j.

*Proof.* (a) A strong transformation is a map A × [1] → A′. Composition with it and evaluation give A^{(J)} × [1] → (A × [1])^{(J)} → A′^{(J)}. The triangle identities are equivalences of such maps, so they are preserved. (b) The limit functor is right adjoint in Or to the constant functor 𝒱 → 𝒱^{(K)}. Apply (a), with (𝒱^{(K)})^{(J)} = (𝒱^{(J)})^{(K)}. ∎

> **Proposition 9.** Let 𝒱 be C or D, with its Gray tensor. Then the underlying ∞-category Fun(J, U𝒱) of 𝒱^{(J)} is presentable, the tensor taken at each j preserves colimits in each variable, and so both residuals exist. The value of A\C at j is the end lim over Tw(j/J) of A_k\C_{k′}. A map W → L of shape w in 𝒱^{(J)} is a map w ⊗ W → L of diagrams, with w constant.

*Proof.* Functor categories into a presentable one are presentable (HTT 5.5.3.6), colimits are computed at each j, and ⊗ preserves them in 𝒱. So the adjoint functor theorem gives the residuals. For the value at j, maps from X to the residual at j are maps of diagrams A ⊗ (X × J(j, –)) → C. By Theorem 7 these are the limit over Tw(j/J) of the spaces of maps A_k ⊗ X → C_{k′}. The last statement is Theorem 7 together with 𝒱(W_j, L_{j′})(w) = Map(w ⊗ W_j, L_{j′}), on the side on which 𝒱 is enriched. ∎

For the end faces and projections of □ this gives what Lemmas 1.2 and 1.3 of `theorem-r-proof.md` say about limits, colimits, ⊗ and residuals. For an end face U and j in U, a coordinate of U in a Λ direction is an end, and no arrow leaves it, so j/J stays in U there. In an 𝔼 direction, where U fixes e, j/J contains the whole of e/𝔼. That category has an initial object, so Tw(e/𝔼) has a contractible nerve, and diagrams on 𝔼 send every arrow to an equivalence. So in both cases the limit over Tw(j/J) is the limit over Tw(j/U). For a projection J × K → J with K = Λ or 𝔼 and A, C constant along K, the limit over Tw(j/J × k/K) is the limit over Tw(j/J), because k/K has an initial object and so Tw(k/K) has a contractible nerve.

## 7. What this does not cover

H2(b) is about the diagram categories and nothing else. These parts of H3 and the other hypotheses of Theorem R keep their own arguments, which are cited in `theorem-r-proof.md` S.3 and S.4:
- first and last structures in 𝒱^{(J)}, and their restriction to end faces (H3, H4′, H5). That these exist uses presentability, which is Proposition 9, and `accessible-with-limits.md`;
- structures over ⋆ in 𝒱^{(J)}: `structures-over-the-sort-canonicity.md` §3. The diagram category there is the underlying ∞-category Fun(J, C) of Theorem 5.4;
- the full image, and the graph lemma 4.6;
- H6b, that a cell of type ≡ extends to 𝔼. For cells between objects and maps it is univalence of Y, which §1 now supplies. For its scope see §0 there;
- the gluing Gl. Theorems 3 to 6 apply to any fibrant object, so to the marked gluing of `kernel-soundness.md` §48.1 as well. Propositions 8 and 9 do not, since Gl is not presentable.

Input (G), the agreement of two published Gray tensors, is not needed (§1).

## 8. The published statements used

| Statement | Source | Opened |
|---|---|---|
| Density: a presheaf on Θ(V) is a nerve iff it is Segal and its hom presheaves are nerves. Enriched categories there need not be univalent | Gepner–Heine arXiv:2510.10504v2, Thm 2.4.8, §§1.8, 2.1, Def. 2.5.3 | yes |
| The orientation of the interchange square | the same, Def. 3.2.1, Rem. 3.2.3 | yes |
| Rezk completion is compatible with the Gray tensor | Campion arXiv:2311.00205v1, Cor. 3.15, with the proof of `gray-tensor-and-localisations.md` §4 | yes |
| An enriched category is complete iff it is local for the walking equivalence | Gepner–Haugseng arXiv:1312.3178, Def. 5.2.2, Prop. 5.4.2 | yes |
| A saturated class of monomorphisms with right cancellation that contains the spine inclusions contains the inner anodyne maps | Joyal–Tierney arXiv:math/0607820, Lemma 3.5 | yes |
| Map(N𝔼, T) ≃ T_{hoequiv} for a Segal space; the complete Segal model structure is compatible with products | Rezk arXiv:math/9811037, Thms 6.2, 7.2 | yes |
| Natural transformations as an end over the twisted arrow category | Gepner–Haugseng–Nikolaus arXiv:1501.02161, Prop. 5.1 | yes |
| Localisation of combinatorial model categories; strongly saturated classes; products of inner anodyne maps; functor categories; correspondences | HTT A.3.7.3, 5.5.4.15, 2.3.2.4, 5.5.3.6, 2.3.1 | from memory |
