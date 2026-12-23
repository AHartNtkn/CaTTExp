# The free adjunction, the enriched Yoneda lemma, condensations, and the join

*2026-12-23, ledger S125, rows B5, E18, D31 and D12. "List wanted results from the literature", at the coordinator's request. By hand, argument level. **Read** (`reviews/last-literature-rows-reading-2026-12-23.md`): Theorems 1, 4, 8 and 12 hold. F-1 to F-5 of that reading are written in, among them the definition of a unital cone (F-4). §5 is read as well (`reviews/last-literature-rows-s5-check-2026-12-23.md`), with P13-1 to P13-4, P14-1 and P14-2 written in. Corollary 13a there is **read, holds** (`reviews/last-literature-rows-corollary-13a-check-2026-12-23.md`), with C13-1 (the pullback that gives composites) and C13-2 (two naturality lines) written in. These are the rows that `remaining-literature-rows.md` §8 left open.*

## 0. Outcome

| Row | Result |
|---|---|
| B5 | **The free adjunction has the homs of Schanuel and Street**, with no truncation assumed (Theorem 1). So every adjunction in every object extends to a homotopy coherent one |
| E18 | **The enriched Yoneda lemma**, for every monoidal V. No colimits and no internal homs in V are needed (Theorem 4) |
| D31 | **The Karoubi envelope for every external n** (Theorem 8). The open point about bimodules is not needed: the envelope is the full image of the splittings, and these are maps of families |
| D12 | **The join is associative**, for all A, B, C (Theorem 12) |
| E16, E18 | The two definitions of a V-category agree (Proposition 13), and the tensor of modules is the bar construction (Proposition 14) |

No new rule.

## 1. The free adjunction (B5)

ADJ is the first structure with points a, b, arrows f : a → b, g : b → a, 2-cells η : 1_a → g f, ε, ε′ : f g → 1_b, and invertible 3-cells for the two triangles, one with ε and one with ε′. For given f, g, η the rest is inverse data on both sides for the maps Hom(f x, y) → Hom(x, g y), so it is a property. All 3-cells of ADJ are invertible: the structure lies in the 3-core T₃(ADJ), the part in which cells above dimension 2 are invertible (sheet §11, (k-core)), so ADJ is a retract of it.

Δ₊ is the category of finite ordinals, and Δ_⊤ the one of nonempty finite ordinals with the monotone maps that keep the last element.

> **Theorem 1.** Hom(a, a) ≃ Δ₊, Hom(a, b) ≃ Δ_⊤, Hom(b, b) ≃ Δ₊ᵒᵖ and Hom(b, a) ≃ Δ_⊤.

By duality two of these are enough. Reversing 1-cells keeps a and b and exchanges f and g. Reversing 2-cells exchanges a and b.

**Chains.** Let S := {a, b}. For x, y in S let Ch(x, y) be the category of `joined-cells-and-orientals.md` §4b for the indiscrete category on S: objects are chains w = (x₀, …, x_k) from x to y, and an arrow w → w′ is a monotone map [k′] → [k] that keeps both ends and the labels. So arrows drop inner vertices and repeat vertices. Let F_a ⊂ Ch(a, a) and F_b ⊂ Ch(a, b) be the full subcategories on the chains with no b in an inner place. Then F_a ≃ Δ₊, with (a, …, a) of length n for the ordinal n, and F_b ≃ Δ_⊤.

> **Lemma 2.** Let f ⊣ g be an adjunction in an object D whose 3-cells are invertible. There are functors Φ : Ch(x, y) → Hom_D(x, y) with the following properties.
> 1. Φ of a chain of length 0 is the identity.
> 2. Φ(w · y′) ≃ t_{yy′} ∘ Φ(w), naturally in w. Here t_{aa} = g f, t_{ab} = f, t_{ba} = g and t_{bb} = 1.
> 3. Φ inverts the arrows that drop an inner b.
> 4. For a chain v that ends in a, let v → v · a repeat the last vertex. Φ sends it to η ∘ Φ(v). In particular it sends (a) → (a, a) to η.

*Proof.* Let D′ be the total object of the family Hom_D(b, –) over D. Its objects are the pairs (d, u : b → d). Its arrows (d, u) → (d′, u′) are the pairs (s : d → d′, φ : s u → u′). Put a′ := (a, g) and b′ := (b, 1_b).

*All four homs between a′ and b′ have a terminal object:*

| Hom | terminal object |
|---|---|
| (a′, a′) | (g f, g ε) |
| (a′, b′) | (f, ε) |
| (b′, a′) | (g, 1) |
| (b′, b′) | (1, 1) |

- For the first two: maps (x, φ) → (y f, y ε) are the fibre over φ of the map Hom(x, y f) → Hom(x g, y), ψ ↦ y ε · ψ g. It is invertible, since – ∘ g is left adjoint to – ∘ f. Take y := g and y := 1_b.
- For the last two: an object of Hom(b′, (d, u)) is an x with a cell x → u, so (u, 1) is terminal.

*The terminal objects form a coherent system.* Let X → Δᵒᵖ_S be the nerve of D′ with vertices a′, b′. It is a covariant family over the category Δᵒᵖ_S of chains in S. Its fibre at (x₀, …, x_k) is ∏ Hom(x_{i−1}, x_i) (Theorem D of `segal-families-by-modules.md`). Let P be the full image in X of the points t(w) := (t_{x₀x₁}, …, t_{x_{k−1}x_k}). For φ : w → w′ the maps t(w) → t(w′) over φ are the maps φ_! t(w) → t(w′) in the fibre. They form ⊤, since each part of t(w′) is terminal. So P → Δᵒᵖ_S is fully faithful and hits every object, hence it is invertible. This gives a section s : Δᵒᵖ_S → X with s(w) = t(w).

*Φ.* For a chain w of length k there is one arrow w → (x, y) of Δᵒᵖ_S that keeps both ends, and it is natural in w in Ch(x, y). Let Φ(w) be the transport of s(w) along it, in Hom_{D′}(x′, y′), and then its image in Hom_D.

1. For k = 0 this is the transport along a degeneracy, which is the identity.
2. Factor w · y′ → (x, y′) through (x, y, y′). Since s sends inert arrows to transports, the transport of s(w · y′) in the fibre over (x, y, y′) is (Φ(w), t_{yy′}). The next step composes the two.
3. t_{by} ∘ t_{xb} ≡ t_{xy} by the table, and an arrow between two terminal objects is invertible.
4. In the fibre over v · a the map from the transport of s(v) to s(v · a) is an identity on the parts of v. On the last, degenerate, edge it is the only map from 1 to t_{aa} in Hom(a′, a′). η is such a map by the triangle law. ∎

*Proof of Theorem 1.* Let D := ADJ.

*(i) The family F.* The categories F_a and F_b with F(f)(w) := w · b and F(g)(w) := (w · a without the last b) are adjoint: both sides of F_b(v · b, w) ≃ F_a(v, F(g) w) are the monotone maps with the same values on the inner vertices. So they give a map from ADJ to the classifier of the two categories, that is, a family F over ADJ, with the point 0 := (a) in F(a). By Yoneda there is a map k : G → F with 1_a ↦ 0, where G := Hom(a, –).

*(ii) A map h : F → G with 0 ↦ 1_a.* Take h_a := Φ on F_a and h_b := Φ on F_b. By property 2 they form a square with F(f) and G(f). This square is an arrow of Fun(I, B), for a classifier B of the four categories, and we want it to be a left adjoint there. Its two ends are left adjoints, so what is needed is that its mate μ : h_a F(g) → G(g) h_b is invertible, a property. Let w be in F_b, v := F(g)(w), and ρ_w : G(g) h_b(w) = Φ(w · a) → Φ(v) the arrow of property 3.
- The unit of G at Φ(v) followed by ρ_{v·b} is Φ(v → v · a), by property 4 and the naturality in 2.
- So ρ_w μ_w = ρ_w · Φ(ε_w · a) · ρ_{v·b}⁻¹ · Φ(v → v · a). In Ch the two maps v · b · a → v that this contains are the same monotone map. So ρ_w μ_w = Φ(F(g)(ε_w) · η_v) = Φ(1), by the triangle law in F.

So μ is invertible, and the square belongs to a map ADJ → Fun(I, B). At the ends it is F and G, since the rest of the adjoint data is a property. This is h.

*(iii) They are inverse.* h k is an endomorphism of a representable family with 1_a ↦ 1_a, so it is the identity. Let e := k h, an endomorphism of F over ADJ with e(0) ≡ 0.
- With T := F(g)F(f) it commutes with T, the unit and the multiplication. The object n of Δ₊ is Tⁿ(0), and every arrow of Δ₊ is a composite of the arrows Tⁱη and Tⁱμ at the objects T^j(0). So e ≡ 1 on F_a. There is no choice in these cells, as Δ₊ has no isomorphisms but identities.
- Every object of F_b is F(f) of one of F_a, and arrows out of it are arrows of F_a by adjunction. So e ≡ 1 on F_b. ∎

> **Corollary 3.** ADJ is a 2-category, with categories as homs. An adjunction in any object D is a map ADJ → D. So its monad is a functor Δ₊ → Hom_D(a, a), n ↦ (g f)ⁿ, with all coherence.

*The literature.* The homs are those of S. Schanuel and R. Street, *The free adjunction*. That they are right without truncation is the main theorem of E. Riehl and D. Verity, [*Homotopy coherent adjunctions and the formal theory of monads*](https://arxiv.org/abs/1310.8279), who fill cells one dimension after another. Here the coherence comes at once, because a terminal object of a hom is unique with all higher cells. This is the usual idea that an endomorphism object has exactly one algebra structure. The functor n ↦ L Tⁿ x that `monads-and-fractions.md` §7 lists as missing for Beck's theorem is Φ.

## 2. The enriched Yoneda lemma (E18)

V^⊗ → Δᵒᵖ is a monoidal category as in `remaining-literature-rows.md` §7, and C : Δᵒᵖ_S → V^⊗ a V-category with a groupoid S of objects. A left V-module M is a family M^⊗ → Δᵒᵖ with a map to V^⊗ that keeps transports, and with M_n ≃ V^n × M by restriction to the arrows and to the last vertex. For example M = V.

**A C-presheaf in M** is a map P : Δᵒᵖ_S → M^⊗ over V^⊗, along C, that sends the inert arrows that keep the last vertex to transports. So P(x₀, …, x_n) = (C(x₀, x₁), …, C(x_{n−1}, x_n), P(x_n)), and the face that drops the last vertex gives C(x, y) ⊗ P(y) → P(x). Mod_C(M) is the full sub-object on these maps in the object of maps Δᵒᵖ_S → M^⊗ over V^⊗.

**The free one.** Let z be in S and m in M. For a chain τ write τz for τ with z added at the end, and let d : τz → τ be the face that drops z. Then (C(τz), m) is a functor of τ to M^⊗, because extending τ ↦ τz to arrows keeps the last vertex. Let Y(z, m)(τ) be its transport along d. So Y(z, m)(x) = C(x, z) ⊗ m.

> **Theorem 4.** Hom_{Mod_C(M)}(Y(z, m), P) ≃ Hom_M(m, P(z)), naturally in P, m and z.

*Proof.* A map Y(z, m) → P over C is, by the property of transports, a cell θ_τ : (C(τz), m) → P(τ) over d and over C, natural in τ.
- *Decode.* For u : m → P(z) let θ_τ be (C(τz), m) → (C(τz), P(z)) = P(τz), followed by P(d) : P(τz) → P(τ).
- *Encode.* For θ take the degeneracy m → (C(z, z), m) followed by θ_{(z)} : (C(z, z), m) → P(z).
- *Encode after decode* sends u to u followed by P(z) → P(z, z) → P(z), and this composite is the identity.
- *Decode after encode.* Let σ : τz → τzz be the degeneracy. Its composite with the face τzz → τz over d is the identity. So by naturality of θ at d

      θ_τ  =  P(d) · θ_{τz} · (C(σ), m) .

  The cell θ_{τz} · (C(σ), m) goes from (C(τz), m) to P(τz) = (C(τz), P(z)) and lies over the identity of C(τz). So it is given by its part at the last vertex. By naturality at the inert arrow τz → (z) this part is the encoding of θ. So θ is the decoding.

All steps are natural in θ, as in Lemma Y of `segal-families-by-modules.md`, of which this is the version with coefficients. ∎

*What it says for M = V.* V is also a right module over itself, so Mod_C(V) is one, and Y(z, v) = Y(z) ⊗ v with Y(z) := C(–, z).
- Hom(Y(z) ⊗ v, P) ≃ Hom_V(v, P(z)) for all v. So the object of V of maps Y(z) → P exists and is P(z). *This is the enriched form.* V need not be closed.
- For P := Y(w) it is C(z, w), so the Yoneda embedding is fully faithful in the enriched sense.
- The full image of z ↦ Y(z) in Mod_C(V) is the underlying category of C, with homs Hom_V(1, C(z, w)). It is complete, as every object is.

*The literature.* V. Hinich, [*Yoneda lemma for enriched infinity categories*](https://arxiv.org/abs/1805.07635). It is cited for the statement. I have not compared the proofs.

## 3. Condensations for every n (D31)

n is external. ♠₀ := ⊤. For n ≥ 1 the **walking condensation** ♠ₙ is the first structure with points X, Y, arrows f : X → Y and g : Y → X, and a map ♠ₙ₋₁ → Hom(Y, Y) with X ↦ f g and Y ↦ 1. So for n = 1 it is the free retraction. ♣ₙ is the full image of the point X. A map ♣ₙ → Z is a **condensation monad** in Z. This is the definition of D. Gaiotto and T. Johnson-Freyd, [*Condensations in higher categories*](https://arxiv.org/abs/1905.09566). ♠ₙ is its own opposite, with f and g exchanged.

> **Definition.** Every object is *0-complete*. Z is *n-complete* if its homs are (n − 1)-complete and every map ♣ₙ → Z merely extends to ♠ₙ.

Families, and Fun, are those for ×. A family is n-complete if its fibres are.

> **Lemma 5.** Let c : H → H′ be a map of families over ♠ₙ with (n − 1)-complete fibres. If c is invertible at X, it is invertible at Y. The same holds over ♠ₙᵒᵖ.

> **Lemma 6.** (a) For a family E over ♣ₙ let R(E)(s) be the object of maps Hom_♠(s, –)|_♣ → E of families over ♣ₙ. R(E) is a family over ♠ₙ that extends E. (b) If H is a family over ♠ₙ with (n − 1)-complete fibres, H ≃ R(H|_♣). (c) If Z is n-complete, Fun(♠ₙ, Z) → Fun(♣ₙ, Z) is an equivalence. (d) So n-complete objects are closed under limits and under Fun(A, –).

*Proof, by induction on n, of both.*

*Lemma 6 from Lemma 5 for the same n.*
- (a) Yoneda, because ♣ₙ is full in ♠ₙ.
- (b) The comparison H → R(H|_♣) is invertible at X by (a). The fibres of R(H|_♣) are limits of fibres of H, so they are (n − 1)-complete by (d) for n − 1. Use Lemma 5.
- (c) Embed Z in families over Zᵒᵖ by Yoneda. For H, H′ : ♠ₙ → Z, read as families over ♠ₙ with a parameter in Zᵒᵖ, (b) gives maps H → H′ ≃ maps H → R(H′|_♣) ≃ maps H|_♣ → H′|_♣. So the restriction is fully faithful. It hits every object by the definition.
- (d) By (c) and induction, n-complete means that Z is local for the maps Σʲ♣ₙ₋ⱼ → Σʲ♠ₙ₋ⱼ for 0 ≤ j < n, with Σʲ the j-fold suspension. So it is closed under limits. For Fun(A, –) use currying for ×: Fun(♠ₙ, Fun(A, Z)) ≃ Fun(A, Fun(♠ₙ, Z)), the same for ♣ₙ, so (c) passes from Z to Fun(A, Z), and the homs go by induction.

*Lemma 5 for n, from both for n − 1.* For n = 1, H(Y) is a retract of H(X), naturally. So c_Y is a retract of c_X, and it is invertible. Let n ≥ 2. In ♠ₙ(Y, Y) there are i : 1 → f g and r : f g → 1, and a map ♠ₙ₋₂ → Hom(1_Y, 1_Y) with X ↦ r i and Y ↦ 1.
1. *c_Y is fully faithful.* Let u, v be in H(Y). There are maps

       A : Hom(u, v) → Hom(g u, g v) ,  φ ↦ g φ          B : Hom(g u, g v) → Hom(u, v) ,  ψ ↦ r_v · f ψ · i_u .

   Hom_♠(Y, Y) acts on H(Y) by a map out of a product, so i is natural up to ≡, and B A φ ≡ (r i)_v · φ. The map ♠ₙ₋₂ → Hom(1_Y, 1_Y) acts by composition, so it gives a map ♠ₙ₋₂ → Fun(Hom(u, v), Hom(u, v)) with X ↦ B A and Y ↦ 1. Together this is a map from ♠ₙ₋₁ to a classifier of objects, that is a family over ♠ₙ₋₁ with Hom(g u, g v) at X and Hom(u, v) at Y. All of it is natural for c. The fibres are (n − 2)-complete, and c is invertible at X. By Lemma 5 for n − 1 it is invertible at Y.
2. *c_Y hits every object.* Let v be in H′(Y). The map ♠ₙ₋₁ → ♠ₙ(Y, Y), applied to v, is a map ♠ₙ₋₁ → H′(Y) with X ↦ f g v and Y ↦ v. As c_X is invertible, g v ≡ c(x) for some x in H(X), and so f g v ≡ c(f x). By 1 the restriction to ♣ₙ₋₁ comes from a map ♣ₙ₋₁ → H(Y). It extends to ♠ₙ₋₁, since H(Y) is (n − 1)-complete. Let y be the value at Y. Then c(y) and v are the values at Y of two extensions in H′(Y) of one map from ♣ₙ₋₁. By Lemma 6(c) for n − 1, c(y) ≡ v. ∎

> **Lemma 7.** If W is a condensate of X, and Y of W, both in dimension n, then Y is one of X.

*Proof.* Let f, g and f′, g′ be the data. Then f′(f g)g′ condenses to f′g′ in Hom(Y, Y), by composing ♠ₙ₋₁ → Hom(W, W) with f′ – g′. And f′g′ condenses to 1. Use the lemma for n − 1. ∎

> **Theorem 8.** Let D be an object with (n − 1)-complete homs. There is a fully faithful map D → Kar(D) to an n-complete object in which every object is a condensate of one of D. For every n-complete Z, Fun(Kar(D), Z) → Fun(D, Z) is an equivalence.

*Proof.* K is the groupoid of all maps e : ♣ₙ → D, and x := e(X). Let F_e(c) be the object of maps Hom_♠(Y, –)|_♣ → Hom_D(c, e –) of families over ♣ₙ. This is a family over Dᵒᵖ. Let B be a classifier of its fibres over K × Core(D), together with the homs of D. **Kar(D) is the full image of e ↦ F_e in Fun(Dᵒᵖ, B).**
1. *D is in it.* A constant map e : ♣ₙ → ⊤ → D extends to the constant map on ♠ₙ. So F_e ≃ Hom(–, x) by Lemma 6(b).
2. *Its homs are (n − 1)-complete.* They are limits of fibres F_e(c), which are limits of homs of D. Use Lemma 6(d).
3. *F_e is a condensate of Hom(–, x)*, by Lemma 6(a) applied to Hom_D(–, e –).
4. *It is n-complete.* Let α : ♣ₙ → Kar(D) have the value F_e at X. By Lemma 6(a) it extends to a map ♠ₙ → Fun(Dᵒᵖ, B⁺), for a classifier B⁺ with more fibres. Let G be the value at Y. By 3 and Lemma 7, G is a condensate of Hom(–, x). The condensation monad of this one is a map e″ : ♣ₙ → D, since D is full. Both G and F_{e″} are values at Y of extensions of e″, with (n − 1)-complete fibres. By Lemma 6(b) G ≃ F_{e″}, which is in Kar(D).
5. *Local families.* Let P be a family over Kar(D)ᵒᵖ with (n − 1)-complete fibres. The map P(k) → Hom(k, P|_D) is natural in k. For k in D it is invertible by Yoneda. Every k is a condensate of an object of D, so by Lemma 5 over ♠ₙᵒᵖ it is invertible for all k.
6. *Extension.* Let G : D → Z and M(z) := Hom_Z(G –, z). Consider (k, z) ↦ Hom(k, M(z)). For k in D it is Hom_Z(G k, z). For k = F_e let e⁺ : ♠ₙ → Kar(D) be the extension of e, and y⁺ : ♠ₙ → Z the one of G e. Then Hom(e⁺(s), M(z)) and Hom_Z(y⁺(s), z) are families over ♠ₙᵒᵖ with (n − 1)-complete fibres that agree on ♣ₙᵒᵖ, naturally in z. So they agree at s = Y, by the dual of Lemma 6(b). So the family is representable in z for each k. This is a property, so there is a functor H : Kar(D) → Z with these homs, and it extends G.
7. *Uniqueness, in every dimension.* Let H, H′ : Kar(D) → Z. By 5 each family Hom_Z(H –, z) is given by its restriction to Dᵒᵖ, naturally in z. So Hom(H, H′) → Hom(H|_D, H′|_D) is invertible, by Yoneda in z. ∎

**With any homs.** Being (n − 1)-complete for the homs is locality for finitely many maps between given objects. So it is a property that is a datum of a first signature, and it passes to Fun(A, –). Proposition 5 and 5a of `remaining-literature-rows.md` replace the homs of any C by their completions. Then Theorem 8 applies. The two steps together have the universal property for maps into n-complete objects.

*Bimodules.* For n = 2, F_e(c) is the category of e-modules in Hom(c, x), and maps F_e → F_{e′} are bimodules, by an Eilenberg–Watts theorem. That is a description of the arrows of Kar(D) in terms of D. Theorem 8 does not use it. Nor does it use the clause "Kar keeps products" of the paper: Lemma 6(d) replaces it.

## 4. The join is associative (D12)

A ⋆ B is the first X with a : A → X, b : B → X and n : (A, I, B ▸ X) with n = a at 0 and n = b at 1. A map out of (A ⋆ B) ⋆ C or out of A ⋆ (B ⋆ C) has a top multimap (A, I, B, I′, C ▸ X), with the faces listed in `descent-four-variances.md` §11. There is a map κ_{A,B,C} : A ⋆ (B ⋆ C) → (A ⋆ B) ⋆ C there, natural in A, B and C:

    κ on the top :   (n_AC ∘ (A, Γ, C) , whiskered by B)  ·  r ,         composed along I .

Γ : (I, I′ ▸ I) is the connection with Γ(0, i′) = 0, Γ(1, i′) = i′, Γ(i, 0) = 0, Γ(i, 1) = i. Open was that κ is invertible.

> **Lemma 9.** If κ_{⊤,B,⊤} is invertible, so is κ_{A,B,C} for all A and C.

*Proof.* Let S₁ := (⊤ ⋆ B) ⋆ ⊤ and S₂ := ⊤ ⋆ (B ⋆ ⊤). Both contain the pieces ⊤ ⋆ B, B ⋆ ⊤ and the arrow from the first point to the last. Read the table of faces in two steps. First collapse the faces of I ⊗ B ⊗ I′ in the inputs B, I and I′ alone: this gives S₁ and S₂. Then form A ⊗ S_j ⊗ C, and forget A on the piece B ⋆ ⊤ and C on the piece ⊤ ⋆ B. The second step is the same for j = 1 and 2: it is one pushout along A ⊗ (pieces) ⊗ C. Since A ⊗ – ⊗ C keeps pushouts, this gives the two joins. κ_{A,B,C} is A ⊗ κ_{⊤,B,⊤} ⊗ C on the first part, since Γ is whiskered by A and C, and the identity on the pieces. ∎

> **Lemma 10.** κ_{A,⊤,C} is invertible.

*Proof.* By Lemma 9 take A = C = ⊤. Then I and I′ are neighbours. Both S₁ and S₂ are the free 2-cell from an arrow a → c to a composite a → b → c, by (arrow). In κ the added part is an identity, so κ is the identity on this cell. ∎

**Cones.** A *unital cone* on an object U is a point a and a cell t : (I, U ▸ U) from the constant map at a to 1_U, such that t(i, a) ≡ a and **Θ is invertible**. Θ is the naturality cell of t at its own arrows t_z, from (t_a then t_z) to t_z, as in §3 of `joined-cells-and-orientals.md`. By Lemma 5a there, in the mirror form with I before U, ⊤ ⋆ Z is the first object under Z with a unital cone. (Without the condition on Θ the first such object would have a free 2-cell at each point.) If M has one, so has M ⋆ C, with t̂ given by
- t_M on M, and t̂(i, c) := n(a, i, c) on C;
- on n(m, j, c): the composite along I of n(a, Γ(i, j), c) and n(t_M(i, m), j, c).

*It is unital.* t̂(i, a) ≡ a is t_M's. At the points of M, Θ̂ is the Θ of M. At c in C, t̂ on the arrow n(a, j, c) is n(a, Γ(i, j), c), as t_M(i, a) ≡ a. So Θ̂ there is the image of the square of Γ at (i, i), which is an identity.

For M := ⊤ ⋆ B this is the formula of κ. So **κ_{⊤,B,C} is the map of unital cones that extends B ⋆ C → (⊤ ⋆ B) ⋆ C.**

> **Lemma 11.** (a) If M has a unital cone, κ_{M,C,D} : M ⋆ (C ⋆ D) → (M ⋆ C) ⋆ D is a map of unital cones. (b) The pentagon holds for ⊤, B, C, D:
>
>     κ_{⊤⋆B,C,D} · κ_{⊤,B,C⋆D}   ≡   (κ_{⊤,B,C} ⋆ D) · κ_{⊤,B⋆C,D} · (⊤ ⋆ κ_{B,C,D}) .

*Proof.* (a) On M, on C ⋆ D, and on the faces, both sides are given by the same formula. On the top cell, with inputs (I, M, J, C, J′, D), write n₂ for the multimap of – ⋆ D, and

    p₁(m, j) := n₂(m, Γ(j, j′), d) ,       p₂(m, j) := n₂(n(m, j, c), j′, d) ,       so κ(m, j, …) = p₁(m, j) · p₂(m, j)  along J .

Both sides are a grid of two rows along I and two columns along J:

| | column p₁ | column p₂ |
|---|---|---|
| row of the connection | p₁(a, Γ(i, j)) | p₁(a, i) constant in j, then p₂(a, Γ(i, j)) |
| row of t_M | p₁(t_M(i, m), j) | p₂(t_M(i, m), j) |

- t̂ of the join with D, applied to κ, is the grid composed by columns. The first entry uses Γ(i, Γ(j, j′)) = Γ(Γ(i, j), j′).
- κ, applied to t̂ of the join with C ⋆ D, has as first row the path p₁ · p₂ at Γ(i, j). This is the row above, by the law for the connection of a composite path.
- Composition along I and composition along J are at different inputs, so the grid may be composed in either order: it is a map out of a pushout in each of the two subdivided inputs, and ⊗ keeps pushouts in each input.

In the first row M is forgotten, so there I and J are neighbours. In the second row M is only whiskered.

(b) Both sides are maps of unital cones out of ⊤ ⋆ (B ⋆ (C ⋆ D)). On the left use (a) with M := ⊤ ⋆ B. On the right the construction t̂ is natural for maps of unital cones. So by Lemma 5a it is enough that they agree on B ⋆ (C ⋆ D). On both sides one gets κ_{B,C,D} followed by the inclusion (B ⋆ C) ⋆ D → ((⊤ ⋆ B) ⋆ C) ⋆ D, by naturality of κ in its first input. ∎

> **Theorem 12.** κ_{A,B,C} : A ⋆ (B ⋆ C) → (A ⋆ B) ⋆ C is invertible for all A, B, C.

*Proof.* By Lemma 9 take A = C = ⊤. Call B *good* if κ_{⊤,B,⊤} is invertible.
1. *Good objects are closed under colimits.* Fix X, two points a, c and an arrow a → c. The maps out of S₁(B) with these values are the maps from B to an object P₁(X), and those out of S₂(B) the maps B → P₂(X). Indeed B is one input among others, and a multimap (I, B, I′ ▸ X) is a map from B to I\X/I′. The faces are equations. So κ is a map κ* : P₁(X) → P₂(X), and B is good iff maps from B do not distinguish the two, for all X.
2. *⊤ is good,* by Lemma 10.
3. *If B is good, so is ⊤ ⋆ B.* Take the pentagon for ⊤, ⊤, B, ⊤. Its left side is κ_{⊤⋆⊤,B,⊤} · κ_{⊤,⊤,B⋆⊤}, invertible by Lemmas 9 and 10. On the right, κ_{⊤,⊤,B} ⋆ ⊤ and ⊤ ⋆ κ_{⊤,B,⊤} are invertible. So the third factor, κ_{⊤,⊤⋆B,⊤}, is.
4. *All disks are good.* D₀ = ⊤, and Dₖ₊₁ is the suspension of Dₖ, which is ⊤ ⋆ Dₖ with the part Dₖ collapsed to a point. So by 1, 2 and 3, Dₖ₊₁ is good if Dₖ is. This is an induction on k in ℕ, for the family of all disks, and being good is a property.
5. So κ* : P₁(X) → P₂(X) is an equivalence on cells of every dimension, and by (cells), which is derived from (cubes) (sheet §11), it is one. κ* does not depend on B, so every B is good. ∎

*Why this gets past the obstacle.* The inverse of κ would need a cell unfolded along I′ across a variable B. Here nothing is unfolded across B. B is a variable input, so it is enough to know the statement for disks, and those are built by cones, for which the pentagon does the step. *Lemma G* of `descent-four-variances.md` was open for the same reason. Whether this method gives it too is not looked at here.

*For cubes in place of disks* step 4 is not as direct. (cells) is derived from (cubes) at either side (sheet §11), so nothing is lost.

## 5. Two comparisons left from the enriched rows (E16, E18)

> **Proposition 13 (E18).** For every groupoid S there is an object L_S with a map S → L_S that hits every object, whose homs are the categories of lists Ch(x, y), such that the groupoid of V-categories with objects S is the groupoid of functors L_S → 𝕍 that send S to the point. For S 1-truncated, L_S ≃ ⟦⊤, S⟧ₗ. So the two definitions of `remaining-literature-rows.md` §7 agree there.

*Proof.* Let E be the comma object Δᵒᵖ_S ↓ Δᵒᵖ of all arrows α : w → x, with w a chain in S and x in Δᵒᵖ. It lies over Δᵒᵖ by x. *Active* means that the map of ordinals keeps both ends, and *inert* that it is the inclusion of an interval. Every arrow of Δᵒᵖ is an inert one followed by an active one, in one way. Let Env be the full subcategory of E on the active arrows.
1. *Maps out of E.* By the Yoneda theorem at a general map (`fibrations-from-cells.md` §5) maps E → V^⊗ over Δᵒᵖ that keep transports are maps C : Δᵒᵖ_S → V^⊗ over Δᵒᵖ, with (α : w → x) ↦ α_! C(w).
2. *Env is reflective, and has transports.* Write α = a · ι with ι inert and a active. The unit (w, α) → (ι_! w, a) lies over an identity of Δᵒᵖ. Every arrow of E from (w, α) to an active arrow factors through it in one way, since the factorisation is unique. So there is a reflection L : E → Env over Δᵒᵖ. Env is not closed under the transports of E, as γ · α need not be active. Its transport along γ is L of the transport in E: Hom_Env(L(w, γα), –) ≃ Hom_E((w, γα), –), and (w, α) → (w, γα) is cocartesian in E.
3. *Env is a Segal family.* An active arrow from w to [k] cuts w into k chains, and a vertical arrow keeps the cuts. So the fibre over [k] is the product of the Ch(x_{i−1}, x_i) over S^{k+1}. By 2 the transport along the inclusion of the i-th interval is the i-th piece, which is the Segal map. Let L_S be the object of Theorem C of `segal-families-by-modules.md` for it.
4. *Maps out of Env.* 𝕍 is the object of V^⊗. By Theorem E, functors L_S → 𝕍 with vertices S → ⊤ are the maps F : Env → V^⊗ over Δᵒᵖ that keep transports. They are the maps G : E → V^⊗ that keep transports and invert the units: send F to F · L, and G to its restriction to Env. F · L keeps transports by 2. The two composites are F, by the counit, and G, by G of the units.
5. *Which C invert the units.* The unit at α = α′ ι goes to α′_! of the map ι_! C(w) → C(ι_! w). At α′ = 1 this says that C sends lifts of inert arrows to lifts, and that implies it for every α′. This is the definition of a V-category.
6. *S 1-truncated.* L_S has the structure of ⟦⊤, S⟧ₗ: u(x) := x, m(x, y) := the list (x, y), and the cells c : (x, y, z) → (x, z) and e : (x) → (x, x) given by the active maps [1] → [2] and [1] → [0]. Both sides of each law are the same active map. This gives a functor ⟦⊤, S⟧ₗ → L_S. On homs it is a map Ch(x, y) → Ch(x, y) that respects the structure by which Ch is free (Theorem 8 of `joined-cells-and-orientals.md`), so it is the identity. It hits every object, so it is an equivalence. ∎

> **Corollary 13a (V-functors).** Let V^I be the monoidal category of arrows of V, with the product taken at each end, and 𝕍^I its object with one point. V-functors C → s\*C′ that are the identity on S are the V^I-categories with objects S and with ends C and s\*C′. So they are the functors L_S → 𝕍^I with ends F_C and F_{C′} ∘ L_s, where L_s : L_S → L_{S′} belongs to s : S → S′. The same with any [n] in place of I gives chains of V-functors, so also their composites.

*Proof.* A cell over Δᵒᵖ between maps Δᵒᵖ_S → V^⊗ over Δᵒᵖ is a map from Δᵒᵖ_S to the last object over Δᵒᵖ with fibres Fun(I, V^⊗_{[n]}). This is a covariant family, with transport at each end, and its Segal maps are Fun(I, –) of those of V^⊗. So it is (V^I)^⊗. A map into it keeps lifts of inert arrows iff both ends do, since an arrow of Fun(I, –) that is a lift at both ends is one. So such cells are V^I-categories, and Proposition 13 applies to V^I. The map Δᵒᵖ_S → Δᵒᵖ_{S′} given by s keeps active and inert arrows, so it gives Env_S → Env_{S′} that keeps transports, and L_s by Theorem E. Restriction along s is composition with L_s. For [n] the same holds.

*Two naturality lines* (C13-2). The equivalence of Proposition 13 commutes with ev₀, ev₁ : 𝕍^I → 𝕍, since its last step is F ↦ F ∘ L and a restriction to Env, and both commute with a monoidal functor on the side of V. So the ends of the functor are F_C and F_{s\*C′}. And (s\*C′) at a word w, moved along α, is C′ at s w, moved along α. So F_{s\*C′} = F_{C′} ∘ L_s, as Theorem E is natural in the source.

*Composites* (C13-1). Fun([2], V) = Fun(I, V) ×_V Fun(I, V), so (V^{[2]})^⊗ = (V^I)^⊗ ×_{V^⊗} (V^I)^⊗. The condition on inert arrows is tested at each end, so V^{[2]}-categories with objects S are the pairs of V^I-categories that agree at the middle end. So a composable pair has exactly one chain of length 2, and its composite is the restriction along d₁ : I → [2]. Over s and t compose C → s\*C′ with s\*(C′ → t\*C″). ∎

> **Proposition 14 (E16).** Let R be the category with one object j made from a monoid X in groupoids, N a covariant and M a contravariant family of groupoids over R, and E := ∫N ×_R ∫M. Let B be the nerve of E with vertices N_j × M_j. Then B has the levels N_j × X₁ᵏ × M_j and the faces of the two-sided bar construction, and N ⊗ M, that is E with its arrows inverted, is the total object of B over Δᵒᵖ with its arrows inverted.

*Proof.* An object of E over j is a pair (n, m), and an arrow is an r in X₁ from (n, r m′) to (n r, m′). So the k-simplices are the chains (n, r₁, …, r_k, m), with the faces of the bar construction. The coherences of the actions are those of E. Every object of E is merely one over j. So E is the object of the Segal family B: the proof of Lemma 1 of `opposites-and-stabilisation.md` holds for every map V → E from a groupoid that hits every object merely, with V in place of Core(E). Let G be a groupoid. Its nerve with vertices in Core(G) = G is the constant family. By Theorem E functors E → G are maps from B to the constant family G over Δ that keep cartesian arrows. In a constant family every arrow over Δ is cartesian, so these are all maps from the total object of B to G. So both sides have the same maps into groupoids. ∎

## 6. Open items

| Item | Owner |
|---|---|
| A reading of §5, Propositions 13 and 14 | done, write-ins made |
| A reading of Corollary 13a (V-functors) | done, holds; C13-1 and C13-2 written in |
| Does the method of Theorem 12 give Lemma G? | **answered: no**, `descent-four-variances.md` §13. The method needs a comparison map built in one gap, and Lemma G's two sides have the free arrows in the opposite order |
