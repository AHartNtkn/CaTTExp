# An object from a groupoid of objects and its homs

*2026-12-23, ledger S125, item D (`wanted-results-literature-compared.md` §2.5, §6). Thread "Extend classifiers and fibration colimits", at the coordinator's request. Argument level. **Read** (`reviews/objects-from-homs-check-2026-12-23.md`), and its corrections are written in here: Lemma F and Theorem A′ (§1.2), Lemma G (§1.4), the examples of §2, and Theorem B (§3). Theorem B and Lemmas F, G were then read by this note's author as their independent reader (§3.3), with no break found. The rules are those of `spec/kernel-summary.md` as of tonight: (tensor) and (lift→) are derived (§§6, 11), descent is the one rule (effective) (§7), and the full image is Img with (img) and (cells) (§6).*

## 0. Outcome

1. **A sub-object with chosen arrows is derived, with no new rule** (§1, Theorems A and A′). Let L be any object, g : K → Core(L) a groupoid of objects, and H(k, k′) → Hom_L(g k, g k′) a **monic** family over K × K that contains the identities and through which composition factors. Then there is q : L_H → L whose objects are merely the j(k) and whose homs are Hom_{L_H}(j k, j k′) ≃ H(k, k′). Theorem A is the case of a chosen class S of arrows, with all higher cells between them, H = Hom_S. Every coherence of composition comes from L: by Lemma F, a factorisation through a monic map is a property, so no associativity cell is ever written. (img) is used for the objects only. Core(L_H) ≃ K when g is monic.
2. **Chosen cells of every dimension k** (§1.4, Theorem A_k) follow by induction, A_{k−1} applied to the homs. The step uses (cells), through Lemma G. So the "statement for every k" of which (img) is the case k = 0 is a theorem from (img) and (cells). Nothing is added to the sheet.
3. **What this gives** (§2), each with a target L chosen so that the class is a property:
   - Rel(C) for a regular C (A19), with L built from the posets Sub(z × x);
   - **Span(C) for every (∞,1)-category C with pullbacks** (C22), with L built from the categories C/(z, x) of spans;
   - the Morita category of algebras and bimodules over a monoidal 𝒞 (C21, D33 at n = 1), with L of 𝒞-linear functors, 𝒞 as an object with one point;
   - every row with set homs (§3.2 of the comparison).
4. **The realisation of a Segal family of groupoids has the right homs, with the present rules** (§3, Theorem B of the review). R := E[W⁻¹] for E := ∫_{∫X}[n] and W its cocartesian arrows; the family Q of arrows *into* y, pulled back along initial segments, descends to R and is free on 1_y. So Hom_R(j x, j y) ≃ X₁(x, y), and Core(R) is the completion of X₀. This gives H2 and E4 for homs that are groupoids.
5. **Open: homs that are ω-categories** (§4). This R inverts the cells inside the X_n, so it loses them. Iterated spans (D32), framed bicategories (C20) and higher Morita categories (D33) wait for this case, which this thread takes next.

## 1. A sub-object with chosen arrows

### 1.1 The data

- L : ⋆, a groupoid K, and g : K → Core(L).
- **S**, a monic family over Core of (K × K) ×_{L×L} [⟦D¹⟧, L]. It is a locus in the sense of the sheet §6: for each k, k′ a full sub-groupoid S(k, k′) ⊂ Core Hom_L(g k, g k′), that is, a property of arrows.
- **Units.** 1_{g k} is in S(k, k).
- **Composition.** For t ∈ S(k′, k″) and s ∈ S(k, k′), t ∘ s ∈ S(k, k″).

These are properties, since S is monic. The two are points of the loci over K and over the pullback of S ×_K S, respectively.

Write Hom_S(k, –) for the **locally full sub-family** of g*Hom_L(g k, –) over K on the objects in S(k, –). It is Img, taken fibrewise over the groupoid K, of S(k, –) → g*Hom_L(g k, –). (img) in families over a groupoid parameter is (img) at the parameter's points. It is used in that form in `full-by-image.md` §3.

**Free fibrations.** For a point a of L, the representable family Hom_L(a, –) → L is the free fibration T(a) = a ↓ L (`descent-from-algebras.md` §2). For a map p : X → L, write Hom_L(a, p –) for its pullback.

### 1.2 The stages

The construction follows `directed-classifier.md` §1, with these changes:
- E_n and evaluation are replaced by a map p_n : X_n → L;
- Fun(F_k, E_n(x)) is replaced by Hom_L(g k, p_n x);
- Hom_F is replaced by Hom_S.

**Stage 0.** X₀ := K, p₀ := g and T₀(k, –) := Hom_S(k, –), a family over K.

**Stage n+1.** Suppose T_n(k, –) is a family over X_n, for every k in K, with:
- (a) a map of fibrations φ_n : T_n(k, –) → Hom_L(g k, p_n –) over X_n that is **monic and fibrewise fully faithful**, that is, Inv of its diagonal and of its comparison on [⟦D¹⟧, –] relative to X_n. Call such a map a **locally full inclusion**;
- (b) a map of fibrations m_n : T_n(k′, –) ×_K Hom_S(k, k′) → T_n(k, –) over X_n, with a cell φ_n ∘ m_n ≡ (composition in L) ∘ (φ_n × incl).

Then:
1. **X_{n+1}** is the lax pushout of K ← T_n → X_n, with T_n := Σ_k T_n(k, –) over K × X_n. It has a generating arrow g_t : j(k) → i(x) for each t in T_n(k, x), as a cell of type → between maps out of T_n. **The law** g_{u·t} ≡ i(u) ∘ g_t for an arrow u of X_n inverts the 2-cells of g at the lifts of T_n. This is a gluing at ≡, as in step 1 of the Claim in `directed-classifier.md`.
2. **p_{n+1}** : X_{n+1} → L is g on K and p_n on X_n. At g_t it is φ_n(t) : g k → p_n x. At the inverted 2-cells it is the cell of φ_n at the lift. These are a map out of a lax pushout (first structures).
3. **T_{n+1}(k, –)** is glued by (effective) at → and at ≡. It is Hom_S(k, –) on K and T_n(k, –) on X_n. Transport along g_t, for t ∈ T_n(k′, x), is m_n(t, –) : Hom_S(k, k′) → T_n(k, x). Inverting the 2-cells asks that m_n preserve transport, which it does as a map of fibrations.
4. **φ_{n+1}** is glued by (DESC-maps) from φ_0 on K and φ_n on X_n. The cell over the overlap is the cell of (b). φ_{n+1} is a locally full inclusion, because Inv of a map of fibrations over a glued base can be read on the pieces (`directed-classifier.md` §1, Claim step 5; (DESC-maps)⁺, `descent-is-effectivity.md` §4).
5. **m_{n+1}** (review §1.2). Let h := (composition in L) ∘ (φ_{n+1} × incl) : T_{n+1}(k′, –) ×_K Hom_S(k, k′) → Hom_L(g k, p_{n+1} –). It is one map over X_{n+1}, since composition in L is natural.

   > **Lemma F.** Let φ : T → H be a monic map of fibrations over X, and h : A → H a map of fibrations over X. A factorisation of h through φ is a property. If X is glued from pieces, it exists as soon as it exists over the pieces.

   *Proof.* Factorisations are the sections of A ×_H T → A, which is monic. So one exists iff this map is invertible. It is a map of fibrations over X, so this can be read on the pieces ((DESC-maps)⁺). ∎

   On K, h factors by the closure of S, and on X_n by m_n. So m_{n+1} exists, with the cell of (b). **No condition over the overlap is needed,** so the associativity cell and its higher coherences are never written: they are contained in the fact that composition in L is one map. For general homs (§4) there is no such L.

> **Theorem A′** (review §1.2). Let g : K → Core(L), and H(k, k′) → Hom_L(g k, g k′) a **monic** family over K × K that contains the identities and through which composition factors. Then §§1.2, 1.3 with H for Hom_S give q : L_H → L, with objects merely the j(k), and Hom_{L_H}(j k, j k′) ≃ H(k, k′).

"Fully faithful" in (a) was used only in steps 4 and 5, and Lemma F needs only "monic". The hypotheses are properties. Theorem A is the case H = Hom_S.

*Composition at stage 0* (review §1.1). Hom_S × Hom_S is not a groupoid, so composition into Hom_S is by recursion: Img(S(k, k′)) maps to Fun(Hom_S(k″, k), Hom_S(k″, k′)) by the entries j and d of Img, since Fun(A, –) keeps fully faithful maps. No (img) or (cells) is used.

### 1.3 The object and its homs

Let X_∞ be the sequential colimit, with p_∞ and T_∞. Families and maps over it are given stage by stage, as in `directed-classifier.md` §1, which uses descent over ℕ.

Put e_n := g_{ρ(1_k)} : j_{n+1}(k) → i j_n(k), where ρ(1_k) ∈ T_n(k, j_n k) = Hom_S(k, k) is the unit. Let **L_S** be the localisation of X_∞ at all e_n. Then:
- p_∞ sends e_n to 1_{g k}, so it factors through a map q : L_S → L;
- transport of T along e_n is m(1, –) ≡ 1, so T descends to L_S, by (effective) at ≡.

> **Theorem A.** For k in K and y in L_S:
> - Hom_{L_S}(j k, y) ≃ T(k, y), over L_S;
> - Hom_{L_S}(j k, j k′) ≃ Hom_S(k, k′), so the arrows are those of S and the higher cells are all those of L between them;
> - q is the inclusion on these homs;
> - every object of L_S is merely some j(k).

*Proof.*
- *The first part.* It is Theorem 1 of `directed-classifier.md` §2 word for word. Steps 1 to 4 there use only these facts:
  - the gluing of T_{n+1};
  - the cell i_T(t) ≡ g_t · ρ(1), which holds here because transport along g_t is m_n(t, –) and m_n(t, 1) ≡ t;
  - the law for g;
  - the invertibility of e_n.

  None of them uses evaluation. So T(k, –) is free on ρ(1_k), and Lemma 1 of `descent-and-what-it-gives.md` §2 gives the equivalence.
- *The second part.* For n ≥ 1 the point j_n(k′) lies in the K-piece of X_n, where T_n(k, –) is Hom_S(k, –).
- *The third part.* The equivalence sends f to f · ρ(1), and φ sends this to q(f) ∘ 1.
- *Objects.* Let G ⊂ Core(L_S) be the locus of the y that are merely some j(k). Its full image contains every j_n(k), and all arrows between them, so every X_n maps into it, and so does L_S. By (img), G = Core(L_S). This is the argument of `directed-classifier.md` §2, *Objects of B*. ∎

**Core and completion.**
- Core(L_S) has the j(k), with the arrows of S that are invertible in L_S as its cells of type ≡ (by (eqv)).
- If g is monic, then Core(L_S) ≃ K. S contains the identities, so it contains |g(c)| for every path c : k ≡ k′, and when g is monic every invertible arrow g k → g k′ of L is one of these (review §1.1).
- For K := Core(L), S is the classical **wide sub-object on the arrows of S**. q is then monic, and fully faithful on every hom.

**Rules used:**
- first structures: the lax pushouts, the sequential colimit and the localisation;
- (effective) at → and at ≡, with (DESC-maps)⁺;
- free fibrations, (lift→) and (tensor), through the lax pushout (Lemma S of `descent-finite-colimits.md`);
- (img): fibrewise in Hom_S, and at the end;
- (coh) for the coherences.

No universe is used. S is a given locus, and every object is built from L, K and S.

### 1.4 Every k

> **Theorem A_k.** Let k ≥ 1, and let S be a class of j-cells of L for 1 ≤ j ≤ k, closed under the compositions and whiskerings of CaTT and containing the identities, with g : K → Core(L) as before. Then there is an object whose j-cells for j ≤ k are those of S and whose cells above k are all those of L between them.

*Proof by induction on k.*
- k = 1 is Theorem A.
- For k ≥ 2, apply A_{k−1} in families over the groupoid K × K. Take L := Hom_L(g k, g k′), its groupoid of objects S₁(k, k′), and its chosen cells S_{≥2} shifted down by one. This gives a family Hom_S(k, k′) of objects.
- Run §1.2 with this Hom_S in place of the full sub-family. Composition Hom_S(k′, k″) × Hom_S(k, k′) → Hom_S(k, k″) exists because the class S is closed under horizontal composition and whiskering, and A_{k−1} is functorial for maps that preserve the chosen cells.
- By Theorem A′ only "monic" is needed of H(k, k′) → Hom_L(g k, g k′). What has to be shown is that composition factors through H (review §1.4):

  > **Lemma G.** Let H → M be the sub-object given by A_{k−1}, and h : A → M a map from any object that sends the objects and the j-cells of A, j ≤ k − 1, to chosen ones. Then h factors through H.

  *Proof.* A ×_M H → A is monic, and every cell of A lifts to it, since a cell of M is in H iff its faces of dimension ≤ k − 1 are chosen. So it is invertible on cells of every dimension, and invertible by **(cells)**. ∎

  For A := H(k′, k″) × H(k, k′) the hypothesis is closure under horizontal composition. ∎

So the statement "for every k" of which (img) looks like the case k = 0 is derived from (img), with (cells) for k ≥ 2. This answers the coordinator's question. It is not one rule exchanged for another: there is nothing to exchange.

## 2. What Theorem A gives

*Each example needs a target L in which the chosen class is a property. The first version of this section chose L badly in three of the four cases; the repairs are those of the review, §2.*

### 2.1 Relations (A19)

C is regular.
- *The first choice fails.* Monotone maps Sub(x) → Sub(y) do not determine the relation. In G-sets with x = G, Sub(x) = {∅, G}, and every non-empty relation G ⇸ G acts as the identity.
- *L.* Take the family (z, x) ↦ Sub(z × x) over Core(C) × Core(C), B its category of fibres, L := Fun(Core(C), B), and g x := (z ↦ Sub(z × x)). S is the class of the maps r ∘ –.
- The value of r ∘ – at z = x on the diagonal is r, so r ↦ (r ∘ –) is monic, and r ∘ – ≤ r′ ∘ – iff r ≤ r′. All homs are posets.

So Rel(C) := L_S.

### 2.2 Spans (C22)

- *The first choice fails.* With L built from x ↦ C/x and S the functors Σ_b a*, take C := abelian groups and b ≠ −b. The spans (1, b) and (1, −b) from x to y are not isomorphic, but Σ_b ≅ Σ_{−b} by −1 at every u → x.
- *L.* Take the family (z, x) ↦ C/(z, x) of spans z ← t → x over Core(C) × Core(C), B its category of fibres, L := Fun(C, B), and g x := (z ↦ C/(z, x)), covariant in z by composition. S is the class of the functors s ∘ – := (t ↦ t ×_x s), for spans x ← s → y. It contains the identity spans and is closed under composition, by associativity of pullbacks.

> **Proposition** (review §2.2). For every (∞,1)-category C with pullbacks, natural transformations s ∘ – ⇒ s′ ∘ – in L are the maps of spans s → s′.

*Proof.* The fibration over C that belongs to g x is the free cocartesian fibration on C/x → C. So maps and cells out of it are maps out of C/x over C. A transformation is then a natural family of maps t ×_x s → t ×_x s′ over t and y, that is, maps t ×_x s → s′ over x and y, natural in t ∈ C/x. C/x has the terminal object x, so the family is its value there: a map s → s′ over x and y. ∎ The −1 of the counterexample is not over t.

So **Span(C), with maps of spans as 2-cells, is L_S for every (∞,1)-category C with pullbacks.** *Functoriality:* for pullback-preserving functors, and for families of such C over a category T, see Theorem 1b of [`k-theory-additivity.md`](k-theory-additivity.md) §1a, of which this is the case T = ⊤. Iterated spans (D32) need chosen cells of homs that are not groupoids, and wait for §4.

### 2.3 Algebras and bimodules (C21; D33 at n = 1)

- *The first choice fails.* For a general monoidal 𝒞, being 𝒞-linear is a structure, not a property, and "preserves all colimits" quantifies over all index objects, which no rule can say.
- *L.* Take 𝒞 as an object ℂ with one point. LMod_A(𝒞) has an action of 𝒞, so it is a fibration over ℂ. Let B be the category of fibres of the family A ↦ LMod_A, and L := Fun(ℂ, B). Its arrows are 𝒞-linear functors, and its 2-cells are linear transformations.
- S is the locus of the functors that are merely M ⊗_A – for a bimodule M. The part of Eilenberg–Watts that is needed (Lurie, *Higher Algebra* Thm 4.8.4.1) is that maps M ⊗_A – ⇒ N ⊗_A – are the bimodule maps, so no quantifier over colimits occurs.

So the Morita (∞,2)-category is L_S, as a sub-object with chosen arrows and full on 2-cells. D33 for E_n-algebras in general needs §4.

### 2.4 Set homs (A21; §3.2 of the comparison)

Given K and a family H of sets with composition, take L := Fun(K, B) with B the category of fibres of the family H over K × K, so that maps are over K. (In the total object Σ_{k₀} H(k₀, k), the automorphisms of k₀ would give more cells between maps.) S is the H-equivariant maps, a property since the homs are sets. The result is the object of the sketch of §3.2 of the comparison, without the Act construction.

## 3. Realisation of a Segal family of groupoids

### 3.1 The setting

A **Segal family** is a cartesian fibration ∫X → Δ with groupoid fibres X_n whose Segal maps X_n → X₁ ×_{X₀} … ×_{X₀} X₁ are invertible. Δ is the category of fibres of the family of ordinals [n] over ℕ (`directed-classifier.md` §0). f ; g is f first.

- E := ∫_{∫X}[n]: objects (σ, i), σ ∈ X_n, i ∈ [n]; an arrow (σ, i) → (σ′, i′) is an arrow σ → σ′ over θ : [n] → [m] with θ(i) ≤ i′. W is the class with θ(i) = i′.
- **R := E[W⁻¹]**, a first structure. It is the colimit of σ ↦ [n] over ∫X (HTT 3.3.4.3), the realisation of a Segal space as an (∞,1)-category. j : X₀ → R is the inclusion at the 0-simplices.

*Why groupoid fibres.* The vertical arrows of ∫X lie over identities, so they are in W, and R inverts every cell inside the X_n. For homs that are not groupoids this R is wrong (§4). The first version of this note said otherwise in a bracket, and that was a mistake.

### 3.2 Theorem B (review §3.2)

The first version used arrows *out of* x, with final segments [i, n]. These are not functorial in (σ, i): for θ(i) < i′ no map [i, n] → [i′, m] gives the transport. The review uses arrows *into* y, with initial segments.

- **r : E → ∫X,** (σ, i) ↦ σ|_[0,i]. θ with θ(i) ≤ i′ restricts to [i] → [i′], and σ|_[0,i] = (θ|)*(σ′|_[0,i′]). So r is a functor.
- **Dec over ∫X:** ρ ↦ {ρ⁺ ∈ X_{i+1} : ρ⁺|_[0,i] = ρ, last vertex y}, cartesian by – ⋆ [0] : Δ → Δ. It is the total object of the simplicial groupoid i ↦ X_{i+1} ×_{X₀} {y}, mapped to ∫X. That map is a cartesian fibration with groupoid fibres, since a cartesian lift over Δ is cartesian over ∫X.
- **Q := r*Dec.** Q(σ, i) = {τ ∈ X_{i+1} : τ|_[0,i] = σ|_[0,i], τ_{i+1} = y} ≃ X₁(σ_i, y), by the Segal condition. Transport along θ is restriction along θ|_[i] ⋆ [0]. On W, this map [i+1] → [i′+1] sends i ↦ i′ and i + 1 ↦ i′ + 1, so it is the identity of X₁(σ_i, y), and invertible.

> **Theorem B.** Let X be a Segal family with groupoid fibres. Then Q descends to Q̄ over R, and Q̄ ≃ R ↓ y. So **Hom_R(j x, j y) ≃ X₁(x, y)**, and Core(R) is the completion of X₀.

*Proof* (review §3.2, steps 1 to 4).
- *Decode.* On Q there are two functors to E, a := (τ, i) and b := (τ, i + 1), with an arrow a → b. In R, a ≅ (σ, i) and b ≅ y by arrows of W, naturally. This gives D : Q̄ → R ↓ y, a map of cartesian fibrations.
- *Encode.* R ↓ y is the free cartesian fibration on 1_y. Let e(1_y) := s_y, the degenerate 1-simplex in Q(y, 0).
- *D ∘ e ≡ 1* at 1_y, and *e ∘ D ≡ 1*, since restriction along [i] ⋆ [0] → [i + 1] ⋆ [0] followed by the degeneracy is the identity of [i + 1].
- *Objects.* Every (σ, i) is joined by an arrow of W to (σ_i, 0), and (img) gives that R has no other objects. ∎

### 3.3 The independent reading

Asked by the coordinator to read Theorem B critically before taking it over. I tried to break it at the two places the review names, and at step 3.

1. **Descent of Q along W.** E[W⁻¹] is the pseudo pushout of E ← W ⊗ I → W, where W ⊂ [I, E] is the locus of the arrows in W, the left map is evaluation and the right one is the projection. "θ(i) = i′" is a property of an arrow, so W is a locus.
   - By (effective⁻) at ≡, a cartesian family over R is a family over E, a family over W, and an equivalence of their pullbacks to W ⊗ I.
   - Over the cylinder W ⊗ I, by (DESC-maps) at →, a family with invertible transport along I is the pullback of its end 0.
   - So a family over E with invertible transport along W descends, uniquely. Q is such a family. ✓
2. **Maps over R are maps over E.** This uses the same two steps for maps. Over W ⊗ I, a map between families with invertible transport is determined by its end 0, since h₁ ∘ t ≡ t′ ∘ h₀ with t and t′ invertible. ✓
3. **D ∘ e ≡ 1, written out.** D(s_y) is the arrow (s₀y, 0) → (s₀y, 1) of E, between these isomorphisms in R:
   - u : (y, 0) → (s₀y, 0), the inclusion of vertex 0, which identifies a with (σ, i) = (y, 0);
   - v : (y, 0) → (s₀y, 1), the inclusion of vertex 1, which identifies b with y.

   The degeneracy gives w₀ : (s₀y, 0) → (y, 0) and w₁ : (s₀y, 1) → (y, 0), both in W. The triangle (s₀y, 0) → (s₀y, 1) → (y, 0) equals w₀, since it is one arrow of ∫X. So D(s_y) = v⁻¹ ∘ w₁⁻¹ ∘ w₀ ∘ u = (w₁ ∘ v)⁻¹ ∘ (w₀ ∘ u) = 1, as w₁ ∘ v and w₀ ∘ u lie over identities of [0]. ✓
4. **e ∘ D ≡ 1, written out.** Transporting s_y back along the W-arrow (y, 0) → (τ, i + 1) gives s_{i+1}τ ∈ X_{i+2}, the simplex that repeats the last vertex. Restricting along a → b keeps the vertices 0, …, i and i + 2, and d_{i+1} s_{i+1} τ = τ. ✓

No break found. Lemma F and Lemma G (§§1.2, 1.4) were read in the same way: F is the statement that a monic map with a section is invertible, read over the pieces; G is (cells) applied to a monic map that is surjective on cells of every dimension. Both hold.

*Rules used by Theorem B:* Δ and total objects, first structures for R, (effective) at ≡ in its cartesian form with (DESC-maps), free fibrations, and (img) for the objects. No new rule is needed.

## 4. Homs that are ω-categories

This is the case of C20 (framed bicategories), D32 (iterated spans) and D33 (higher Morita categories), and of H2 beyond groupoid homs. First findings, 2026-12-23; the proof is not done.

### 4.1 Which form of composition data is "the homs of an object"

- **Cartesian (pseudo).** Inside an object, interchange is an equation (sheet §2: "a directed cell across objects and an equation inside a hom"). So the homs of an object compose by Hom(y, z) × Hom(x, y) → Hom(x, z). The data are a **Segal family of ω-categories**: a cartesian fibration ∫X → Δ with fibres X_n that are objects, X₀ a groupoid, and invertible Segal maps for ×. This is the form to realise.
- **Gray (⊗).** Composition by H(y, z) ⊗ H(x, y) → H(x, z) with directed interchangers is the shape of the ambient 𝒦 of objects and lax cells, not of an object. No object has it unless its interchangers are invertible. Then it is the cartesian form, reached by inverting the mixed cells, which (prod) does for products. So the Gray form needs no statement of its own: its realisation as an object is the realisation of its cartesian quotient.
- **Lax.** Lax functors are the row of §2.6 of the comparison, a different question.

So the statement wanted is: *a Segal family of ω-categories, with X₀ a groupoid, has an object R with Hom_R(j x, j y) ≃ X₁(x, y), and Core(R) the completion of X₀.*

### 4.2 Why the R of §3 loses the cells

R of §3 is the colimit of σ ↦ [n] over ∫X, that is, the coend ∫^n X_n × [n] with the **cartesian** weight.

Let β : f ⇒ f′ be a cell of X₁ between edges x → y. In X₁ × [1] the two composites around the square of β and 0 → 1 are both the cell (β, 0 → 1), so the square commutes. In the coend, (β, 0) and (β, 1) are identified with cells of X₀, which are invertible. So f ≅ f′. This is the inversion that the review saw in §3.1.

The weight has to be the Gray tensor. The kernel's cotensor [A, C] is the residual of ⊗: its arrows are lax squares, sheet §6. So the nerve n ↦ [[n], C] ×_{C^{n+1}} Core(C)^{n+1} is right adjoint to the coend **R := ∫^n X_n ⊗ [n]**. There, β ⊗ (0 → 1) is a square with a directed filler. Its sides at the ends are cells of X₀, so by (tensor) it is a 2-cell f ⇒ f′. R is a first structure: its entry is a map out of the total object of n ↦ X_n ⊗ [n], with cells of type ≡ for the identifications of the coend.

*The nerve is Segal for ×.* A cell of N(C)_2 is three lax naturality cells α, β, γ on the edges of [2] with a cell γ ≅ β ∗ α, which is invertible: it is the functoriality of a transformation on a composite. So N(C)_2 ≃ N(C)_1 ×_{Core C} N(C)_1, and the adjunction is between Segal families.

### 4.3 A route that fails: Theorem A′ in a category of presheaves

Let R₀ be the realisation of the fibrewise core X^≃, by Theorem B. Let Q_x be the family of §3.2 with ω-category fibres X₁(z, x), over R₀. Postcomposition gives Φ : X₁(x, y) → Fib_{R₀}(Q_x, Q_y), and evaluation at 1_x is a retraction of it. So:
- the fibrewise core of Q_x is R₀ ↓ x, by Theorem B;
- Φ is a split monomorphism.

But Theorem A′ needs Φ **monic**, and a split monomorphism of objects need not be one (⊤ → S¹). The automorphisms of Φ(h) over R₀ have components fixed by their value at 1_x. Their naturality cells along the *non-invertible* cells of X₁(z, x) are further data, which R₀ does not see. So Theorem A′ does not apply with this L. A target that sees those cells would be a category of fibrations over R itself, which is what is being built.

### 4.4 The route to try: Theorem B with the Gray weight

- **C1.** Write R := ∫^n X_n ⊗ [n] as a localisation of a total object E^⊗, as §3 writes the cartesian one as E[W⁻¹]. Show that the family Q^ω with fibres Q^ω(σ, i) = X_{i+1}(σ|_[0,i], –, y), the ω-category version of Q, descends to it. Its transport along the 2-cells β ⊗ (0 → 1) is whiskering by β, read through (tensor).
- **C2.** Show that Q^ω is free on 1_y, as in Theorem B. The decode map a → b of §3.2 is unchanged. Cells of the fibres are carried along it by the cotensor.

Both use only first structures, (effective), (tensor) and free fibrations. If C1 cannot be done with a localisation, the statement needed is descent over the coend, which is (effective) over a colimit that the kernel already forms. So I expect no new rule. Standard 14 is met in either case: the realisation gives the rows C20, D32 and D33.

### 4.5 C1 and C2: where they stand (2026-12-23, later)

*Added by "Find unbiased rules for the kernel", unread:* `segal-families-by-modules.md` proves the statement of §4.1 about homs without a coend and without Lemma T (Theorem C there). It applies Theorem A to the modules Dec^x over X. Its §5 has three points on this section: C-1, the 𝔼 below has more 2-cells than stated, so its localisation is not the coend (with a repair); C-2, the family on each piece is right; C-3, it is not the restriction of 𝔼(D).

**The coend as a localisation (C1, first half): done.** Let Simp → Δ be the cocartesian family with fibre [n], so its objects are pairs ([n], i). Put
```
𝔼 := (∫X ⊗ Simp) ×_{Δ × Δ} Δ          along ∫X ⊗ Simp → Δ ⊗ Δ → Δ × Δ and the diagonal
W := the arrows (σ → σ′ over θ cartesian, (n, i) → (m, θ i))        R := 𝔼[W⁻¹]
```
This is a limit and a first structure, so it is formed by the present rules.
- *Objects and arrows.* The objects of 𝔼 are the pairs (σ, i) with σ ∈ X_n and i ∈ [n]. Its arrows are those of E of §3.2.
- *2-cells.* A 2-cell of ∫X ⊗ Simp lies over a square of Δ × Δ with sides (θ₁, 1) and (1, θ₂). That square is in the diagonal only if θ₁ = θ₂ = 1. So the 2-cells of 𝔼 that are not composites in ∫X or Simp are exactly the squares β ⊗ (i → i′), for a vertical cell β of X_n and an arrow i → i′ of [n]. These are the cells that the cartesian E made commute (§4.2).
- *Fibres.* The fibre of 𝔼 over [n] is X_n ⊗ [n].
- *What R is.* Maps R → C are maps 𝔼 → C that invert W. Currying in the Simp factor makes these the maps of families X → N(C) over Δ (§4.2). So R is the Gray-weighted coend.

**Why Theorem B's family does not carry over.** For groupoid homs, Q was pulled back along r : (σ, i) ↦ σ|_[0,i], through ∫X. With ω-category homs this gives the wrong action on the new 2-cells. Take β : f ⇒ f′ in X₁(x, x′) and the square β ⊗ (0 → 1) in 𝔼. Its two paths from (f, 0) to (f′, 1) are:
- A, through (f′, 0);
- B, through (f, 1).

Transport of Q along A is g ↦ g ∘ f′, and along B it is g ↦ g ∘ f. But r sends A and B to isomorphic arrows of ∫X, because β is the identity at the vertex 0. So no family pulled back along r has these transports. Equivalently, Dec with ω-category fibres is not a cartesian fibration over ∫X: the lift of a vertical cell is covariant. The family has to be defined over 𝔼 itself, and the square has to act by g ∘ β.

**The family on each piece (C1, second half, part 1): done.** On the fibre X_n ⊗ [n] = X_n ⊗ (I ∨ … ∨ I):
- let P⁽ⁱ⁾ := X_n ×_{X_i} X^y_{i+1} → X_n be the extensions of σ|_[0,i] by y, with fibre X₁(σ_i, y). It is a fibration, as a pullback of X₁ → X₀ (Lemma G of `wanted-results.md` §3.2a);
- let h_i : P⁽ⁱ⁺¹⁾ → P⁽ⁱ⁾ be restriction along [i] ⋆ [0] → [i + 1] ⋆ [0]. It is a map over X_n, and **it does not preserve transport.** At β its cell is g ∘ β_{i,i+1}, which is not invertible;
- (effective⁻) at →, applied n times, glues the P⁽ⁱ⁾ along the h_i to a cartesian family over X_n ⊗ [n]. At → the gluing map may be **any** map over the base (sheet §7), so h_i is allowed. Its failure to preserve transport is exactly the action of the squares β ⊗ (i → i + 1), and that action is g ∘ β, as required.

The transitions along θ, between the piece over [n] and the piece over [m], are restrictions along θ|_[i] ⋆ [0]. On W they are invertible by the Segal condition, as in §3.2.

**Assembly (C1, second half, part 2): open.** The pieces have to be one family over 𝔼, with the coherences over composites in Δ. In §3.2 these coherences were free, because Q was a pullback of one family. Here they should come from the same source, the functoriality of X, if the family is built in one step. The natural candidate is the realisation of the décalage, and the statement it needs is:

> **Lemma T (to be proved).** Let p : D → X be a right fibration of Segal families of ω-categories: levelwise a fibration, with the squares of the last vertex maps cartesian. Then the map p̄ : 𝔼(D)[W⁻¹] → 𝔼(X)[W⁻¹] induced on realisations is a cartesian fibration, and its fibre over the 0-simplex z is D₀ ×_{X₀} {z}.

Apply it to D := Dec^y, the simplices i ↦ X_{i+1} ×_{X₀} {y}, with the restriction to [0, i]. Its fibre over z is X₁(z, y). Its restriction to each piece is the family glued above, since 𝔼(D) restricted to the fibre over [n] is the glued object of the P⁽ⁱ⁾. So Lemma T gives the family over R, and C1 is done.

*From `reviews/fibrewise-tensor-check-2026-12-23.md` §3:* Lemma 1 of `fibrewise-tensor.md` needs groupoid fibres, so it does not apply to p, whose fibres are ω-categories. ∫D ⊗ Simp → ∫X ⊗ Simp is not a base change of ∫D → ∫X. Also, the fibre of 𝔼(D) over a piece differs from the glued P-family before W is inverted (example there: X the nerve of 0 → 1 with Hom = I). So the identification with the pieces is to be made on realisations.

*What is known.* For Segal spaces, which is the groupoid case, Lemma T is the statement that right fibrations of Segal spaces realise to right fibrations: Kazhdan–Varshavsky, *Yoneda lemma for complete Segal spaces* (arXiv:1401.5656); de Brito, *Segal objects and the Grothendieck construction* (arXiv:1605.00706); Rasekh, *Yoneda lemma for simplicial spaces* (arXiv:1711.03160). It is also Theorem B's family seen from the other side. For ω-category fibres I know no reference. The proof of the groupoid case uses straightening, which the kernel does not have. Here one would use (effective⁻) at → on each skeleton, and descent along the localisation (§3.3, point 1).

**Freeness (C2): done, given C1.** Steps 1 to 4 of Theorem B use the objects (σ, i), the decode arrow a → b, and the simplicial identities. With ω-category fibres:
- the simplicial identities hold as equivalences of functors X_{i+1} → X_{i+1}, by the functoriality of X;
- the decode arrow (τ, i) → (τ, i + 1) is natural in the cells of τ, including the squares β ⊗ (i → i + 1), since its transport is h_i;
- R ↓ y is the free cartesian fibration on 1_y, and its action on a 2-cell β of R is also g ∘ β, the lax comma (`descent-from-algebras.md` §2).

So D ∘ e ≡ 1 at 1_y, by the computation of §3.3 point 3, which uses only objects and arrows, and e ∘ D ≡ 1 by point 4, read in families. Together with C1 this gives **Hom_R(j x, j y) ≃ X₁(x, y) as ω-categories**, and Core(R) is the completion of X₀, by (img).

## 5. Standard 14

- **Statement 1** is a theorem: Theorems A, A′ and A_k (§1). The sheet stays as it is. The line in §2.5 of the comparison, "a full image has too many arrows", is right, and the answer is the staged construction, not a rule.
- **Statement 2, for groupoid homs,** is a theorem: Theorem B (§3). Nothing is added.
- *Why not take "Segal families have realisations" as a rule.* It would be a rule about one shape, Δ, and would not explain iterated spans (Θ_n) or Gray-type data (cubes). For ω-category homs the question is open (§4). If something has to be added there, it should be stated for the weighted colimits that the kernel already forms, not for one shape.

## 6. Items

| Item | Owner |
|---|---|
| Theorems A, A′, A_k, Lemmas F, G and the examples of §2 | **read**: `reviews/objects-from-homs-check-2026-12-23.md`, with its corrections written in |
| Theorem B | read twice: the review, and §3.3 here |
| Homs that are ω-categories: Lemma T of §4.5, the one step left (C2 and the localisation are done) | this thread, next. If it does not move, an outbox prompt under standards 2, 11 and 12 |
| n-fold module categories for D33, and iterated spans for D32 | this thread, with §4 |
