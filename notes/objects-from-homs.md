# An object from a groupoid of objects and its homs

*2026-12-23, ledger S125, item D (`wanted-results-literature-compared.md` §2.5, §6). Thread "Extend classifiers and fibration colimits", at the coordinator's request. Argument level. **Read** (`reviews/objects-from-homs-check-2026-12-23.md`): §1 holds. The examples in §§2.1–2.3 need another L, given there, and spans then work for every (∞,1)-category C. L1 and L2 of §3 are proved there in the other variance, for homs that are groupoids (Theorem B, unread). The corrections are not yet written in here. The rules are those of `spec/kernel-summary.md` as of tonight: (tensor) and (lift→) are derived (§§6, 11), descent is the one rule (effective) (§7), and the full image is Img with (img) and (cells) (§6).*

## 0. Outcome

1. **A sub-object with chosen arrows is derived, with no new rule** (§1, Theorem A). Let L be any object, g : K → Core(L) a groupoid of objects, and S a class of arrows between them that contains the identities and is closed under composition. Then there is an object L_S → L with these properties:
   - its objects are those of K, after completion;
   - its arrows from k to k′ are the arrows of S;
   - its higher cells are all the cells of L between those arrows.

   The proof is the staged construction of the directed classifier (`directed-classifier.md` §§1, 2), with a target L in place of the family's fibres. (img) is used only at the end, for the objects.
2. **For every k, (img) at the level of objects gives the statement at level k** (§1.4, Theorem A_k). The chosen cells may be k-cells, closed under all compositions, and full above k. The proof is induction on k, with A_{k−1} applied to the homs, in families over K × K. So the "statement for every k" of which (img) is the case k = 0 is a theorem. It does not replace (img), and it adds nothing to the sheet.
3. **What this gives** (§2):
   - Rel(C) for a regular C (A19);
   - the Morita category of algebras and bimodules (C21, and D33 at n = 1), by Eilenberg–Watts (Lurie, *Higher Algebra* Thm 4.8.4.1);
   - Span(C) when C is a 1-category (C22);
   - every row with set homs (§3.2 of the comparison), now without the Act construction.

   Span(C) for an (∞,1)-category C does not follow this way. The map from span maps to natural transformations is split but need not be monic (§2.3).
4. **Realisation of a general Segal family (H2, C20, D32, E4) is not derived. It is reduced to two lemmas** (§3). Write E := ∫_{∫X} [n], whose objects are a simplex of X with a vertex, and W for its cocartesian arrows. Take R := E[W⁻¹] as the realisation. Then:
   - **L1:** the décalage family P_x exists over E, with invertible transport along W;
   - **L2:** the descended family is free on the point (x, id_x).

   Together they give Hom_R(x, y) ≃ H(x, y) by the encode–decode lemma. They also give the objects after completion, by (img).

   The literature has the theorem in ∞-categories: Ayala–Francis, *Flagged higher categories* (arXiv:1801.08973), and Gepner–Haugseng (arXiv:1312.3178) §5 for enriched homs. Neither proof uses only descent.
5. **Standard 14.** Statement 1 needs nothing new. For statement 2 I found no model of the sheet in which the realisation has the wrong homs.
   - Every model in `what-could-still-go.md` §3a, and 𝒱₁, 𝒩 and M, computes colimits of free objects as Cat_ω does. So the realisation is the one of Cat_ω there.
   - If L1 or L2 cannot be derived, the smallest statement that would give them is not a new idea. It is (effective) for a localisation of a total object, which is how the sheet already obtains the classifier B (`directed-classifier.md` §1, the last paragraph). See §4.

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
5. **m_{n+1}** is glued in the same way:
   - on K, it is composition in Hom_S, which lands in it by closure;
   - on X_n, it is m_n;
   - over the overlap, it needs a cell m_n(m_n(t, s′), s) ≡ m_n(t, s′ ∘ s), which is associativity.

   **This cell, and every higher cell the gluing needs, comes from L.** φ_n is a locally full inclusion, so maps of fibrations into T_n(k, –) form a full sub-object of the maps into Hom_L(g k, p_n –). Hence a cell between two maps into T_n is the same as a cell between their images. The images are composites in L, and (coh) gives associativity and all its coherences. This is the step at which the general case of §3 has no supply of coherences.

### 1.3 The object and its homs

Let X_∞ be the sequential colimit, with p_∞ and T_∞. Families and maps over it are given stage by stage, as in `directed-classifier.md` §1, which uses descent over ℕ.

Put e_n := g_{ρ(1_k)} : j_{n+1}(k) → i j_n(k), where ρ(1_k) ∈ T_{n+1}(k, j_{n+1} k) = Hom_S(k, k) is the unit. Let **L_S** be the localisation of X_∞ at all e_n. Then:
- p_∞ sends e_n to 1_{g k}, so it factors through a map q : L_S → L;
- transport of T along e_n is m(–, 1) ≡ 1, so T descends to L_S, by (effective) at ≡.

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
- If S contains every invertible arrow of L between objects of K and g is monic, then Core(L_S) ≃ K.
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
- φ_n is now monic, but fully faithful only above level k. Steps 4 and 5 of §1.2 need only this: maps of fibrations into a sub-family whose inclusion is monic, with Inv of the comparison above level k, are a sub-object of the maps into the ambient one, and cells between them above level k are cells in L. Cells at levels ≤ k between such maps are again chosen cells, and so lie in the image. ∎

So the statement "for every k" of which (img) looks like the case k = 0 is derived from (img) itself. This answers the coordinator's question. It is not one rule exchanged for another: there is nothing to exchange.

## 2. What Theorem A gives

### 2.1 Relations (A19)

C is regular. For a fixed small family of objects, take L := the category of fibres (`directed-classifier.md`) of the family x ↦ Sub(x) of subobject posets. Its homs are monotone maps Sub(x) → Sub(y). S is the class of maps of the form ∃_b a* for a relation x ← r → y. These contain the identities and are closed under composition, since images are stable in a regular category.
- Two relations give the same map iff they are equal. Evaluate at the top element and use the stability of images.
- 2-cells are the natural transformations, that is, pointwise ≤, which is inclusion of relations.

So Rel(C) := L_S.

### 2.2 Algebras and bimodules (C21; D33 at n = 1)

Take a groupoid of algebras A in a presentably monoidal object, and the family A ↦ LMod_A of module objects. Let L be its category of fibres. Its homs are Fun(LMod_A, LMod_B). S is the class of colimit-preserving R-linear functors, which is a property.

By Eilenberg–Watts in the ∞-categorical form, BMod_{A,B} → Fun^L(LMod_A, LMod_B) is an equivalence of ∞-categories (Lurie, *Higher Algebra* Thm 4.8.4.1). So the homs of L_S are the bimodules, with all bimodule maps. L_S is the Morita (∞,2)-category, as a sub-object with chosen arrows and full on 2-cells.

Iterating this for E_n-algebras, by Theorem A_k, is D33 in general. That needs the n-fold module categories as a family, which I have not written out.

### 2.3 Spans (C22, D32)

For a 1-category C with pullbacks:
- take L := the category of fibres of x ↦ C/x, and S := the functors Σ_b a* for spans x ← s → y;
- these compose by Beck–Chevalley, and contain the identities;
- a natural transformation Σ_b a* ⇒ Σ_{b′} a′* gives the map s → s′ obtained from its component at (s, a) after the diagonal. That component is over y by its type, and over x through the second projection.

So span maps form a retract of the natural transformations.
- **In a 1-category,** together with naturality this is enough: the transformation is determined by that component, by Yoneda in C/x applied to each u → x through u ← s ×_x u. So Span(C) is L_S, with the span maps as its 2-cells.
- **For an (∞,1)-category C,** a retract of mapping spaces need not be a sub-space (⊤ → S¹ has a retraction). So whether span maps form a full sub-object of the natural transformations is a question, and Theorem A_2 needs it. Span(C) for (∞,1)-categories C, and iterated spans (D32), are left to §3. Haugseng (arXiv:1409.0837) builds them as Segal objects.

### 2.4 Set homs (A21; §3.2 of the comparison)

Given K and a family H of sets with composition, the sketch of §3.2 of the comparison builds Act and takes a full image. With Theorem A, take L := the category of fibres of the family k ↦ H(–, k) of sets over K, and S := the H-equivariant maps. This is a property, since H has set homs. The result is the same.

## 3. Realisation of a Segal family

### 3.1 What is missing

§1.2 step 5 takes every coherence of composition from L. For a family H of homs with only a composition, there is no L. The coherences have to come from the data, and for homs that are not sets this is a Segal family: X → Δ^op, with groupoid fibres X_n and with the Segal maps X_n → X₁ ×_{X₀} … ×_{X₀} X₁ invertible. Here Δ is available: it is the category of fibres of the family of ordinals [n] over ℕ (`directed-classifier.md` §0). (For homs that are ω-categories, X_n takes values in objects, with the same condition.)

### 3.2 The realisation as a localisation

Let ∫X → Δ be the total object, the Grothendieck construction (row "the total object as a lax colimit", read). Let E := ∫_{∫X} [n]. Its objects are pairs (σ ∈ X_n, i ∈ [n]), and W is its arrows that are cocartesian over ∫X. Put **R := E[W⁻¹]**, a first structure. It is the colimit of σ ↦ ⟦Δⁿ⟧ over ∫X (HTT 3.3.4.3, as recalled in `ordinary-math.md`, checked in G4). This is also the left Kan extension along Δ → objects, which is the realisation of a Segal space as an (∞,1)-category. Let j : X₀ → R be the inclusion at the 0-simplices.

### 3.3 Encode–decode

- **L1 (the family).** For a point x of X₀, let P_x be the family over E whose fibre at (σ, i) is Dec_x(σ|_[i,n]): the simplices τ of X_{n−i+1} with τ₀ = x and d₀τ = σ|_[i,n]. By the Segal condition this is H(x, σ_i).
  - Transport along i ≤ i′ in [n] is the face map that deletes the vertices from 1 to i′ − i, that is, composition with σ_{i i′}.
  - Transport along an arrow of W is restriction along a face that keeps the first vertex, which is invertible by the Segal condition.

  *To be shown:* that this is a fibration over E, written as a total object over Δ with the mixed variance displayed. Then P_x descends to P̄_x over R, by (effective) at ≡, exactly as T descends to B in `directed-classifier.md`.
- **L2 (freeness).** P̄_x is the free fibration on the point (x, 0, s₀x). So for every fibration F over R, maps of fibrations P̄_x → F are the points of F over j(x).
  - *Sketch.* Maps over R are maps over E, since families over a localisation are a full sub-object.
  - A map P_x → F|_E is determined on the fibre over (σ, i) by its value on the generic simplex: τ is the transport of s₀x along the edge τ_{0,1} …, and then along W.
  - This is steps 1 to 3 of Theorem 1 of `directed-classifier.md`, with the simplices of X in place of the stages. Writing it uses the Segal condition at every level, and that is where the coherences come from.

With L1 and L2, Lemma 1 of `descent-and-what-it-gives.md` gives Hom_R(j x, y) ≃ P̄_x(y). So Hom_R(j x, j y) ≃ H(x, y). The objects are merely in j(X₀), by (img) as in §1.3. Core(R) is the completion of X₀, as in Rezk's completion.

*Status.* L1 is a construction with no step I expect to fail: Δ, total objects and localisations are all on the sheet or derived. L2 is the encode–decode, and it is the real work. I have not written either in full.

## 4. Standard 14

- **Statement 1** is a theorem (§1). The sheet stays as it is. The line in §2.5 of the comparison, "a full image has too many arrows", is right, and the answer is the staged construction, not a rule.
- **Statement 2.** The proof is reduced to L1 and L2, and the next step is to write them. If L2 does not go through, the statement it uses is that a family over E with invertible transport along W, which is free over E relative to W, descends to a free family over E[W⁻¹].
  - That is (effective) at ≡ for a localisation, already used for B.
  - It is also Lemma 1 of `descent-and-what-it-gives.md`.

  So I expect no new rule. A model in which the realisation has the wrong homs would have to break descent for localisations, and every known model satisfies that.
- *Why not take "Segal families have realisations" as a rule.* It would be a rule about one shape, Δ, and it would not explain the others: iterated spans need Θ_n, and Gray-type data need cubes. If something has to be added, it should be (effective) for a localisation of a total object, which covers all of them.

## 5. Items

| Item | Owner |
|---|---|
| A reading of §1, Theorem A and A_k | the coordinator is asked to name a reader |
| L1 and L2 of §3, written in full | this thread, next |
| Span(C) for (∞,1)-categories C: are span maps a sub-object of the natural transformations between pull-push functors? (§2.3) If not, spans need §3 | this thread, with §3 |
| n-fold module categories for D33, by A_k | this thread, after §3 |
