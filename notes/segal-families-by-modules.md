# An object from a Segal family of ω-categories, by its modules

*2026-12-23, ledger S125 item D. Thread "Find unbiased rules for the kernel", at the coordinator's request, as a way around Lemma T of `objects-from-homs.md` §4.5. Argument level, **read twice** (`reviews/segal-families-by-modules-check-2026-12-23.md`, `reviews/segal-families-by-modules-second-reading-2026-12-23.md`: Theorems C and D hold, with corrections that are written in here). §4a was added later: found by two threads independently, and Corollary 2 there is read (holds given Proposition 4 of `opposites-and-stabilisation.md`). Theorem C is now the main theorem of `objects-from-homs.md` §4.4. Uses that note's Theorem A and `directed-classifier.md` (B and its Theorem 1). f ; g is f first.*

## 0. Outcome

> **Theorem C.** Let ∫X → Δ be a Segal family of ω-categories: a cartesian fibration whose fibres X_n are objects, X₀ a groupoid, with invertible Segal maps for ×. Then there are an object L_X and j : X₀ → L_X such that Hom_{L_X}(j x, j y) ≃ X₁(x, y) as ω-categories, composition is that of X, and every object of L_X is merely some j(x).
>
> **Theorem D** (§4). X is the nerve of L_X, with all coherences.
>
> **Theorem E** (§4a; Theorem 3 of `objects-from-their-squares.md`). Functors L_X → C are the maps X → N(C) over Δ. So the nerve is fully faithful, and L_X is the realisation of X.

**No Lemma T, no coend and no new rule are needed.** The proof is Theorem A for a target made from X itself: the modules D^x = {simplices with one more vertex x at the end}, with maps over X. The Yoneda lemma for modules says that maps D^x → D^y are X₁(x, y).

*Universal property.* Theorem C gives L_X by its homs. That L_X is also the Gray-weighted coend of X is Corollary 1 of §4a. The statement asked for in `objects-from-homs.md` §4.1 is the one about homs, and Theorem C proves it.

*The idea in relation to §4.3 there.* That section embeds X in fibrations over R₀, the realisation of the cores. This fails because R₀ does not see the cells of the homs. It says that a target which sees them would be fibrations over R itself. There is a third choice: **fibrations over X, before any realisation.** They see all cells, and X is given.

## 1. Modules

For x in X₀ let **D^x → ∫X** be the décalage: the fibre over [n] is D^x_n := {τ ∈ X_{n+1} : τ_{n+1} = x}, and the map to X_n forgets the last vertex. Its total object ∫D^x is the pullback of ∫X along – ⋆ [0] : Δ → Δ, restricted to the last vertex x. So ∫D^x → Δ is a cartesian fibration, and ∫D^x → ∫X preserves cartesian arrows. It depends on x in the groupoid X₀ as a family.

By the Segal condition D^x_n ≃ X_n ×_{X₀} X₁(–, x), along the last vertex of X_n.

**M(x, y)** is the full sub-object of Fun_{∫X}(∫D^x, ∫D^y) on the maps that preserve arrows cartesian over Δ. Here
- Fun is the function object for ×, so the mixed cells are invertible;
- Fun_{∫X} is the fibre of Fun(∫D^x, ∫D^y) → Fun(∫D^x, ∫X) over the projection, so all cells are over ∫X;
- "preserves cartesian arrows" is an Inv condition, so it is a property of the map.

## 2. The Yoneda lemma

> **Lemma Y.** ev : M(x, y) → X₁(x, y), F ↦ F(1_x), is an equivalence. Here 1_x ∈ D^x_0 is the degenerate edge at x.

*The inverse.* Let Z be the object of pairs ([n], ω) with ω ∈ X_{n+2}, ω_{n+1} = x and ω_{n+2} = y. It is cartesian over Δ, by – ⋆ [1].
- (d_{n+2}, last edge) : Z → ∫D^x × X₁(x, y) preserves cartesian arrows, since restriction along θ ⋆ [1] commutes with d_{n+2} and keeps the last edge. On fibres it is a Segal map. So it is an equivalence, by B11: *a fibrewise equivalence that preserves cartesian arrows is an equivalence* (`wanted-rows-derivations.md` §2, Theorem 1). Without "preserves cartesian arrows" this is false: over [1], a lax square with a non-invertible 2-cell can be fibrewise invertible.
- d_{n+1} : Z → ∫D^y forgets the vertex x. It is over ∫X and preserves cartesian arrows.

Together they are a map a : ∫D^x × X₁(x, y) → ∫D^y over ∫X, (τ, g) ↦ τ ; g. Its source is a product, so it curries to G : X₁(x, y) → M(x, y).

*ev ∘ G ≡ 1.* 1_x ; g ≡ g, by the simplicial identity d₁ s₀ = 1 and the Segal condition.

*G ∘ ev ≡ 1.* Let F be the universal point of M(x, y). Three functorial constructions on ∫D^x are used:
- s : ∫D^x → ∫D^x, τ ↦ s_{n+1}τ, over – ⋆ [0]. It repeats the vertex x, and lies over τ as a simplex of X;
- t : τ → s τ, natural in τ, cartesian over [n] ⊂ [n + 1];
- ℓ : 1_x → s τ, natural in τ, cartesian over the last vertex [0] → [n + 1].

F(s τ) ∈ D^y_{n+1} lies over the simplex τ of X_{n+1}. Since F preserves ℓ, the restriction of F(s τ) to its last edge is F(1_x). So F(s τ) is the point of Z with components (τ, F(1_x)). Since F preserves t, F(τ) is the restriction of F(s τ) that forgets x. That is a(τ, F(1_x)). All of this is natural in τ.

*Naturality in F.* Let F be the universal family M × ∫D^x → ∫D^y. It preserves cartesian arrows in the second variable, and its source is a product, so the squares of a cell of M with t and ℓ are invertible. So F(–, τ) → F(–, s τ) and F(–, 1_x) → F(–, s τ) are natural in M, and cartesian. Hence the cell G ∘ ev ≡ 1 is one between functors on M. ∎

*Where the difficulty of §4.2 went.* A cell β : f ⇒ f′ of X₁(x, y) gives the cell τ ; β between the two maps. It is a cell of the function object, between maps over ∫X. No simplex coordinate i ∈ [n] occurs, so there is no square of β with 0 → 1 that could commute wrongly.

## 3. Proof of Theorem C

1. **B.** Take the groupoid K := X₀ ⊔ ⊤ with the family F_x := ∫D^x and F_* := ∫X. `directed-classifier.md` gives an object B with j : K → B and Hom_B(j k, j k′) ≃ Fun(F_k, F_k′).
2. **L.** Let L := Fun(I, B) ×_B {j(*)}, the arrows of B into j(*). The function object is the one for ×, so arrows of L are triangles that commute up to ≡, and the same holds for higher cells. So for p : ∫D^x → ∫X and p′ : ∫D^y → ∫X the homs are

   Hom_L((x, p), (y, p′)) ≃ Fun(∫D^x, ∫D^y) ×_{Fun(∫D^x, ∫X)} {p} = Fun_{∫X}(∫D^x, ∫D^y).
   
   *In every dimension.* For arrows u : b → z and u′ : b′ → z′ of B,

   Hom_{Fun(I,B)}(u, u′) ≃ Hom_B(b, b′) ×_{Hom_B(b, z′)} Hom_B(z, z′), with the pullback up to invertible cells.

   Indeed a k-cell on the left is a map out of (ΣD_k) × I with given ends, for the disk D_k. By (prod) this is (ΣD_k) ⊗ I with its mixed cells inverted. By (tensor) and (arrow), such a map is a k-cell α of Hom_B(b, b′), a k-cell β of Hom_B(z, z′) and an invertible cell α ; u′ ≅ u ; β one dimension higher. The fibre at β = 1_z is Hom_L. In the lax slice the last cell is directed, so that slice would not do.

   *Composition.* Theorem 1 of `directed-classifier.md` sends f to f · ρ(1), and transport along a composite is the composite of the transports. So Hom_B(j k, j k′) ≃ Fun(F_k, F_k′) is compatible with composition. Steps 4 and 5 use this.
3. **g : X₀ → Core(L)**, x ↦ (x, D^x → ∫X). It exists because D^x is a family over X₀.
4. **S** is the locus of the arrows that preserve cartesian arrows over Δ. It contains the identities and is closed under composition. By definition Hom_S(x, y) = M(x, y), with all higher cells between the chosen maps.
5. **Theorem A** of `objects-from-homs.md` gives L_X := L_S with Hom_{L_X}(j x, j y) ≃ M(x, y), and every object merely some j(x). By Lemma Y, M(x, y) ≃ X₁(x, y).
6. **Composition.** Under Lemma Y, f and g go to τ ↦ τ ; f and τ ↦ τ ; g. The composite has the value (1_x ; f) ; g ≡ f ; g at 1_x. The same computation holds for f and g as variables, so it is an equivalence between maps X₁(x, y) × X₁(y, z) → X₁(x, z). ∎

**Core.** By Theorem A, the cells of type ≡ from j x to j y are the invertible arrows of L_X, that is, the edges f ∈ X₁(x, y) that are invertible in X. So Core(L_X) is the completion of X₀, and it is X₀ when X is complete.

**Rules used.** First and last structures, Inv entries, (effective) in B and in Theorem A, (img), Δ with total objects and fibrewise invertibility over Δ. No universe is used: B is made from the one family over X₀ ⊔ ⊤.

**Groupoid homs.** Theorem B of `objects-from-homs.md` is about another object, the realisation E[W⁻¹], and says more there: a universal property. For the homs alone Theorem C contains that case.

## 4. X is the nerve of L_X

Theorem C identifies homs and composition. This section adds the coherences. For an object A with X₀ → Core(A), let N(A)_n be the object of functors [n] → A with vertices in X₀, that is, [[n], A] ×_{A^{n+1}} X₀^{n+1}. Its cells are lax squares, and N(A)_n ≃ N(A)₁ ×_{X₀} … ×_{X₀} N(A)₁ (`objects-from-homs.md` §4.2).

> **Theorem D.** X ≃ N(L_X), as families over Δ.

A direct map X → N(L_X) would again need the assembly of §4.5 there. The proof uses a bimodule in place of a map.

**1. Mixed simplices.** Let Δ₊ be Δ with [−1] = ∅ added, and X₋₁ := ⊤. D^x extends to Δ₊, by D^x_{−1} = {x}, and this changes nothing in §§1 to 3. Let L_X be made with these extended families. For m ≥ −1 and n ≥ 0, let C(m, n) be the object of pairs of
- a chain c in N(L_X)_n. So its vertices are the g(x) = (j x, p_x), with p_x the projection to ∫X₊, and its arrows lie in S;
- a point p of the evaluation family at c₀, whose image in Δ₊ is [m]. That is, p ∈ D^{c₀}_m.

For n = −1 put C(m, −1) := X_m, the points of ∫X₊ at the level m.
- *In n:* restrict the chain, and transport p along its arrows. For the map to n = −1, apply p_{c₀}.
- *In m:* cartesian restriction of p. The arrows of the chain and the p_x lie over ∫X₊, so over Δ₊, and preserve cartesian arrows. So the two actions commute.

All of these are transports in one family, the evaluation family over the slice, so no coherence has to be written. The values are:

| | C(m, n) |
|---|---|
| n = −1 | X_m |
| m = −1 | N(L_X)_n |
| m, n ≥ 0 | a chain c in N(L_X)_n and a point of D^{c₀}_m |

**2. The collage.** Δ₊ × Δ₊ without (−1, −1) is Δ/[1], where (m, n) is the map [m] ⋆ [n] → [1]. So C has a total object over Δ, a cartesian fibration Ĉ with fibres Ĉ_k = Σ C(m, n) over m + n + 1 = k. It is a Segal family with Ĉ₀ = X₀ ⊔ X₀, because C(m, n) ≃ X_m ×_{X₀} C(0, 0) ×_{X₀} N(L_X)_n.

**3. Prisms.** For a finite poset W let N(W) → Δ be the family of its chains, a cartesian fibration with sets as fibres. For a Segal family Z write Z(W) for the object of maps N(W) → Z over Δ that preserve cartesian arrows. So Z([n]) ≃ Z_n, since the identity of [n] is the last object of N([n]) = Δ/[n].

T_k is the object of the points of Ĉ([k] × [1]) over Δ/[1] whose value at each edge {i} × [1] is the point 1_x of C(0, 0) = Σ_{x, y} X₁(x, y), for the vertex x at (i, 0).

*T is one family over Δ.* The N([k] × [1]) → Δ/[1] form one family over [k] ∈ Δ, covariant in [k]. It exists as a comma object, since a chain of [k] × [1] is a pair of monotone maps [n] → [k] and [n] → [1]. Apply §3, steps 1 and 2, to the family over ℕ ⊔ {Ĉ} ⊔ {∗} with F_k := ∫N([k] × [1]), F_Ĉ := Ĉ and F_* := Δ/[1]. So the base Δ/[1] is itself a member of the family, in the place that ∫X has in §3. This gives an object L′ with Hom_{L′}([k], Ĉ) = Fun_{Δ/[1]}(N([k] × [1]), Ĉ). By Theorem 2 of `directed-classifier.md` the family is a map Δ → L′. Pull back along it the free fibration Hom_{L′}(–, Ĉ) of the arrows into Ĉ, which is cartesian. L′ has directed 2-cells, but Δ has none, so after the pullback the side does not matter. T is the part of this on the maps that preserve cartesian arrows, with the condition on the edges {i} × [1]. Restriction along the two ends [k] → [k] × [1] gives maps of families over Δ

X ← T → N(L_X).

*T is a Segal family.* This is shown at a variable k, without an induction over the simplices of the prism.

> **Lemma P.** Let W be a finite poset with a last element w, and W ⋆ {∗} the poset with one more element at the end. For every Segal family Z, restriction gives Z(W ⋆ {∗}) ≃ Z(W) ×_{Z₀} Z₁, with the edge w → ∗ on the right.

*Proof.* The argument is that of Lemma Y. A chain of W ⋆ {∗} is τ ⋆ ∗^r, with τ a chain of W and ∗ repeated r times. Let s insert w: s(τ ⋆ ∗^r) := τ ⋆ w ⋆ ∗^r. This is a functor on the chains, over the map that adds one point between the two parts, and τ ⋆ ∗^r → s(τ ⋆ ∗^r) is natural and cartesian. Let F be a point of Z(W ⋆ {∗}).
- F(s(τ ⋆ ∗^r)) is cut at the vertex w. By the Segal condition it is given by its two parts, F(τ ⋆ w) and F(w ⋆ ∗^r). The first is a value of F on W. The second is the restriction of the edge F(w → ∗) along the map to [1].
- F(τ ⋆ ∗^r) is the restriction of F(s(τ ⋆ ∗^r)) that forgets w.

So F is given by its restriction to W and the edge w → ∗, by one formula. The same formula defines an F from a point of the right side, and it returns that point: on a chain of W, forgetting w in F(τ ⋆ w) gives F(τ), and on the edge w → ∗ the inserted w is a repetition. ∎

> **Lemma Q.** For a Segal family Z put G_k := Z([k] × [1]). Then G_{k+1} ≃ G_k ×_{G₀} G₁, by restriction to [k] × [1] and {k, k + 1} × [1].

*Proof.* Let Q := [k + 1] × [1], a := (k + 1, 0) and b := (k + 1, 1).
- A chain of Q that does not contain a is a chain of U := ([k] × [1]) ⋆ {b}. A chain that contains a lies in V := ([k] × {0}) ⋆ a ⋆ b, which is an ordinal, since only b is above a. So N(Q) is the union of N(U) and N(V), with intersection N(([k] × {0}) ⋆ b). Both parts are closed under restriction, and membership is decidable.
- *∫N(Q) is the pushout of ∫N(U) and ∫N(V) along ∫N(U ∩ V).* "Contains a" is a functor ∫N(Q) → I, since a restriction can drop a and cannot add it. Its fibre at 0 is ∫N(U). Its fibre at 1 is the object E₁ of the chains that contain a, all of which lie in V. By (COLL′) (`descent-and-what-it-gives.md` §6), ∫N(Q) is the collage of ∫N(U) and E₁ along its crossing arrows H. A crossing arrow τ → τ′ has τ′ in V, so its restriction τ is in V too, and it does not contain a. So H → ∫N(U) goes through ∫N(U ∩ V). In the same way ∫N(V) is the collage of ∫N(U ∩ V) and E₁ along the same H. A map out of a collage is a map on each end with a cell over H. So maps out of ∫N(Q) are pairs of maps out of ∫N(U) and ∫N(V) that agree on ∫N(U ∩ V). Preserving cartesian arrows is a property that can be read on the pieces. Hence Z(Q) ≃ Z(U) ×_{Z(U ∩ V)} Z(V).
- By Lemma P, with last element (k, 1), Z(U) is G_k with an edge e : (k, 1) → b.
- Cut V and U ∩ V at the vertex (k, 0). Then Z(V) is Z(U ∩ V) with a triangle on (k, 0), a, b whose long edge is the edge (k, 0) → b.

So a point of G_{k+1} is a point of G_k, an edge e : (k, 1) → b, and a triangle on (k, 0), a, b whose long edge is the composite of the vertical edge at k with e. The data added to G_k depend only on its vertical edge at k, that is, on its image in G₀. At k = 0 the same description gives G₁ from G₀. ∎

The condition on the edges {i} × [1] is a condition on each side, so T_{k+1} ≃ T_k ×_{T₀} T₁. "Cut at a vertex", Z_{a+b} ≃ Z_a ×_{Z₀} Z_b, is the Segal condition for variable a and b, by induction on b in ℕ.

**4. Both are invertible.** All three families are Segal, and have X₀ at k = 0. So, by induction on k in ℕ and B11, k = 1 is enough. A point of T₁ consists of f ∈ X₁(x, x′), F ∈ M(x, x′), a diagonal d ∈ X₁(x, x′) and two triangles:
- in C(1, 0): a point of D^{x′}₁ with sides f and 1_{x′}. It is determined by f, and gives d ≡ f;
- in C(0, 1): the chain F with first point 1_x. It gives d ≡ F(1_x).

So T₁ is the object of pairs (f, F) with f ≡ F(1_x). Its projection to F is invertible, and its projection to f is invertible by Lemma Y. ∎

## 4a. The nerve is fully faithful

*2026-12-23, later.* Here an object A comes with a map X₀ → Core(A) from a groupoid such that every object is merely in its image, and N(A) is the nerve with vertices in X₀. A **functor with vertices** (A, X₀) → (A′, X₀′) is a functor A → A′ with a map X₀ → X₀′ and a cell of type ≡ making the square commute. For X₀′ = Core(A′) this is just a functor. For X₀ = X₀′ = ⊤ it is a pointed functor.

> **Theorem E.** f ↦ N(f) is an equivalence from the groupoid of functors with vertices (A, X₀) → (A′, X₀′) to the groupoid of maps N(A) → N(A′) over Δ that preserve cartesian arrows.

This is the case of a groupoid of vertices in **Theorem 3 of `objects-from-their-squares.md`**, by "Check the strict inner interchange proof". That theorem allows an (∞,1)-category of vertices, and its proof is the one to read. I found the case above at the same time, without knowing of it, and by the same route:
1. From Φ : X → X′ form the family K(m, n) := X_m ×_{X′_m} X′_{[m] ⋆ [n]} over Δ/[1], a pullback, so that no coherence is written.
2. Take M := L_K by Theorem C. The point 1_{Φ x} is a universal arrow from x to the full image of X₀′. So that image has a reflection r, and f := r restricted to the image of X₀.
3. N(f) ≡ Φ. There it is read off from the chain [p] ⋆ [p] → [p]. I used that the prisms with universal vertical edges form a family T ≃ X (Lemma Q), of which N(f) and Φ are both the other end.
4. The functor of N(f) is f, by comparing the nerve of the collage of f with K.

The whole of that note is read since, and holds (`reviews/objects-from-their-squares-check-2026-12-23.md`).

> **Corollary 1 (L_X is the realisation; Corollary 8 there).** For every Segal family X with X₀ a groupoid, and every object C, functors L_X → C are the same as maps X → N(C) over Δ, with vertices of N(C) in Core(C).

*Proof.* X ≃ N(L_X) by Theorem D. Apply Theorem E with X₀′ = Core(C). ∎ This is the universal property of the Gray-weighted coend of `objects-from-homs.md` §4.2. So L_X is that coend, and when the homs are groupoids it is E[W⁻¹] of Theorem B there. It was reached without writing the coend as a localisation.

> **Corollary 2 (stabilisation on maps).** Let k ≥ n + 2, and let Z₁, Z₂ be k-tuply monoidal n-categories with deloopings Z₁′, Z₂′. Then Ω gives an equivalence from pointed maps Z₁′ → Z₂′ to pointed maps Z₁ → Z₂.

*Proof.* By Theorem E with vertices ⊤, pointed maps Z₁′ → Z₂′ are maps of simplicial objects X¹ → X² with X^i as in step 2 of Theorem 5 of `opposites-and-stabilisation.md`. There X¹_m is the sum of copies of Z₁ over the non-constant maps [m] → [1], by Proposition 4. So X¹ is freely generated by Z₁ at level 1, among simplicial objects that are 0 at level 0. Maps X¹ → X² are then pointed maps Z₁ → X²₁ = Z₂, by the value at level 1. ∎ This uses Proposition 4 for Y := powers of Z₂.

*What is not claimed.* Theorem E is about groupoids of maps. A directed cell between maps of nerves over Δ fixes the vertices, so it is not a general natural transformation. Those are functors out of A × I, to which Theorem E applies with vertices X₀ × {0, 1}.

## 4b. In families over an (∞,1)-category

*2026-12-23, later. **Read** (`reviews/segal-families-theorem-f-check-2026-12-23.md`: holds, with F-1 to F-3, written in here).* Theorems C to E hold with a groupoid of parameters. The parameters may also form a category.

> **Theorem F.** Let T be an (∞,1)-category, and X → T × Δ a family over T, of either variance, such that each X_t → Δ is a Segal family with a groupoid X_{t,0} of vertices, **and the transports along arrows of T preserve arrows cartesian over Δ**. Then there is a family 𝓛 over T, of the same variance, with a map of families X_{–,0} → 𝓛, such that X is the fibrewise nerve of 𝓛 with vertices in X_{–,0}. In particular 𝓛_t ≃ L_{X_t}. Maps X → X′ over T × Δ that preserve transport over T and cartesian arrows over Δ are the same as maps 𝓛 → 𝓛′ of families over T with maps of the vertices.

*The hypothesis on transports* does not follow from the others (F-1). For T = [1], glue X₀ and X₁ along any map φ : X₀ → X₁ over Δ. The result is cartesian over Δ, but φ need not preserve cartesian arrows. The hypothesis holds if X is a family over T × Δ that is cartesian over the product, or a functor of both variables: then the two kinds of transport commute.

*Proof.* Let K := Core(T).
- B″ is the (∞,1)-category with objects t in K and with the maps X_t → X_{t′} over Δ that preserve cartesian arrows. It is made from the family of the X_t over K as in §3, steps 1, 2 and 4, and then cut down to its underlying (∞,1)-category.
- B′ is the (∞,1)-category with objects t in K and with the functors with vertices from (L_{X_t}, X_{t,0}) to (L_{X_{t′}}, X_{t′,0}). It is made from the family of the maps X_{t,0} → L_{X_t} over K, which is Theorem C with K as parameters: classify the sources and the targets, and take the full image of these maps in Fun(I, B), with Fun for ×. It is also cut down to its underlying (∞,1)-category (F-2), since Theorem E is about groupoids of maps.
- The nerve, formed fibrewise in the evaluation family over B′, is a functor B′ → B″. It is fully faithful by Theorem E and hits every object by Theorem D. So it is an equivalence.

*X is a map T → B″* (F-3). Let L be the slice of the classifier over Δ, and S the class of the maps that preserve cartesian arrows, so that B″ is the underlying (∞,1)-category of L_S.
- By Theorem 2 of `directed-classifier.md`, X with its map to Δ is a map T → L.
- L_S → L is monic. On homs it is, by Theorem A. On cores it is because every invertible map over Δ preserves cartesian arrows, so L_S and L have the same invertible arrows between the objects of L_S. (That K → Core(L) is not monic does not matter: Core(L_S) is its image.)
- So T ×_L L_S → T is monic. By the hypothesis every arrow of T lifts to it, every object does, and the higher cells do because S is full on them. So it is invertible, by (cells), and X factors through L_S.

The nerve functor B′ → B″ exists for the same reason: N(f) preserves cartesian arrows.

The lift of X to B′ is 𝓛 with its vertices. For cartesian families over T the classifiers are taken with (effective⁻) in place of (effective). For maps, take B′ and B″ for the family over K ⊔ K of the fibres of X and of X′. ∎

T is an (∞,1)-category because Theorem E is about groupoids of maps. The first use is `en-algebras-and-additivity.md`, Theorem 2.

## 5. On §4.5 of `objects-from-homs.md`

Theorem C does not use these points. They matter if the coend is taken up again for its universal property.

- **C-1. 𝔼 is not the localisation it says.** The note argues that a square of ∫X ⊗ Simp over θ₁, θ₂ is in the diagonal only if θ₁ = θ₂ = 1. But the pullback of homs asks only that the *composite* path lies over some (θ, θ), not that its corners do. Take f : σ → σ′ and g : (n, i) → (m, j), both over the same θ ≠ 1. The two paths, f first and g first, both lie over (θ, θ), and the 2-cell between them lies over an identity. So it is in 𝔼. It is not invertible, already for X = ⊤, and inverting W does not invert it. In the same way the fibre over [n] contains paths through another [m], since 1 = (face ; degeneracy) in Δ. So it is not X_n ⊗ [n].
- *A repair.* The Gray coend is the colimit of X_m ⊗ [n] over the twisted arrow category Tw(Δ), θ : [n] → [m]. Let X° → Δ^op be the cocartesian form of X. In X° ⊗ Simp invert the squares in which one of the two arrows is cocartesian. What is left over ([m], [n]) should be X_m ⊗ [n], because a square of f and g then reduces to the square of their vertical parts, which lies in one fibre. Pull this back along Tw(Δ) → Δ^op × Δ, which is a fibration with groupoid fibres, and invert the cocartesian arrows. The statement on the fibres needs a proof.
- **C-2. The glued family on each piece is right.** P⁽ⁱ⁾ depends on σ only through σ_i, transport in P⁽ⁱ⁾ along β is the identity, and h_i is g ↦ g ∘ σ_{i,i+1}. Its cell at β is g ∘ β, which (effective⁻) at → allows.
- **C-3. But it is not the restriction of 𝔼(D).** With D = Dec^y, the fibre of D_n ⊗ [n] → X_n ⊗ [n] over (σ, i) is D_n over σ, which is X₁(σ_n, y) for *every* i. The glued family has X₁(σ_i, y). They agree only at i = n, and after localisation if Lemma T holds. So Lemma T would not be an assembly of the pieces P⁽ⁱ⁾ as they stand.

## 6. Items

| Item | Owner |
|---|---|
| Theorem C, Lemma Y, and §4 without step 3 | read twice, with S-1, S-2, T-1 and the precisions written in |
| §4 step 3 (T-2): Lemmas P and Q, and T as one family over Δ | read (§8 of the second reading), with its Q-1 and two further points written in |
| Is the nerve fully faithful? | yes, Theorem 3 of `objects-from-their-squares.md`, read: `reviews/objects-from-their-squares-check-2026-12-23.md` |
| Theorem F of §4b, families over an (∞,1)-category | read, with F-1 to F-3 written in. F-3 is by a shorter argument than the reader's, that L_S → L is monic |
| Corollary 2 of §4a, stabilisation on maps | **read** (`reviews/opposites-and-stabilisation-check-2026-12-23.md` §3a): holds, with Proposition 4 there read in its new form (§5 of that review) |
| C-1 to C-3 | written into `objects-from-homs.md` §4.5 |
