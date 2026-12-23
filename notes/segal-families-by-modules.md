# An object from a Segal family of ω-categories, by its modules

*2026-12-23, ledger S125 item D. Thread "Find unbiased rules for the kernel", at the coordinator's request, as a way around Lemma T of `objects-from-homs.md` §4.5. Argument level, **read** (`reviews/segal-families-by-modules-check-2026-12-23.md`: Theorems C and D hold, with four precisions), and now the main theorem of `objects-from-homs.md` §4.4. Uses that note's Theorem A and `directed-classifier.md` (B and its Theorem 1). f ; g is f first.*

## 0. Outcome

> **Theorem C.** Let ∫X → Δ be a Segal family of ω-categories: a cartesian fibration whose fibres X_n are objects, X₀ a groupoid, with invertible Segal maps for ×. Then there are an object L_X and j : X₀ → L_X such that Hom_{L_X}(j x, j y) ≃ X₁(x, y) as ω-categories, composition is that of X, and every object of L_X is merely some j(x).
>
> **Theorem D** (§4). X is the nerve of L_X, with all coherences.

**No Lemma T, no coend and no new rule are needed.** The proof is Theorem A for a target made from X itself: the modules D^x = {simplices with one more vertex x at the end}, with maps over X. The Yoneda lemma for modules says that maps D^x → D^y are X₁(x, y).

*What it does not give:* that L_X has the universal property of the Gray-weighted coend (§4, end). The statement asked for in `objects-from-homs.md` §4.1 is the one about homs, and Theorem C proves it.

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
- (d_{n+2}, last edge) : Z → ∫D^x × X₁(x, y) is a map of cartesian fibrations over Δ, and an equivalence on fibres by the Segal condition. So it is an equivalence.
- d_{n+1} : Z → ∫D^y forgets the vertex x. It is over ∫X and preserves cartesian arrows.

Together they are a map a : ∫D^x × X₁(x, y) → ∫D^y over ∫X, (τ, g) ↦ τ ; g. Its source is a product, so it curries to G : X₁(x, y) → M(x, y).

*ev ∘ G ≡ 1.* 1_x ; g ≡ g, by the simplicial identity d₁ s₀ = 1 and the Segal condition.

*G ∘ ev ≡ 1.* Let F be the universal point of M(x, y). Three functorial constructions on ∫D^x are used:
- s : ∫D^x → ∫D^x, τ ↦ s_{n+1}τ, over – ⋆ [0]. It repeats the vertex x, and lies over τ as a simplex of X;
- t : τ → s τ, natural in τ, cartesian over [n] ⊂ [n + 1];
- ℓ : 1_x → s τ, natural in τ, cartesian over the last vertex [0] → [n + 1].

F(s τ) ∈ D^y_{n+1} lies over the simplex τ of X_{n+1}. Since F preserves ℓ, the restriction of F(s τ) to its last edge is F(1_x). So F(s τ) is the point of Z with components (τ, F(1_x)). Since F preserves t, F(τ) is the restriction of F(s τ) that forgets x. That is a(τ, F(1_x)). All of this is natural in τ, and in F because the cells of M are pseudo. ∎

*Where the difficulty of §4.2 went.* A cell β : f ⇒ f′ of X₁(x, y) gives the cell τ ; β between the two maps. It is a cell of the function object, between maps over ∫X. No simplex coordinate i ∈ [n] occurs, so there is no square of β with 0 → 1 that could commute wrongly.

## 3. Proof of Theorem C

1. **B.** Take the groupoid K := X₀ ⊔ ⊤ with the family F_x := ∫D^x and F_* := ∫X. `directed-classifier.md` gives an object B with j : K → B and Hom_B(j k, j k′) ≃ Fun(F_k, F_k′).
2. **L.** Let L := Fun(I, B) ×_B {j(*)}, the arrows of B into j(*). The function object is the one for ×, so arrows of L are triangles that commute up to ≡, and the same holds for higher cells. So for p : ∫D^x → ∫X and p′ : ∫D^y → ∫X the homs are

   Hom_L((x, p), (y, p′)) ≃ Fun(∫D^x, ∫D^y) ×_{Fun(∫D^x, ∫X)} {p} = Fun_{∫X}(∫D^x, ∫D^y).
   
   The lax slice would not do: its cells contain a further directed cell in each dimension.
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

**1. Mixed simplices.** Let Δ₊ be Δ with [−1] = ∅ added, and X₋₁ := ⊤. D^x extends to Δ₊, by D^x_{−1} = {x}, and this changes nothing in §§1 to 3. Let B be made with these extended families, and El → B the evaluation family. For m, n ≥ −1 let C(m, n) be the object of the chains [n] ⋆ [0] → El such that
- the last vertex lies over *, the others lie over points of X₀, and the arrows between these lie in S;
- all arrows are transports, so the chain is given by its image in B and its first point;
- the points lie at the level [m] of Δ₊;
- the squares at the arrows into the last vertex are invertible, so that cells between chains are over ∫X.

These are Inv conditions and pullbacks. C is contravariant in n, as chains, and in m, because all families are cartesian over Δ₊ and all maps preserve that. So no coherence has to be written. Its values are:

| | C(m, n) |
|---|---|
| n = −1 | a point of F_* at the level m: X_m |
| m = −1 | a chain in L_X: N(L_X)_n |
| m, n ≥ 0 | a chain c in N(L_X)_n and a point of D^{c₀}_m |

**2. The collage.** Δ₊ × Δ₊ without (−1, −1) is Δ/[1], where (m, n) is the map [m] ⋆ [n] → [1]. So C has a total object over Δ, a cartesian fibration Ĉ with fibres Ĉ_k = Σ C(m, n) over m + n + 1 = k. It is a Segal family with Ĉ₀ = X₀ ⊔ X₀, because D^x_m ≃ X_m ×_{X₀} X₁(–, x).

**3. Prisms.** Let T_k be the object of maps of the simplicial set Δ[k] × Δ[1] to Ĉ over Δ[1], such that each edge {i} × [1] is the point 1_x of C(0, 0) = Σ_{x, y} X₁(x, y), for the vertex x at (i, 0). It is a limit, contravariant in k. Restriction to the two ends gives maps of families over Δ

X ← T → N(L_X).

**4. Both are invertible.** Δ[k] × Δ[1] is glued from the squares Δ[1] × Δ[1] along edges {i} × [1], up to Segal conditions, so T is a Segal family. All three have X₀ at k = 0. So k = 1 is enough. A point of T₁ consists of f ∈ X₁(x, x′), F ∈ M(x, x′), a diagonal d ∈ X₁(x, x′) and two triangles:
- in C(1, 0): a point of D^{x′}₁ with sides f and 1_{x′}. It is determined by f, and gives d ≡ f;
- in C(0, 1): the chain F with first point 1_x. It gives d ≡ F(1_x).

So T₁ is the object of pairs (f, F) with f ≡ F(1_x). Its projection to F is invertible, and its projection to f is invertible by Lemma Y. ∎

**What stays open.** Is L_X the Gray-weighted coend of X? By Theorem D this asks whether functors A → A′ are the maps N(A) → N(A′) over Δ, for objects A and A′ with chosen groupoids of objects. It is a question about nerves only, and nothing in this note or in the rows C20, D32, D33 uses it.

## 5. On §4.5 of `objects-from-homs.md`

Theorem C does not use these points. They matter if the coend is taken up again for its universal property.

- **C-1. 𝔼 is not the localisation it says.** The note argues that a square of ∫X ⊗ Simp over θ₁, θ₂ is in the diagonal only if θ₁ = θ₂ = 1. But the pullback of homs asks only that the *composite* path lies over some (θ, θ), not that its corners do. Take f : σ → σ′ and g : (n, i) → (m, j), both over the same θ ≠ 1. The two paths, f first and g first, both lie over (θ, θ), and the 2-cell between them lies over an identity. So it is in 𝔼. It is not invertible, already for X = ⊤, and inverting W does not invert it. In the same way the fibre over [n] contains paths through another [m], since 1 = (face ; degeneracy) in Δ. So it is not X_n ⊗ [n].
- *A repair.* The Gray coend is the colimit of X_m ⊗ [n] over the twisted arrow category Tw(Δ), θ : [n] → [m]. Let X° → Δ^op be the cocartesian form of X. In X° ⊗ Simp invert the squares in which one of the two arrows is cocartesian. What is left over ([m], [n]) should be X_m ⊗ [n], because a square of f and g then reduces to the square of their vertical parts, which lies in one fibre. Pull this back along Tw(Δ) → Δ^op × Δ, which is a fibration with groupoid fibres, and invert the cocartesian arrows. The statement on the fibres needs a proof.
- **C-2. The glued family on each piece is right.** P⁽ⁱ⁾ depends on σ only through σ_i, transport in P⁽ⁱ⁾ along β is the identity, and h_i is g ↦ g ∘ σ_{i,i+1}. Its cell at β is g ∘ β, which (effective⁻) at → allows.
- **C-3. But it is not the restriction of 𝔼(D).** With D = Dec^y, the fibre of D_n ⊗ [n] → X_n ⊗ [n] over (σ, i) is D_n over σ, which is X₁(σ_n, y) for *every* i. The glued family has X₁(σ_i, y). They agree only at i = n, and after localisation if Lemma T holds. So Lemma T would not be an assembly of the pieces P⁽ⁱ⁾ as they stand.

## 6. Items

| Item | Owner |
|---|---|
| Independent reading of Theorems C and D, above all Lemma Y, step 2 of §3 and step 1 of §4 | done, `reviews/segal-families-by-modules-check-2026-12-23.md` |
| Is the nerve fully faithful (end of §4)? Then L_X is the coend | "Find unbiased rules for the kernel", low priority |
| C-1 to C-3 | written into `objects-from-homs.md` §4.5 |
