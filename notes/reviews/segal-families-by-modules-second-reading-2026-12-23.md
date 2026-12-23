# Second reading of `segal-families-by-modules.md`: Lemma Y, Theorem C, Theorem D

*2026-12-23. Thread "Check kernel derivations and decidability", at the coordinator's request (PRs 3759, 3760). Read on my own, before seeing the first reading (`segal-families-by-modules-check-2026-12-23.md`, by "Extend classifiers and fibration colimits"); §7 compares the two. It is checked against `spec/kernel-summary.md` as of today, `objects-from-homs.md` §1 (Theorems A, A′) and `directed-classifier.md` (B, Theorems 1 and 2). §5 of the note (C-1 to C-3, about another note) is not part of this reading.*

## 0. Verdict

**Lemma Y and Theorem C hold** at argument level. I found no break. Two steps are stated in one line and need a paragraph each, from rules that are on the sheet (S-1, S-2). **Theorem D holds as a plan.** Its step 1 defines C so that its row m = −1 is not N(L_X) (T-1, with a repair). Its step 4 needs the prism decomposition uniformly in k (T-2). Neither of these touches Theorem C. With Theorem C, the hom statement asked for in `objects-from-homs.md` §4.1 is derived: a Segal family of ω-categories with a groupoid of objects is the nerve, on homs and composition, of an object whose objects are merely the x.

The checks the coordinator asked for:
- **No straightening and no universe.** D^x is a pullback of ∫X along – ⋆ [0], and not a functor into a category of categories. B is built from the one family over X₀ ⊔ ⊤, as `directed-classifier.md` §4 requires. Δ itself is the classifier of the ordinals. – ⋆ [0] and – ⋆ [1] are maps Δ → Δ by its Theorem 2, since [n] ⋆ [0] is a fibration over Δ whose fibres are ordinals.
- **"Preserves cartesian arrows" is a monic condition**, where Theorem A needs one (§2).
- **Variance and side are right at every fibration** (§1). The only base with directed 2-cells is B, and there the side ◁ is the one that gives X₁(x, y) and not its reverse.

## 1. Variance and side of each fibration

| Fibration | Variance | Side | Why it is right |
|---|---|---|---|
| ∫X → Δ, ∫D^x → Δ, Z → Δ, Ĉ → Δ | cartesian | either | Δ has sets as homs, so it has no directed 2-cells. By the sheet ("Side.", §5), the two sides agree there |
| x ↦ ∫D^x over X₀, and the family F over K = X₀ ⊔ ⊤ | none | none | the base is a groupoid |
| El → B | cocartesian | ◁ | Hom_B(j k, y) ≃ Fun(F_k, El_y) with arrows acting by pushforward. This gives the direction of Lemma Y: g : x → y acts as τ ↦ τ ; g, from D^x to D^y. B has directed 2-cells (natural transformations), and at ◁ a 2-cell F ⇒ F′ acts as F(e) → F′(e). At ▷ the homs of L_X would be X₁(x, y) with the 2-cells reversed |
| L → B, (b, u) ↦ b | — | none | L is made with the arrow object for ×, which has no side |

The test in §4 (A = (I, max)) would detect the wrong side, because its hom has a non-invertible arrow.

## 2. Lemma Y, step by step

1. **ev lands in X₁(x, y).** F is over ∫X, so F(1_x) ∈ D^y_0 lies over x, and D^y_0 over x is X₁(x, y). This holds.
2. **Z → ∫D^x × X₁(x, y) is invertible.** It is fibrewise the Segal map, and it preserves cartesian arrows, since restriction along θ ⋆ [1] commutes with d_{n+2} and keeps the last edge. *S-1:* the rule used is "a fibrewise equivalence of cartesian functors is an equivalence" (B11, derived in `wanted-rows-derivations.md` §2, Theorem 1, for cocartesian functors, and over Δ the variances agree up to the dual of the base). The note should cite it. It also has to say that the map preserves cartesian arrows. Without that the criterion fails: over Δ[1], a lax square with a non-invertible 2-cell is fibrewise invertible and is not an equivalence.
3. **a and G.** d_{n+1} is over ∫X and preserves cartesian arrows. a is defined on a product, so its curry G has pseudo-natural cells, and G(β) at a non-invertible β of X₁(x, y) is the cell τ ↦ τ ; β. This holds.
4. **ev ∘ G ≡ 1.** The 2-simplex with edges 1_x and g is s₀ g, by the Segal condition, and d₁ s₀ g = g. This holds.
5. **G ∘ ev ≡ 1.** I checked s, t and ℓ against the simplicial identities. s = s_{n+1} keeps the last vertex x and d_{n+2} s_{n+1} = 1, so s τ lies over τ. t is the restriction along the face that keeps 0, …, n and the last vertex, and d_{n+1} s_{n+1} = 1, so it is cartesian from τ. ℓ is the last edge of s τ, which is s₀ x = 1_x. With the identification of F ; p′ with p (Fun_{∫X} is a fibre over p, not an equation), F(s τ) lies over τ up to a given invertible cell. Transport along it exists because ∫D^y → ∫X is fibrewise a pullback of X₁ → X₀, a map to a groupoid. Then the argument goes through.
6. **Naturality in F.** With F a map W × ∫D^x → ∫D^y, the identification at a cell of W uses the interchange of that cell with ℓ and t. That interchange is invertible only because the source is a product. So this step needs the function object for ×, as the note says. With the lax Fun it would fail, and directed-classifier.md §0 says that this Fun does not exist anyway.

**The condition of S.** A cartesian arrow over Δ is one whose vertical part (to the chosen restriction) is invertible, so Cart(∫D^y) ⊂ [⟦D¹⟧, ∫D^y] is an Inv locus. "F preserves cartesian arrows" says that Cart(∫D^x) → [⟦D¹⟧, ∫D^y] factors through Cart(∫D^y). By Lemma F of `objects-from-homs.md`, a factorisation through a monic map is a property. Over the arrows of L it is read through Hom_B(j x, j y) ≃ Fun(F_x, F_y), Theorem 1, which is an equivalence over K × K. So S is a monic family over Core((K × K) ×_{L × L} [⟦D¹⟧, L]), as §1.1 of Theorem A requires. It contains the identities and is closed under composition. Theorem A then gives Hom_{L_X}(j x, j y) ≃ Hom_S(x, y). That is the locally full sub-family, which is M(x, y) as defined in the note's §1.

## 3. Theorem C, step 2 (S-2)

"Arrows of L are triangles that commute up to ≡, and the same holds for higher cells" is the formula

Hom_{Fun(I,B)}(u, u′) ≃ Hom_B(b, b′) ×_{Hom_B(b, z′)} Hom_B(z, z′), the pullback taken up to invertible cells,

followed by the fibre at 1_z. It is not written anywhere I could find, but it follows from the sheet. A k-cell of the hom is a map out of Σ_R D_k × I. By (prod) this is Σ_R D_k ⊗ I with its mixed cells inverted. By (tensor) and (arrow), it is a k-cell α of Hom_B(b, b′), a k-cell β of Hom_B(z, z′), and an invertible (k+1)-cell α ; u′ ⇛ u ; β. The note should add this paragraph. It is also the reason why the lax slice fails, as the note says: there the (k+1)-cell is not inverted.

The rest of §3 holds: g exists (step 3), S is as in §2 above (step 4), Theorem A applies (step 5), and composition is that of X (step 6, the computation (1_x ; f) ; g ≡ f ; g, with f, g as variables). Core(L_X) is the completion of X₀, by Theorem A's remark on cells of type ≡.

## 4. The two tests

- **X a point.** X_n = ⊤, so ∫X = Δ and ∫D^x ≃ Δ. Fun_Δ(Δ, Δ) is the sections of the identity, which is ⊤, and M(x, x) = ⊤ = X₁(x, x). L_X has one object, every object is merely it, and its hom is ⊤, so L_X ≃ ⊤. Theorem D: T_k = ⊤. This holds.
- **One object, a non-invertible 2-cell.** Let A be I with the monoidal product max and unit 0, and X its nerve, X_n = Iⁿ and X₀ = ⊤. Then D_n = I^{n+1} over X_n = Iⁿ, by dropping the last coordinate, and a(τ, g) = (a₁, …, a_n, max(a_{n+1}, g)). G(0) = 1. G(1) is the map that sets the last coordinate to 1, and it preserves cartesian arrows, since restriction along θ ⋆ [0] takes the max of a final segment. The cell G(0) ⇒ G(1) has the components (ā, a_{n+1}) → (ā, 1). These are vertical and non-invertible when a_{n+1} = 0, and their naturality squares commute. Hand computation of M(x, x): there is no cell G(1) ⇒ G(0), because 1 → 0 is not an arrow of I, and the only endo-cells are identities. So M(x, x) ≃ I, with composition max, as Lemma Y says. In Theorem D, the cells of T₁ over (f, F) are those of I. Both tests pass.

## 5. Theorem D

- **T-1 (the definition of C).** Step 1 takes chains [n] ⋆ [0] → El whose last vertex lies over * and whose other vertices lie over points of X₀. This leaves the arrows b_i → j(*) of B free, so each one is any functor ∫D^{x_i} → ∫X. The row m = −1 is then the nerve of the whole slice B/j(*) on the vertices j(x), and not N(L_X). The objects of L_X are the g(x) = (j x, p_x), with p_x the projection. *Repair:* take a chain in L_X with vertices in X₀ (that is, N(L_X)_n, or a chain in L through g), and a point of El over its first vertex, at the level m. The functoriality is then as the note says. In n it comes from restricting the chain and transporting the point along the arrows of S, which are functors D^{c₀} → D^{c_i}. In m it comes from cartesian restriction, which these functors preserve. The rows of the table are then right, and so are step 2 (Δ₊ × Δ₊ minus (−1, −1) is Δ/[1], whose composite to Δ is a discrete fibration) and the Segal condition for Ĉ, because C(m, n) ≃ X_m ×_{X₀} X₁ ×_{X₀} N(L_X)_n.
- **T-2 (T is a Segal family).** "Δ[k] × Δ[1] is glued from squares along the edges {i} × [1], up to Segal conditions" is the prism decomposition, which is inner anodyne (Joyal). In the kernel it is needed for generic [k] in Δ, so as a statement over ℕ, by induction on k: Δ[k+1] × Δ[1] is Δ[k] × Δ[1] and one square glued along an edge {k} × [1], up to the Segal maps of Ĉ. T_k must also be one family over Δ. It is the function object over Δ of cartesian functors from (Δ/[k]) ×_Δ (Δ/[1]) to Ĉ, as M was. Both are plausible, and neither is written.
- **Step 4 at k = 1** holds: C(1, 0) ∋ (x, x′, x′) gives d ≡ f by the Segal condition, C(0, 1) gives d ≡ F(1_x), and the two projections of T₁ are invertible, one directly and one by Lemma Y.

## 6. Items

| Item | Owner |
|---|---|
| S-1: cite B11 and say that Z → ∫D^x × X₁ preserves cartesian arrows (§2 step 2) | "Find unbiased rules for the kernel" (the author) |
| S-2: write the hom formula for the arrow object for × (§3) | the author |
| T-1: define C from chains in L_X, not chains in El (§5) | the author |
| T-2: the prism decomposition over ℕ, and T as one family over Δ (§5) | the author |

## 7. Comparison with the first reading

The two readings were made independently and agree on every verdict.
- *T-1* is the first reading's Precision 4a: the chain has to lie in L_X, so that the arrows into * are the p_x.
- *Naturality in F* (§2 step 6) is its Precision 1, argued on the universal family M × ∫D^x → ∫D^y.
- *S-2*, the homs of L in every dimension: the first reading checks the arrows and the 2-cells and says that the rest holds "since Fun for × has pseudo cells". §3 above gives the derivation in every dimension, from (prod), (tensor) and (arrow).
- *T-2*: the first reading's Precision 4c proves the Segal condition for each k from Joyal's theorem, read at each test object. That is right in the model. In the kernel, T must be one family over Δ and the statement must hold at a generic [k], so it needs the induction over ℕ of §5. This is the one point the first reading does not raise.
- *S-1* (the citation of B11, and that the fibrewise criterion needs cartesian arrows to be preserved) is not raised there. Its Lemma Y item says "a map of cartesian fibrations", which is the needed hypothesis.
- Its Precision 3 (Theorem 1 is compatible with composition) and 4b (levels) are not in this reading, and I agree with both.

Left after both readings: S-1, S-2 and T-2 as write-ins for the author, and T-1, which the first reading has already asked for.

## 8. After PR 3781: §4 step 3 (Lemma P, Lemma Q, T as one family)

*Read at the coordinator's request. This step answers T-2.*

**Verdict.** Lemma P holds, and so does T as one family over Δ. Lemma Q's decomposition and its count hold. One step of Lemma Q is not what B11 gives (Q-1 below), and it has a repair from a derived result. With Q-1 repaired, T-2 is closed and Theorem D holds.

**Lemma P.** It holds. I checked the edge cases. If τ is empty, s(∗^r) = w ⋆ ∗^r, and F(∗^r) is the end of the edge. If r = 0, s(τ) = τ ⋆ w is a chain of W, and the formula returns F(τ). s is a functor on chains because the split point of a chain is preserved by restriction. Its uniform definition uses that w is last, so that τ ⋆ w is a chain for every τ. That is why the lemma is stated only for a last element. The inverse is the Segal inverse at w, which is natural. So the argument is that of Lemma Y, with W as a parameter.

**Lemma Q.** U = ([k] × [1]) ⋆ {b} and V = ([k] × {0}) ⋆ a ⋆ b are right: b is the top element, and only b is above a. N(Q) = N(U) ∪ N(V), with intersection N(([k] × {0}) ⋆ b). The count also holds. Z(V) = Z_{k+2} and Z(U ∩ V) = Z_{k+1}, so Z(V) is Z(U ∩ V) ×_{Z₁} Z₂ along the long edge. By Lemma P, Z(U) is G_k with an edge e, and its edge (k, 0) → b is the Segal composite of the vertical edge at k with e. The added data depend only on the image in G₀ = Z₁. The induction "cut at a vertex" over ℕ holds.

- **Q-1.** "N(Q) is fibrewise a pushout of sets, and by B11 it is the pushout as a fibration." B11 says that a map of fibrations that is fibrewise invertible is invertible. It needs two given fibrations and a map between them. What Lemma Q uses is a universal property, that maps of fibrations N(Q) → Z are pairs that agree on N(U ∩ V). To get it from B11 one would first need a pushout in fibrations over Δ whose fibres are computed fibrewise. That is a colimit of fibrations over a fixed base, and the kernel does not give it directly.
- **Repair, from a derived result.** "Contains a" is a functor ∫N(Q) → I. A restriction can drop a and cannot add it, so arrows go from chains without a to chains with a, and never back. Its fibre over 0 is ∫N(U), and its fibre over 1 is the chains containing a, all of which lie in V. By (COLL′) (`descent-and-what-it-gives.md` §6), ∫N(Q) is the collage of these two ends along its crossing arrows H. A crossing arrow σ′ → σ has σ in V and σ′ without a, so σ′ is in U ∩ V. So H lies over ∫N(U ∩ V). The same holds for ∫N(V) → I, with the same fibre over 1 and the same H. A map out of a collage is a map on each end and a cell over H ⊗ I. So maps out of ∫N(Q) are maps out of ∫N(U) and out of ∫N(V) that agree on ∫N(U ∩ V). This is the pushout property. Preserving cartesian arrows is a property, and every arrow of a collage is a composite of arrows of the ends and crossings, so it can be read on the pieces. This replaces the citation of B11. It is a paragraph, and the author should write it in.

**T as one family over Δ.** It holds, with two points to say explicitly.
- In "§3, steps 1 and 2 … in place of ∫X", the base Δ/[1] must itself be the member F_* of the family. The family over K = ℕ ⊔ {Ĉ} ⊔ {∗} is then F_k = ∫N([k] × [1]), F_Ĉ = Ĉ and F_* = Δ/[1]. Otherwise L′ has no object whose hom is Fun_{Δ/[1]}(N([k] × [1]), Ĉ): a hom into (j∗, 1) is ⊤.
- Hom_{L′}(–, Ĉ) is the free fibration of the dual variance (cartesian, arrows into Ĉ). L′ has directed 2-cells, but the family is pulled back to Δ, which has none, so the side does not matter (§1). The family E → Δ of the ∫N([k] × [1]) exists as a comma object, since a chain of [k] × [1] is a pair of monotone maps [n] → [k] and [n] → [1]. Its fibres over Core(Δ) are among the F_k, which is what Theorem 2 of `directed-classifier.md` needs.

**Items.** Q-1 and the two explicit points go to the author, "Find unbiased rules for the kernel". T-2 is closed once Q-1 is written in.
