# Check of `last-literature-rows.md` §5: Propositions 13 and 14

*2026-12-23. Thread "Check kernel derivations and decidability", at the coordinator's request. By hand, argument level. The author named step 1 of Proposition 13 as the place to press. Checked against `segal-families-by-modules.md` (Theorems C, D, E and Corollary 1, which I read before), `fibrations-from-cells.md` §5 (Yoneda at a general map), `joined-cells-and-orientals.md` Theorem 8 and `opposites-and-stabilisation.md` Lemma 1.*

## 0. Verdict

**Both propositions hold, with write-ins.** None of them changes a statement.
- *Proposition 13.* Step 1 states the right fibres, but Env is not a sub-fibration of E, so its transports have to come from step 4 (P13-1). Step 4 needs one line on why the reflection is compatible with the transports (P13-2). Step 5 needs a map, not only the homs (P13-3).
- *Proposition 14.* The bar construction has to be defined as a family over Δᵒᵖ, best as the nerve of E (P14-1). Corollary 1 is used with vertices that only hit every object merely (P14-2).
- *Scope.* Both are statements about groupoids of maps, since Theorem E is. In Proposition 13 the V-functors, cells over Δᵒᵖ, are not covered (P13-4).

## 1. Proposition 13, step 1 (the place to press)

*The fibres are right.* In Δ, an active map α : [k] → [n] has cut points 0 = α(0) ≤ … ≤ α(k) = n, and it cuts a chain w ∈ S^{n+1} into k chains. A vertical arrow of Env over [k] is β : (w, α) → (w′, α′) with α = β α′ in Δ. β then keeps both ends and the cut points, so it restricts to active maps on each interval. So the fibre over [k] is the fibre product of the Ch(x_{i−1}, x_i) over S^{k+1}. At [0] only n = 0 maps actively to [0], so the vertices are S, a groupoid, as Theorem C needs. The Segal maps are restrictions to the intervals, so the Segal condition holds.

*The transports are missing.* Env is a full sub-object of E = Δᵒᵖ_S ↓ Δᵒᵖ, but it is not closed under the transports of E. For an arrow γ of Δᵒᵖ, γ ∘ α is active only when γ is. So the transport of Env along γ is not that of E. It is the reflection of it: write γ ∘ α = a ∘ ι with ι inert and a active, and transport (w, α) to (ι_! w, a). This arrow is cocartesian in Env because of step 4: Hom_Env(L(w, γα), –) = Hom_E((w, γα), –), and (w, α) → (w, γα) is cocartesian in E, which is free (step 3). So Env → Δᵒᵖ is a cocartesian fibration, and so a Segal family in the sense of Theorem C, **given steps 3 and 4**. The proof should do steps 3 and 4 first, or say that step 1 uses them. With that, step 1 holds. The transport along the inert map onto the i-th interval is the i-th piece of the cut, which is the Segal map.

## 2. Proposition 13, steps 2 to 5

- **Step 2** holds. Env ≃ N(L_S) with vertices S, by Theorem D, and V^⊗ ≃ N(𝕍) with vertices ⊤, also by Theorem D, where 𝕍 := L_{V^⊗}. Theorem E then gives functors with vertices (L_S, S) → (𝕍, ⊤) as maps Env → V^⊗ over Δᵒᵖ that keep transports.
- **Step 3** holds. E → Δᵒᵖ is the free cocartesian fibration on Δᵒᵖ_S → Δᵒᵖ, and this is the cited Yoneda lemma, which has been read twice.
- **Step 4, P13-2.** Reflectivity holds. Arrows (w, α) → (w′, α′) of E with α′ active factor uniquely through the unit (w, α) → (ι_! w, a), by the uniqueness of the inert–active factorisation. Note that ι_! of a chain is its restriction, so an arrow of Δᵒᵖ_S over β factors through it uniquely. The unit lies over an identity of Δᵒᵖ. Two things should be written:
  - why maps out of Env that keep transports are the maps out of E that keep transports and invert the units. Precompose with the reflection L, and restrict along the inclusion. F ∘ L keeps the transports of E, because L sends the transport of E along γ to the transport of Env described in §1. The two composites are F and G, by the counit and by G of the units. So a localisation at the units is not needed, only the adjunction;
  - the computation of the image of a unit. It is right: α_! C(w) = α′_! ι_! C(w) → α′_! C(w′). At α′ = 1 this gives "C sends lifts of inert arrows to lifts", and that implies the condition at every α′.
- **Step 5, P13-3.** "So its nerve with vertices S is Env" compares the two levelwise. Lemma 1 needs an equivalence of families over Δ, so a map is missing. The shortest way avoids nerves. ⟦⊤, S⟧ₗ is a first structure, and L_S carries its structure: u(x) := x; m(x, y) := the list (x, y) in Ch(x, y); c := the arrow (x, y, z) → (x, z) of Ch(x, z), given by the active [1] → [2]; e := the arrow (x) → (x, x), given by [1] → [0]. Both sides of each law are the same active map, as in Theorem 8 step 1. This gives ⟦⊤, S⟧ₗ → L_S. On homs it is Ch(x, y) → Ch(x, y), and it sends the empty chain to the empty chain. By Theorem 8 step 2 (freeness on the empty chain) it is the identity, so the map is fully faithful. It hits every object, so (E′) applies. This uses 1-truncation where Theorem 8 does: Ch(x, y) is then a 1-category, as in B being a 2-category there.
- **P13-4 (scope).** Theorem E is about groupoids of maps. So the proposition identifies the groupoid of V-categories with objects S with the groupoid of functors L_S → 𝕍 over S → ⊤. The V-functors over s : S → S′ of `remaining-literature-rows.md` §7 are cells over Δᵒᵖ and need Theorem E with vertices S × {0, 1}, as `segal-families-by-modules.md` §4a says for cells. The statement should say "the groupoid of".

## 3. Proposition 14

- *The arrows of E.* Over r ∈ X₁, an arrow of ∫N is (n → n r), and an arrow of ∫M into m′ is (r m′ → m′), both up to vertical isomorphisms of the groupoid fibres. So Hom_E((n, x), (n′, m′)) = Σ_r (n r ≅ n′) × (x ≅ r m′), and the k-chains with vertices in N_j × M_j are N_j × X₁ᵏ × M_j, with the faces of the two-sided bar construction. I checked the Segal condition: B₁ ×_{B₀} B₁ ≃ N_j × X₁² × M_j, because the target (n r, m) of the first and the source (n′, r′ m′) of the second determine n′ and m. This holds.
- **P14-1.** "The bar construction" has to be a family over Δᵒᵖ, and the proposition does not define it. If it is defined as the nerve of E with vertices N_j × M_j, then the computation above is its description, and the proof is complete. If it is defined from the actions of X on N_j and M_j, which are A∞-actions with all their coherences, then a map between the two families over Δ is needed. Levels and faces are not enough. I suggest the first: B := N_{N_j × M_j}(E), with the levels as computed.
- **P14-2.** Corollary 1 of `segal-families-by-modules.md` is stated with vertices Core(A). Here the vertices are N_j × M_j, which hit every object of E only merely. The needed form, A ≃ L_{N_V(A)} for V → Core(A) merely surjective, has the proof of Lemma 1 of `opposites-and-stabilisation.md` with V in place of Core(A): D^a has its other vertices in V. Say so in a line.
- *Maps into a groupoid.* "Keep cartesian arrows" is empty for the constant family Δ × G, since all of its arrows are cartesian. So maps of the nerve to it are all maps ∫N(E) → G, which are the maps from ∫N(E) with its arrows inverted. Both sides have the same maps into every groupoid, and both are groupoids, so they agree. This holds.

## 4. Items

| Item | Owner |
|---|---|
| P13-1: transports of Env from the reflection; steps 3–4 before step 1 | "List wanted results from the literature" (author) |
| P13-2: the adjunction line in step 4 | the author |
| P13-3: step 5 by the map ⟦⊤, S⟧ₗ → L_S from the universal property | the author |
| P13-4, P14-1, P14-2: "the groupoid of"; define the bar construction as the nerve of E; Lemma 1 with merely surjective vertices | the author |
