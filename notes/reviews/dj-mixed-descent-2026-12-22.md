# Review: DESC-mix derived from DESC-univ (`dj-over-l.md` §16)

Independent check, 2026-12-22, of `notes/dj-over-l.md` §16 (PR 1209), which is offered as an in-house derivation of R2 in `reviews/lax-straightening-round2-verification-2026-12-22.md`.

**Verdict.**
- **Steps 2–3 are correct, but they prove less than the theorem states.** They show that maps over S are compatible families of maps over the cylinders. That is universality of colimits plus their universal property. They do not identify θ_h with R2's comparison, and that identification is the content of R2 (M1).
- **Step 1 is right for edges. The higher-dimensional version in "Owed (i)" has the wrong pieces** (M2).
- **The Gray-square paragraph reaches the right conclusion for an unclear reason** (M3).
- **The "recovers DESC_{k+1} for cocartesian θ" bullet is circular as written** (M4).

## Step 1 (cylinder presentation)

- **Edges: correct.** For an unmarked edge h : x → y, colim^μ γ contains (γ(x) ⊗ ⟦D¹⟧) ⊔_{γ(x) ⊗ {1}} γ(y), glued through γ(h) (round 2, Response 1 §3). This is an ordinary pushout in V, and homotopy-invariant, so "pseudo pushout" is fine.
- **M2: higher variables need a different piece.**
  - *What goes wrong.* For an unmarked k-variable h : s ⇒ t between cells x → y with k ≥ 2, "γ(x) ⊗ ⟦Dᵏ⟧ glued along γ(x) ⊗ ∂⟦Dᵏ⟧" does not type-check in general. The far vertex γ(x) ⊗ {1} must go to γ(y) by one map, but γ(s) and γ(t) differ, and γ(h) is a cell between them.
  - *The right piece* is the cylinder on the cone, γ(x) ⊗ (1 ⋆ D^{k−1}). Its far face γ(x) ⊗ D^{k−1} is glued to γ(y) through γ's action on h, a map γ(x) × D^{k−1} → γ(y) precomposed with ⊗ → ×. Its cone faces go to the lower cylinders.
  - *Source.* Loubaton gives exactly this shape for the cartesian lax colimit over [b, 1]: Ex. 4.2.3.12, laxcolim_{[b,1]^♭} f ≃ A × (1 ⋆^{co} b) ⊔_{A × b} B. The Gray version replaces × by ⊗ on the cone. Take the orientation of the join from conventions.md.
  - *Special case.* γ(x) ⊗ ⟦Dᵏ⟧ is the case where γ(h) is an identity cell, obtained by collapsing the far face. For k = 1, 1 ⋆ D⁰ = D¹, so edges are unaffected.

## Steps 2–3: correct, but M1

- **What steps 2–3 do prove.** By DESC-univ (or Col Thm 4.7.3), E is the colimit of its restrictions to the pieces. Maps, and cells E ⊗ Dᵏ → E′ (− ⊗ Dᵏ is cocontinuous), over S are then compatible families over the pieces. This is true.
- **M1: θ_h is not yet R2's comparison.** Over an edge, θ_h is a map E|_{C_h} → E′|_{C_h} over C_h = γ(x) ⊗ ⟦D¹⟧. Saying that it *is* a map (γ(x) ⊗ D¹) ×_{γ(x)} E_x → h*E′_y over γ(x) with the given ends ("read through the collage") needs two more facts:
  - (a) **Mixed relative G₁-tot.** E|_{C_h} ≃ ((γ(x) ⊗ D¹) ×_{γ(x)} E_x) ⊔_{E_x × {1}} h*E_y over γ(x) ⊗ D¹. This is the relative collage with the *pullback* cylinder. It is not the cartesian one, which fails by round 2 (d), and not the Gray one.
  - (b) A **freeness** statement turning maps over C_h out of the first summand into maps over γ(x) into h*E′_y.

  Neither follows from DESC-univ. Together they are one-edge all-map descent over a Gray cylinder with a directed piece, which is exactly the problem.
- **Where R2 got it from.** R2 did not need (a) or (b): it used straightening, Response 1 (1)–(2) at K = 1 (sections of S ×_{U×U} O(I, U)). So §16 as written reduces R2 to its own one-edge case. It does not derive R2 from DESC-univ.
- **The fix.** Either (i) state DESC-mix with θ_h as the datum, a map over the cylinder, which steps 2–3 do prove, and cite R2 for the comparison form; or (ii) prove (a) and (b) in house. (a) can be checked against the triangle: with point fibres it gives (I ⊗ I) ⊔_I 1 = S. For (b) I see no route from DESC alone.

## Consistency paragraph

- **M3 (Gray square).** With a point piece, C_h = ⟦D¹⟧ = S and E|_{C_h} = E, so §16's θ_h is the whole map over S. In §16's own form the Gray square is therefore excluded trivially: the universal Gray cocone is descent data, not a map over S. The reason that carries over to the comparison form is the fibre direction. (1 ⊗ D¹) ×_1 E_x = D¹ × E_x, so the comparison must be a map out of the **cartesian** cylinder D¹ × I with the given ends. The universal Gray cocone needs I ⊗ D¹ (`Descent/GraySquare`). "A cell, not a map out of the cylinder pullback" should say this. R2's comparisons are also cells, namely arrows of L(γ(x), U).
- **Triangle.** 8 = 8: agreed. It is the right finite instance for standard 9 ("Owed (iii)").
- **M4 (circularity).** "When θ is cocartesian, θ_h is determined by θ_x, θ_y and an invertible comparison (DJ_L over the cylinder, as in §15 step 2)" is one-edge (D-cc). DJ_L does not apply to E|_{C_h}, which is not a lax slice. §15 step 2 used (D-cc) itself, so this bullet assumes what it recovers. It can be fixed: given (a) and (b), a cocartesian θ_h corresponds to a comparison that is invertible as an arrow of L(γ(x), U), and invertible arrows of L are those of the cartesian hom (round-2 review, R2). With that, the restriction clause is a special case.

## Disposition

M1 (state what steps 2–3 prove; cite R2 or prove (a) and (b)), M2 (cone cylinders for k ≥ 2), M3 (wording) and M4 go to the author thread (S59).
