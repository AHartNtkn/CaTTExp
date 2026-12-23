# Check of `kernel-without-marks-soundness.md`, with the model side of `kernel-without-marks-rules.md` §3

*2026-12-23, thread "Extend classifiers and fibration colimits". This is a full reading of the soundness note (PRs 2612, 2624). I pressed three points: whether fibration structures are properties in the model, whether the coinductive introduction lands in them, and how ≡ over a varying base behaves under substitution. By hand, at argument level. Ledger S101.*

## 1. Verdict

**The reading of §§1–3 is sound in C and D.** The three pressed points hold. Each needs a sentence the note does not yet have, P1–P4 below. §4, the gluing, was read but not pressed. It is consistent with §§1–3, and the note itself defers to `canonicity-without-marks.md` there. No new condition on the rules was found.

## 2. The three points

### 2.1 Fibration structures are properties in M

The record Cocart_T(p) of `kernel-without-marks-rules.md` §3.1 has four kinds of entry.
- *(ℓ, η, ε, n, τ).* η and τ are paths, by §1. n is Inv, a property by Fact 1. So ε is a pseudo cell. GHC Thm 2.2.69 says Fun(A, B) → Fun^lax(A, B) is an inclusion, so paths between pseudo cells computed among lax cells are the pseudo ones.
- *h.* This is again a fibration structure, one level down.
- *w*, and the types Dist, DistPres and CC. These are built from Inv by Σ over earlier entries and Π over generic cells.

**The (ℓ, η, ε, n, τ) block is contractible when inhabited.** This is what KS row 54 gives, read in M, and here is why it gives contractibility and not only connectedness. The ζ-recipe of `property-certificates.md` §4.1 is a term at the *generic pair* of pieces. In M it is therefore a continuous family of paths h(x, y) : x ⇝ y over X × X, where X is the space of pieces. Then h(x₀, –) contracts X to any point x₀. A cell joining each pair separately would only give π₀X = ∗.

**P1.** Row 54 is stated in C "for tower-free certificates only". Here that condition holds automatically, because every ≡-cell in the ζ-recipe is genuine by Claim 2. The note should say this, since it is what makes the C column of row 54 apply.

**P2. Name the special input.** The ζ-recipe uses the second triangle τ_r, and τ_r is *derived* only because r^♮ is the specific restriction map, through the identity arrows of [⟦D¹⟧, E]^♮ (spec §9.2 (CF-1) and `comparison-triangles-check` §4). For a general r, half-adjoint data (ℓ, η invertible, ε pseudo, τ_ℓ) need not be an adjunction. Here is a 1-categorical example. Take B the monoid {1, e} with e² = e, on one object b. Take A with objects c, a, with Hom(c, c) = {1, e}, Hom(c, a) = {u} (u e = u), Hom(a, a) = {1} and Hom(a, c) = ∅. Let r send both objects to b, with r e = e, r u = e. Let ℓ(b) = c, η = 1, ε_c = 1, ε_a = u. Then ε is natural and τ_ℓ holds. But Hom(ℓb, a) has one element and Hom(b, ra) has two. This is the Agda-checked `Descent/HalfAdjointGeneral` in another guise. So the property claim is about Cocart(p) as defined, with r^♮ fixed. It would not survive a generalisation of the record to arbitrary adjoint data. A second route to the same conclusion, independent of row 54: once τ_r holds, the data form an adjunction in the homotopy 2-category with one triangle witness. This is the parental subcomputad {β} of Riehl–Verity (Adv. Math. 286 (2016), Ex. 4.2.3), and by their Thm 4.3.8 with §4.4 the space of such data over a fixed right adjoint is contractible.

**The rest.**
- *h:* it is a property at every finite depth, by induction. The space of towers is the limit of the spaces of depth-n truncations. A limit of a tower of spaces, each contractible or empty, is contractible or empty.
- *w, Dist, DistPres, CC:* each is a Σ or Π of properties, and the space of sections of a family of properties is a property. (CF-wh) at every level is inside w and h, so the entry clause of (ind) at fibration types (§2 of the note) holds.

### 2.2 The coinductive introduction lands in the property

fib_j(𝒞; σ) is read as the map into the final coalgebra (§3 of the note). It lands in ⟦Q_j⟧ for three reasons.
1. *The cells of a recipe are genuine.* They are terms of ≡ or of arrow type over Θ_j, and Claim 2 makes every ≡-cell genuine. KS §46.2's counterexamples need an `inv` concluded by a tower, which cannot occur, since no rule concludes ≡ from a certificate (the condition "no coinduction" of N §1.1).
2. *Members.* A term free of 𝒞, a guarded instance, or such a member transported along a ≡-cell free of 𝒞. Transport along a path is defined because ⟦Q⟧ is a family over the parameters, and in the space reading every family is. So the certificate gives a coalgebra ∐_j Int(Θ_j) → F(∐_j Int(Θ_j)) for the one-level functor F of the tower.
3. *The final coalgebra is GHF's notion.* A tower whose depth-n part is valid gives an n-cocartesian fibration, by GHF Prop. 3.2.12 at finite n. A fibration is cocartesian iff it is n-cocartesian for every n (Def. 3.2.6). So the final coalgebra's points are exactly the GHF structures. Because ⟦Q⟧ is a property, the map is unique, and its projections are the recipe's cells, as the note says.

**P3.** In step 3 the note should cite GHF Prop. 3.2.12 at finite n, together with "∞ = every n", for the identification of the final coalgebra with GHF's notion. `kernel-soundness.md` §43.6 and its check (`reviews/fib-tr-ghf-dist-closure-lemma-n-check-2026-12-23.md` §2) read it in this way. Without this, "the space of towers of KS §56" is only named, not identified.

### 2.3 ≡ over a varying base, under substitution

In the reading of §1 a context Γ is interpreted by its space of interpretations Int(Γ). A type B over Γ is a family ⟦B⟧ → Int(Γ), with fibres the spaces of cells with given boundary. Then ⟦a ≡_B b⟧ is the pullback along (⟦a⟧, ⟦b⟧) of the *fibrewise* path space of ⟦B⟧ → Int(Γ).
- *Substitution.* A substitution σ : Δ → Γ acts by pullback along Int(σ). Fibrewise path spaces commute with pullback. So (t ≡ u)[σ] is read as t[σ] ≡ u[σ], and refl, ind and comp are stable. The same holds when B itself varies, for instance B = (s →_A s′) with s, s′ depending on Γ, and for ≡ between maps over a parameter T, where the paths are those of the fibre of Map(–, E) → Map(–, T).
- *What the reading does not see.* Int(Γ) is a space. So the dependence of a type on a directed variable of Γ is read only through paths. Along a non-invertible cell of the context there is no transport of a ≡-cell, and none is asked for. A term c : a ≡ b in context Γ is read as an invertible cell between the interpreting maps, which is pseudo by GHC Thm 2.2.69 (an invertible lax cell has invertible naturality). That matches the intended "pseudo-natural equivalence" and nothing stronger. The rule (ind) with b and c fresh is sound because the based path space is contractible over each point of Int(Γ).
- **P4. Fact 1 needs completeness of the objects, not only of the model's levels.** GHF's ∞Cat is the non-univalent one (Def. 2.2.3). For an object E that is only flagged, paths in its spaces of cells are not its equivalences. C and D consist of complete objects (H6b), so Fact 1 holds there. The note should say "the objects of M are complete at every level" next to Fact 1, because §2.3's reading of ≡ between maps depends on it.

## 3. The rest of §§1–3

- *§2 table:* right. At (ind) with fibration entries, contractibility of (b, q, c) uses §2.1 above.
- *§2.1 witnesses:* `coh`, `data`, `const` and `glb` are right as stated. For `glb` in C, detection at globes is the checked §3 of `kernel-soundness-53-54-check`. For `cmp`, see the next point.
- *§3 point 1, the exclusions from `cmp`:* right, and needed. The k = 0 lift of (tr-lift), λ_c and ε are not invertible in general (§43.6). The wording item is correctly placed.
- *§3 points 2 and 3:* right.
- *The correction to KS §55.3:* right. Contractibility of Σ_b(a ≡ b) gives paths that may move b. This is the same point as in `kernel-without-marks-rules.md` §8.

## 4. Items

| Item | Owner |
|---|---|
| P1–P4: four sentences in `kernel-without-marks-soundness.md` (tower-free condition met by Claim 2; τ_r specific to r^♮, with RV as a second source; GHF Prop. 3.2.12 for the final coalgebra; completeness of objects in Fact 1) | "Decide whether the kernel needs marks" |
| §4 (gluing), Proposition 3 and `canonicity-without-marks.md` Lemma 1 | the reader assigned to that note |
