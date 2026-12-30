# Certificates give properties: the general argument, for every mark on the fixed list

*2026-12-23, by "Prove the whole kernel sound", for ledger S97 (c). This replaces the sketch of `property-certificates.md` §3. Argument level, **unchecked**. It covers the present kernel (marks as judgments) and the kernel without marks (fibration structures as types), in C, D and the gluing Gl. The model side for the kernel without marks was done independently in `reviews/kernel-without-marks-soundness-check-2026-12-23.md` §2.1 (PR 2645), and it agrees with §§2–3 below. Read with that check's P2: the argument is about the specific map r^♮, not about adjoint data in general.*

## 0. Statement

> **Theorem P.** Let M be C, D or Gl, and Q one of `inv`, `ps`, `cocart`, `cart`, `dist`, `dist-pres`, `cc`. For every object T of M and every subject s over T, the space Ev_Q(s) of Q-evidence for s in M is contractible or empty. The same holds uniformly, as a family over the space of subjects. That is, the map Ev_Q → Subj_Q is (−1)-truncated.

Here is where each consumer needs it:
- FULL at Q needs the uniform form, so that Full is a sub-object.
- (CYL-ind) at `cocart` and `cart` needs it to compare no evidence (spec §3.9).
- The kernel without marks needs it for the entry clause of (ind) at the five fibration types, and to have the fibration structures as types with trivial ≡.

## 1. What evidence is in each model

- **`inv`** is read as the model's own invertibility: inductive in C, coinductive in D, and in both components in Gl. This is a property by definition. In the present kernel, the *soundness* of the rules that produce `inv` evidence in C is a separate question, answered in KS §§46, 53 under (No Inv templates). Theorem P does not depend on it. In the kernel without marks, Inv(t) is the fibre of j, a property by Fact 1 (`kernel-without-marks-soundness.md` §1).
- **`ps`** is a ∀-family of `inv` on naturality cells. **`dist`** is a family of `inv` on comparisons with the lifts, recursively through the hom fibrations. **`dist-pres`** is a ∀-clause concluding `dist`. **`cc`** is a family of `inv` on mixed cells.
- **`cocart`** at p : E → X is a tower. Write Ev⁰(p) for the (CF-1) block (ℓ^♮, η, ε^♮ with its naturality cells, τ_ℓ), where η, τ_ℓ and the naturality cells are `inv`. Then, at depth n + 1: (CF-hom), the `cart` evidence of the fibred hom map p_{x,y} at the generic pair; and (CF-wh), `dist-pres` of the whiskering maps. **`cart`** is the mirror.

The semantic reading of a coinductive mark is the final coalgebra of its clause functor F on families of spaces over subjects (KS §56, and its check V1–V4). F is built from Σ over spaces that do not depend on the argument, from Π over the generic pair and generic triple, and from pullback. It therefore preserves limits of ω^op-sequences, so

    Ev_Q(s) ≃ lim_n Ev_Q^{≤n}(s),

where Ev^{≤n} is the depth-n truncation, the terminal sequence of F. This is the coinduction, read semantically. It is also Gepner–Heine's: p is cocartesian iff it is n-cocartesian for all n (Def. 3.2.6, Prop. 3.2.12).

## 2. The proof

**Step 1, the base properties.** `inv` is a property by §1. `ps` and `cc` are Π-families of `inv`, and the space of sections of a family of properties is a property. In Gl, a cell is invertible iff both of its components are. That needs the direction "both ⇒ glued" (`reviews/canonicity-without-marks-check-2026-12-23.md` §3: the core preserves the pullbacks forming the homs). So the same holds in Gl.

**Step 2, the (CF-1) block at the specific map.** Fix p and r := r^♮ : [⟦D¹⟧, E]^♮ → (p ↓ X)^♮. Let X₀(p) := Ev⁰(p), the space of (ℓ, η, ε, τ_ℓ) with the `inv` parts read as in Step 1.

*Claim.* X₀(p) is contractible or empty.

*Proof.* Two facts are used.
- **The derived second triangle.** Because r is the specific restriction map, τ_r : rε ∘ ηr ≅ 1 is derived from τ_ℓ through the identity arrows of [⟦D¹⟧, E]^♮ (spec §9.2 (CF-1); `reviews/comparison-triangles-check-2026-12-22.md` §4; Agda shadow `Descent/HalfAdjointCF1`). For a general r it is false. PR 2645 P2 gives the example, and so does the Agda-checked `Descent/HalfAdjointGeneral`. *This is the only place where the specific map enters, and it is necessary.*
- **The ζ-recipe is uniform.** `property-certificates.md` §4.1 builds ζ_ℓ, ζ_ε and (ζ_η, ζ_τ) as one term over the generic pair of pieces, using τ_r from the first fact. Every cell it uses is a premise `inv`, a naturality cell of ε or ε′, or has η or η′ as a factor of dimension ≥ 1. All of these are invertible in M: the first two by Step 1, the third by (INV-fac), which is sound in every model. The fibre of Φ is a pseudo pullback of an equivalence, hence contractible. So in M, ζ is a continuous family h(x, y) : x ⇝ y of paths over X₀ × X₀.

Now if x₀ ∈ X₀, then h(x₀, –) is a homotopy from the constant map at x₀ to id_{X₀}, so X₀ is contractible. A cell for each pair separately would give only π₀X₀ = ∗. This is why the certificate must be uniform. The same holds for `cart`, by §4.2 there, with the derived triangle cr ∘ ru ≅ 1. ∎

*A second route*, independent of the recipe (PR 2645 P2). With τ_r, the data are an adjunction in the homotopy 2-category with one triangle witness, which is the parental subcomputad {β} of Riehl–Verity (Adv. Math. 286 (2016), Ex. 4.2.3). By their Thm 4.3.8 and §4.4, the space of such data over a fixed right adjoint r is contractible when inhabited. In C this needs the Riehl–Verity theorem in Loubaton's (∞,ω)-setting. That is standard for the homotopy 2-category of an (∞,2)-truncation, but I have not seen it stated for C. The recipe route needs nothing of the kind, so it is the route of record.

**Step 3, induction on depth, for `cocart` and `cart` together.** For every n and every p,

    Ev^{≤n+1}_{cocart}(p) ≃ Σ_{e₀ ∈ X₀(p)} ( Π_{x,y} Ev^{≤n}_{cart}(p_{x,y}) × W^{≤n}(p, e₀) ),

and dually. Here W^{≤n} is (CF-wh) up to depth n: `dist-pres` of the whiskering maps, which is a Π-family of `dist`, which is a family of `inv` on comparisons with lifts taken from e₀ and from the deeper evidence. The fibred hom map p_{x,y} is formed from p alone, given at the generic pair and pulled back, not chosen again (spec §9.2 (CF-hom)). So its own r^♮ is again the specific restriction map, and Step 2 applies to it.

By induction on n, simultaneously for both marks and all p:
- n = 0 is Step 2.
- The step: Π of properties is a property; W^{≤n} is a property by Step 1; and a Σ of a family of properties over a property is a property. W depends on e₀, but that does not matter, since X₀(p) is contractible or empty.

**Step 4, the limit.** Ev_Q(p) ≃ lim_n Ev_Q^{≤n}(p) by §1. A limit of spaces that are each contractible or empty is contractible or empty: (−1)-truncated objects are closed under limits. If some stage is empty the limit is empty. Otherwise every stage is contractible, and so is the limit. ∎ for `cocart` and `cart`.

**Step 5, `dist` and `dist-pres`** at full depth. They are families of `inv` indexed by the cells of all levels, each defined relative to the lifts of a fibration structure. Given the structure, they are properties by Step 1. Their truncations form a tower of properties, so Step 4 applies. Relative to the structure is enough, since the structure is unique by Steps 3–4.

**Step 6, uniformity.** Every step holds over a generalised subject: a map T → Subj, with the generic pair pulled back along it. Steps 2–5 are then statements about fibres over T, and the recipe is a term, so it is natural in T. Hence Ev_Q → Subj_Q is (−1)-truncated. For FULL in a diagram over J, the test is taken over j/J (`property-certificates.md` §4.1, last paragraph), which is again a generalised subject.

**Corrections from the check** (`reviews/certificates-give-properties-check-2026-12-23.md`, PR 2666). That check found Theorem P holds, with three fixes:
- **R1.** p_{x,y} is a fibration over the parameter T = E × E, so Step 2 at depth ≥ 1 needs τ_r for the *relative* restriction map into [⟦D¹⟧, Hom]_T^♮. The derivation uses only vertical identity arrows, so it goes through *read over T*. Its sources state it at the point base.
- **R2.** W also depends on the hom evidence. So Step 3 reads Σ_{e₀ ∈ X₀(p)} Σ_{e_h ∈ Ev^{≤n}_{cart}(p_{x,y}/T)} W^{≤n}(p, e₀, e_h), where e_h is evidence for one fibration over T, not a Π over points.
- **R3.** dist-pres has Dist(χ) as the domain of its Π, so as written F is contravariant there. Read Dist in F independently of the evidence, either as Gepner–Heine's cocartesian cells or as dist relative to any evidence ((EI), `former-certificates.md` §9.2). Then F is built from Σ, Π and evaluation over fixed spaces, and it preserves the limit.

## 3. The models one by one

- **D.** Steps 1–6 as written. The coinductive invertibility of D enters only in Step 1.
- **C.** Steps 1–6 as written. Note what is *not* used: no evidence tower is read as an invertible cell. The `inv` entries of the tower are read as C-invertibility in Step 1, and the final coalgebra is a limit of properties in Step 4. So the restriction in the old sketch, "C only for certificates without towers" (scope of `property-certificates.md` §3 and KS §46.1), is not needed for Theorem P. KS §46.1 concerns the soundness of (S-conj) at tower *evidence for `inv`*, which is a different question.
- **Gl** (the plain comma C ↓ G, or the right-map gluing; the argument does not care which). A glued piece of Q-evidence is a syntactic piece with a displayed piece over it. Glued Ev_Q(s) is then Σ_{e° ∈ Ev°_Q(s°)} Ev′_Q(s′; e°).
  - *Syntactic side.* In the present kernel, marks are judgments, so Ev° is a proposition by construction: a piece of evidence is derivable or it is not. Distinct evidence terms are identified in E_D, which is what (CYL-ind)'s refusal to compare evidence means. In the kernel without marks, Ev° is the realization in E_D of the type Q(p°). It is a property because of the entry clause of (ind) together with Claim 3.1 of `kernel-without-marks-rules.md`, which syntactically joins two families of adjoint data by the same recipe.
  - *Displayed side.* Ev′ is the Q-structure on the displayed p′ over the realization of p°. It is a property by the C case, since it is computed in C (`canonicity-without-marks.md` §5, clause (Q)).
  - A Σ of a family of properties over a property is a property.

## 4. The other marks of the list, and what is excluded

- **`inv`, `ps`, `cc`**: Step 1.
- **`dist`, `dist-pres`**: Step 5.
- **`cocart`, `cart`**: Steps 2–4.
- **Object marks and gap marks** are not on the fixed list as schemes. They are properties by `object-mark-certificates.md` (Lemma M for `mix`), and nothing here is needed for them.
- **What would break Theorem P:** an evidence block whose cells are not all forced by the specific map. Examples are a free τ_r, or a CF-1 block for a general r. A proof-relevant clause would break it too, such as "∃ Z : ⋆" (`property-certificates.md` §4). The fixed list has neither. So a new mark added by the extension `archive/declared-marks-extension.md` needs its own Step 2, and the format of §2 there (uniform ζ) is what it must supply.

## 5. What a check should read first

1. Step 2: that every cell of the §4.1 recipe is invertible in C by Step 1 and (INV-fac) alone, with no `inv` concluded from a tower.
2. Step 3: that the fibred hom map's r^♮ is again the specific restriction map, so the derived triangle is available at every depth. This is spec §9.2's "given at the generic pair and pulled back, not chosen again".
3. §1: that the clause functor preserves ω^op-limits, with (CF-wh)'s ∀-clauses at the generic triple.
