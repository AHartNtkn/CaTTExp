# Independent reading of the diagram models, the accessibility lemma and Theorem R §4.12 (a)

*2026-12-28, ledger E11 (a) and (b). Thread "Prove the whole kernel sound". I did not write `diagram-models.md` or `accessible-with-limits.md` (PR 4270). I did not write `theorem-r-proof.md` §4.12 either, but in PR 3656 (A-2) I reworded the opening sentence of §4.12 (a); the argument is not mine. I read each proof step by step and tried to break it.*

## Verdict

- **`diagram-models.md` holds.** §1 and Theorems 3 to 7 go through as written, and so do Propositions 8 and 9. I found no gap in the mathematics. D-1 to D-3 below are corrections of wording; D-4 asks for one sentence about D; D-5 is the check of what used the old definition. Nothing proved earlier breaks. Three earlier statements were false under the old definition and are true now (H2(a) completeness, H6a, Lemma 2.3 as used), and one earlier note needs one sentence (§48 of `kernel-soundness.md`, D-5).
- **`accessible-with-limits.md` holds**, as written.
- **`theorem-r-proof.md` §4.12 (a) holds** for maps, and for cells in the gap that currying produces. Cells in the other gaps, and lists in every gap, are the known missing case (the external specification's F3), which "Complete the paper soundness proof" is writing. Nothing else is missing.

## 1. `diagram-models.md`, checked step by step

- **§1, the site.** A functor of wedges is monotone on objects because the homs a ≤ b are nonempty and the homs a > b are empty. p ⊣ j holds because the homs of S(∗)^{∨n} are ∗, so p\* = j_! (restriction along a left adjoint is left Kan extension along its right adjoint). S(yw) = y S(w): a functor θ → S(w) that jumps at i is fixed by wᵢ → w, because the other factors of θ(a, b) go to ∗. Density of W_Θ in 𝒲: 𝒲 is reflective in the flagged categories and contains W_Θ, so the canonical colimits are kept by the reflector.
- **Proposition 1**, step 3. Map(N𝔼, Z) = Map(N_Δ𝔼, UZ) by p\* ⊣ j\*. The enriched walking equivalence of Gepner–Haugseng has homs ∗, and its nerve at θ is the set of maps of objects {0, …, k} → {0, 1}, which is N𝔼(θ). So locality for N𝔼 → ∗ is their completeness.
- **Proposition 2.** Discrete presheaves are injective fibrant (a levelwise trivial cofibration is a π₀-isomorphism). See D-1.
- **Lemmas 2.1 and 2.2.** The pullback yθ ×_{NΔ[k]} NΔ[m] is represented by α\*θ: a map into it is a map θ′ → θ over a factorisation through α. The class 𝒜 is defined "for every map from the target to Δ[k]", which is what makes it closed under pushout and right cancellation, so Joyal–Tierney 3.5 applies.
- **Theorem 3.** − × NX preserves colimits in the presheaf ∞-topos, so the maps g with g × NX local form a strongly saturated class, and HTT 5.5.4.15 reduces to the generators. *(Segal)* is Lemma 2.2 at Sp[k] × X → Δ[k] × X. *(hom)*: the reduction to simplices of T is valid because pullback over the discrete NΔ[1] is a homotopy pullback; the two ends of s_A (A = ∅ and A = yw) are right. *(univalence)*: (p\*, j\*) is a Quillen pair for the injective structures, so UZ is Reedy fibrant and complete, and p\* takes CSS equivalences to local ones.
- **Theorem 4.** Step 2: the two triangles of Δ[1] × Δ[1] over the first projection are S(∗) ∨ S(w) and S(w) ∨ S(∗), glued along S(w). That gives the square with v ∘ f ≃ f′ ∘ u. Step 3 is the only use of univalence: the space of (a, a′, u) with u invertible is the space of a. Step 4: being a homotopy equivalence is a property of components, and each component of E contains a degenerate point. Step 5: the projection induces T₀ → Map(N_Δ𝔼, T) → T_{hoequiv}, which is the degeneracy onto E. So the theorem holds.
- **Corollary 4.1, Theorem 5.** Checked. See D-3 on "NK is local".
- **Theorem 6.** In the Reedy structure on □^op the degree-lowering maps out of J are the faces into J, so the matching object is the limit over proper end faces, as in Lemma 2.1 of `theorem-r-proof.md`. □ has no automorphisms (Lemma 1.1 there), so the matching category is the poset of faces. For each simplex of ∂J the faces containing it have a least element, so ∂J is the colimit of the face nerves, and Y^{N(–)} turns it into the limit. Theorem 3 at K = ∂J gives the (relative) fibration.
- **Theorem 7.** Φ(Δ[n], α) over a constant α is NΔ[n], so both fibres of M are UY, and invertible arrows lie over identities, so M is complete. Maps of correspondences over [1] with fixed restrictions are transformations of profunctors, and transformations out of Map_J are the limit over Tw(J). I checked the span example: Tw(Λ) is the zigzag id₋ → (r→e₋) ← id_r → (r→e₊) ← id₊, which gives the five-term limit as written.
- **Propositions 8 and 9.** Checked. In Proposition 9, Map(X, (A\C)_j) = Map(Lan_π π\*(A ⊗ X), C), with π : j/J → J, and (Lan_π π\*G)(k) = ⊔_{J(j,k)} G(k), since each component of (j/J)/k has a terminal object. Theorem 7 then gives the end over Tw(j/J). The other residual C/A has the same proof.

## 2. Write-ins for `diagram-models.md`

- **D-1 (Proposition 2, univalence).** "A functor 𝔼 → θ is a functor 𝔼 → [k]" is not right: j\*yθ is the nerve of the underlying category of θ, whose arrows a → b are the objects of θ(a, b), and there can be many of them. The conclusion holds: θ(a, b) = ∅ for a > b and θ(a, a) = ∗, so that category has no invertible arrow other than identities, and every functor from 𝔼 is constant. Suggested wording: "a functor from 𝔼 to the underlying category of θ is constant, since θ(a, b) is empty for a > b and θ(a, a) = ∗".
- **D-2 (§6, last paragraph).** "For an end face U and j in U, all of j/J lies in U" is true in the Λ directions only. If U fixes an 𝔼 coordinate at e, then j/J contains the whole 𝔼 factor there. The conclusion still holds: e/𝔼 has an initial object, so Tw(e/𝔼) is weakly contractible, and a diagram on 𝔼 sends every arrow to an equivalence. So the limit over Tw(j/J) is the limit over Tw(j/U). Lemma 1.2 of `theorem-r-proof.md` already argues this way, through H6a, which is now Theorem 4.
- **D-3 (§5, "NK is local").** p\*K need not be injective fibrant. Read "local" as "its fibrant replacement is a levelwise equivalence", that is, as a statement about derived mapping spaces. No step uses more than that, and Theorem 5.1 only uses that B × NĴ is local in the same sense.
- **D-4 (the model D).** Proposition 1 is stated for one 𝒲, the univalent (inductive) (∞,ω)-categories. Theorem R's scope and Proposition 9 also take 𝒱 = D. Theorems 3 to 7 hold for any small F, so either reading works, but the note should say which one D uses. One option is D as an object of Or with 𝒲 inductive: D's homs lie in 𝒲 through the inclusion, which is lax monoidal for D's tensor (the reflection of C's). The other is a separate 𝓜_or for the coinductive F, which needs W_Θ in D (gaunt objects of Θ ⊗ … have no coinductive equivalences except identities) and (G) for D. This does not affect the external specification, whose O1 and O2 are about C only.

## 3. What used the old definition (D-5)

I searched every note that names 𝓜_or or Θ^or, outside the archive.

| Where | What it used | Now |
|---|---|---|
| `theorem-r-proof.md` H2(a), Lemma 2.3, H6a | fibrant objects complete; a path is an equivalence of tuples; 𝔼 ≃ pt | false before, true now (Proposition 1, Theorem 4). Already marked there |
| `models-comparison-extensions.md` §B.3, Theorem L | (H1) yΓ discrete fibrant; (H2) spine inclusions are weak equivalences | Proposition 2. A localisation only adds weak equivalences, and yΓ is univalent-local |
| `kernel-soundness.md` §48 and §48.1 (Y_𝓕, Y_{E_D}, Y_Gl) | a fibrant object presenting the syntactic category | **one sentence needed.** Y_𝓕 (or Y_{E_D}) is fibrant in the corrected 𝓜_or, so it presents the univalent completion of the syntactic category, not the category itself. The completion is fully faithful and essentially surjective, so G = 𝓕̂(⊤, –) and the comma Gl are unchanged up to equivalence. The strict syntactic data go through the strict pullback M = 𝓕 ×_{S_L(Y_𝓕)} S_L(Y_Gl) of §27 and §49.1, which carries the syntax as data, so no step uses that equivalent syntactic objects stay distinct. The right triples Y_Gl^r (§48.1 item 2) are closed under equivalence, so they stay univalent |
| `reviews/kernel-soundness-48-check-2026-12-22.md`, Lemma A, Lemma B | "N𝔼 is locally a point" | false under the old definition; it is Theorem 4 now. Lemma B is Theorem 6 |
| `kernel-soundness.md` §57, `reviews/slot-coh-package-second-reading-2026-12-23.md` (Pair, 𝓜_pair) | the free-pair functor Or → Pair, lifted to a left Quillen functor out of 𝓜_or^proj | Pair is to be read over the univalent Or. The free-pair functor is defined on the ∞-category Or, so its lift inverts the new localising maps and descends to the corrected 𝓜_or |
| `marks-soundness.md` (𝒜_or, Nikolaus's transfer) | 𝓜_or combinatorial, cofibrations the monomorphisms | still true (Proposition 1) |
| 𝒩 and the other countermodels | not built in 𝓜_or | unaffected. A model of the kernel is complete anyway, since (con) at ≡ needs it |

## 4. `accessible-with-limits.md`

Holds as written.
- Proposition 1: an accessible ∞-category is locally small, and every object is a κ-filtered colimit of κ-compact ones. A κ-filtered diagram is nonempty, so the κ-compact objects are a small weakly initial set, and Nguyen–Raptis–Schrade 2.3.2 applies.
- Theorem 2: 𝒜_{D/} → 𝒜 creates limits (the dual of HTT 1.2.13.8). 𝒜_{D/} is the fibre of the restriction Fun(K^▹, 𝒜) → Fun(K, 𝒜), which is a categorical fibration, so the strict fibre is the right one. The point and the restriction are accessible functors, so HTT 5.4.6.6 applies.
- For the specification's P11: inserters and equifiers of accessible functors between ∞-categories are pullbacks of functor ∞-categories along accessible functors, so HTT 5.4.4.3 and 5.4.6.6 cover them. Adámek–Rosický 2.72 is the 1-categorical statement.

## 5. `theorem-r-proof.md` §4.12 (a)

- The residual formula that §4.12 (a) cites as "an end over j/J" is now proved: Proposition 9 of `diagram-models.md`, as an end over Tw(j/J).
- Currying holds in 𝒱^{(J)} for maps, because it holds in the underlying ∞-category Fun(J, U𝒱). For cells: by Proposition 9 a cell of shape w from W to A\T/B is a map w ⊗ W → A\T/B, that is A ⊗ w ⊗ W ⊗ B → T. So currying gives the cells in **one gap**, between A and the carrier. That is all §4.12 (a) proves, and it proves it correctly. Cells in the other gaps, and lists of inputs in every gap, are the case the specification lists as F3. They are being written in "Complete the paper soundness proof".
- Naturality in faces and projections: residuals commute with p\* (diagram-models §6) and with restriction to end faces (§6 with D-2). So (S-face), (S-deg), (S-contr) and the (nat) bullet transfer as stated.
- The cone on a list W₁ ⊗ … ⊗ Wₙ: ⊗ is vertexwise (Proposition 9). Holds.
