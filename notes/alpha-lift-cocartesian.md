# The α-lift is cocartesian, in the kernel (N3)

> **Reading path:** For the older Fib(X). With Fib(X) by lifts ([`fibrations-by-lifts.md`](fibrations-by-lifts.md)), N3 is the entry j, and [`fib-two-forms-agree.md`](fib-two-forms-agree.md) carries this proof over.

*2026-12-23, "Extend classifiers and fibration colimits". Argument level. **Checked:** `reviews/alpha-lift-cocartesian-check-2026-12-23.md`, no errors; its precisions R1–R7 are applied below. This is input N3 of `universality-carry-over.md`: K's (5) = (tr-lift⁺) from the repaired data of a fibration (`reviews/cocart-as-comma-algebras-check-2026-12-23.md` §3).*

## 0. Answer

**Yes, at every dimension at once, from (α, a, Inv(α·ρ)) and invertible cells only.**
- The proof is not by induction on the level. It shows that composition with the lift is an equivalence of **hom objects**, with an explicit inverse and two invertible cells. Every level comes from that one equivalence.
- The parameterised form K needs, over a parameter W and lax families, is the same argument in 𝒦(W, –).
- The argument does *not* give the "full sense" hom clause (CF-hom), that the hom maps are cartesian fibrations. That clause is where Gepner–Heine's level-by-level step and the unwritten connection computation of the check's §3 come in. Nothing in K uses it, so N3 does not need it.

## 1. Data and notation

- p : E → X, and T := E ×_X [I, X] is the lax comma. A 1-cell (u, g, φ) : (e, f) → (e′, f′) has φ : g f ⇒ f′ · pu.
- η e = (e, 1_{pe}).
- α : T → E is a map over X: o : p α ≡ cod.
- a : α η ≡ 1, over X: t : p·a ≡ o·η (R1). The comparison c below, "Φ lies over h" and the 3-cell Ξ of Step 1 all use t.
- ρ : 1_T ⇒ η α is built from α, a and the connection square. Its component at (e, f) is the 1-cell (ℓ_f, 1_x, 1) : (e, f) → (α(e, f), 1), with
      ℓ_f := α(1_e, f, conn) ∘ a⁻¹ : e → f_!e := α(e, f), over f.
- **Inv(α·ρ)**: the cell α·ρ : α ⇒ α η α is invertible as a cell, components and naturality cells included.

Write Hom for hom objects. Hom_X(pe, pe″) ×^≡ Hom_X(x, pe″) means the pullback with an identification (≡) in Hom_X(pe, pe″). Its points are (u, h, φ) with u : e → e″ and φ : h f ≡ pu.

## 2. The lemma

> **Lemma.** For every (e, f : pe → x) and every e″,
>
>     P : Hom_E(f_!e, e″) → Hom_E(e, e″) ×^≡_{Hom_X(pe, pe″)} Hom_X(x, pe″),    v ↦ (v ℓ_f, pv, c),
>
> is an equivalence, where c is the coherence p(v ℓ_f) ≡ pv ∘ f. So ℓ_f is cocartesian at every level.

*Inverse.* Φ(u, h, φ) := a_{e″} ∘ α(u, h, |φ|). Here (u, h, |φ|) : (e, f) → η e″ is a 1-cell of T. Φ lies over h, by o and t.

**Step 1: P Φ ≅ 1.**
- The composite (u, h, |φ|) ∘ (1_e, f, conn) is a 1-cell η e → η e″ of the form (u, h f, |φ|).
- The pair (1_u, φ) is a 2-cell (u, hf, |φ|) ⇒ (u, pu, 1) = η u of T. Its compatibility condition is a unit coherence.
- *Shape input (R3).* 2-cells of T between 1-cells into η e″ are (μ, ν, a 3-cell relating the fillers): the presentation of ⟦D²⟧ ⊗ ⟦D¹⟧ with its ends collapsed, the Steiner quotient cited as F6 in `universality-carry-over.md` §4 (GH Cor. 2.3.24). It is used once, at the generic point.
- *Invertible (R2).* By the cotensor rule for families: a cell of [⟦D¹⟧, X] is invertible iff its two ends and its filler are. Here the ends are 1_u and φ, an ≡, and the filler is a unit coherence. This is a rule about families, not a test at points.
- Applying α and conjugating by a gives Φ(u, h, φ) ∘ ℓ_f ≅ a α(η u) a⁻¹ ≅ u. The last step is the naturality cell of a at u, which is invertible because a is.
- The base image of this cell is cod(1_u, φ) = φ, up to o and t: that gives the 3-cell Ξ making it an identification *in the pullback* Q.
- *Natural (R2).* The cell is built at the generic point q : Q, so it is a cell of 𝒦(Q, Q) and its naturality cells along Q's arrows (μ, ν, Ξ) come with it. They are invertible because Ξ is: **this is where Q must be the pseudo pullback.** With the lax pullback the lemma is false already for p = 1_X (check §1).

**Step 2: Φ P ≅ (– ∘ σ) with σ invertible.**
- By the coherence of composition in T, (v ℓ_f, pv, c) ≅ η v ∘ ρ_{(e,f)}.
- So Φ(P v) ≅ a α(η v) α(ρ_{(e,f)}) ≅ v ∘ σ, where σ := a_{f_!e} ∘ (α·ρ)_{(e,f)}. The middle step is again the naturality cell of a at v.
- σ is invertible by Inv(α·ρ) and a. Both identifications are natural in v. The naturality cells of α·ρ are needed here, and Inv(α·ρ) supplies them.

**Conclusion.** PΦ ≅ 1 makes Φ a right inverse of P, and (– ∘ σ⁻¹) ∘ Φ is a left inverse by Step 2. A map with both is an equivalence (R7). ∎

## 3. What K uses, from the lemma

- **(5) = (tr-lift⁺), over a parameter W and for lax families.** This is the lemma *in context W* (R4): it is a derivation in an arbitrary context, so it is stable under substitution, and lax families are cells in context W. [D¹, –] in context W is computed by (W ⊗ V) ⊗ D¹ = W ⊗ (V ⊗ D¹), with the context on the left of ⊗. (With the context on the right it would compare W ⊗ D¹ with D¹ ⊗ W and fail.)
  - "w : m ⇒ e′ over v" and "h : e ⇒ e′ over v u" are the fibres of the two sides over v ∈ Hom_X(x, pe′), for lax v and u.
  - P is a map over Hom_X(x, pe″), so it is an equivalence on each fibre, comparisons included.
  - Stability under substitution: everything is composition with α.
- **(tr-cc).** ℓ_{1} = α(1, 1, conn) ∘ a⁻¹, and for the identity the connection is the identity, so ℓ_1 ≅ a⁻¹, which is invertible.
- **(tr-comp), and distinguished cells closed under composition.** Cocartesian cells in the lemma's sense compose, formally, from the hom equivalences. Also ℓ_{gf} ≅ α(1, g, 1) ∘ ℓ_f by functoriality of α and the invertible 2-cell (1, g, 1) ∘ (1, f, conn_f) ≅ (1, gf, conn_{gf}) of T, a coherence between degenerate squares (R5).
- **The cartesian variance (K §2).** The same lemma for the opposite comma, *where its dual algebra exists* (R6). It does for the comma projections, which are all K uses (`universality-carry-over.md` §1).

## 4. Which of Gepner–Heine's steps need more

The ω note (`cocart-as-comma-algebras.md` §3) proves "algebra ⇒ fibration in the full sense" by restricting α to the hom maps and recursing (GH Thm 4.4.3). The recursion is needed only for (CF-hom), that each Hom_E(e, e″) → Hom_X(pe, pe″) is a cartesian fibration. It relies on the claim "the connection square restricts on homs to the connection of the next level", which is not written out (check §3). The lemma above needs neither. So:

| Clause | From (α, a, Inv(α·ρ)) alone? |
|---|---|
| (CF-1) at every level, i.e. ℓ_f cocartesian (N3) | **yes**, this note |
| (CF-wh), whiskering preserves | yes for whiskers of ℓ, by functoriality of α |
| (CF-hom), the hom maps are cartesian fibrations | needs the hom-level connection computation; not needed by K |

**If (CF-hom) is wanted later**, the finite condition that would give it without recursion is the same data one level down, stated once over T: an algebra structure for the hom map, given as α restricted along Hom_T → Hom_E with its own unit and Inv. By the check's §3 it should follow from Inv(α·ρ). The missing piece is that computation, not a new condition. No rule is proposed.
