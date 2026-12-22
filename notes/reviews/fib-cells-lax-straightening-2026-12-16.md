# Independent check of `notes/dj-over-l.md` §9.3–§9.4 (Fib(S) cells, lax straightening; ledger S59(a))

*Thread "Check the DJ over L derivation", 2026-12-16. Checked PR 957 (merged at 06:42Z) against the cited papers themselves: Gepner–Heine, *Colimits in oriented category theory* (arXiv:2608.02592, Cor. 1.8.4 = 4.4.3, Lemmas 2.3.29–2.3.30, Thm 1.8.1); Haugseng–Hebestreit–Linskens–Nuiten (arXiv:2011.08808, Thm E and its preamble); Abellán–Gagna–Haugseng (arXiv:2404.03971 v2, Thm A = 3.5.4). Also `notes/conventions.md` §3.*

## 0. Verdict

| Claim | Verdict |
|---|---|
| §9.3: 0-cells of Fib(S) are, up to equivalence, a property of p | **plausible (sketch)**, as the note says. The uniqueness of the lax extension is the step to check. The finite example of the first review (unique lax ℓ) is consistent with it. |
| §9.3: 1-cells with an `inv` comparison = cocartesian maps = objects of Cor. 1.8.4's Fun^{oplax,cocart}_S | **correct.** |
| §9.3 item 2: the higher cells of Fib(S) between cocartesian maps are "the Gray cylinders" and match Fun^{oplax} | **two gaps.** (A) Cor. 1.8.4's higher cells are not all oplax cells: Fun^{oplax,cocart}_S is a *non-full* subcategory whose n-morphisms must themselves be maps of cocartesian fibrations X → Y^{lax}_{Dⁿ} (Lemma 2.3.29). (B) Orientation: by `conventions.md` §3, Gepner–Heine's names agree with the table, and their Fun^{oplax}_S(X, Y) has n-morphisms Dⁿ ⊠ X → Y, the oplax row. §9.3 describes Fib(S)'s cells as E ⊗ D^{k−1} → E′, the lax row. "The name differs, the orientation does not" contradicts `conventions.md` as written. |
| §9.4 (ii): DESC₀ lists the CF-L data | **correct.** |
| §9.4 (i), (∞,1) data via HHLN Thm E plus cocontinuity of ⊠ | **correct at sketch level, in its scope**: S an ∞-category, fibres ∞-categories, μ = all (cells up to dimension 2). At a general μ the oriented-limit step needs its orientation matched (§3). |
| §9.4 (i), (∞,2) data via AGH, "the same argument applies" to *all* maps | **incorrect.** AGH Thm A identifies lax transformations with the maps over B that **preserve cartesian 2-morphisms**, a locally full sub-(∞,2)-category. It does not cover all maps. The first review's example gives a map between such fibrations over D² that does not preserve them. So AGH does not back DESC_{k+1} over all maps of fibrations, and over 2-dimensional bases no source supports the all-maps reading. |
| Outbox `lax-straightening-all-functors.md` | **asks the wrong main question.** Its Q1 (equivalence Cocart^lax(S) ≃ Fun^lax(S, Cat_ω) with *all* functors over S as 1-cells) already fails for the natural comparison at S = D² by AGH. The right general question takes as 1-cells the functors that preserve cartesian cells at every hom level. Rewritten (§4). |

Consequence: DESC_{k+1}'s lax reading (all maps of fibrations) has no soundness source beyond (∞,1) data. Every chapter 9 use glues cocartesian maps, so no derivation is affected. But the spec should not call the general reading "sound for (∞,2) data". Spec §9.0 row and §9.2 Status corrected, ledger S59 updated.

## 1. Cor. 1.8.4 and the higher cells of Fib(S)

Cor. 1.8.4 (= Cor. 4.4.3): for an ∞-category S (in Gepner–Heine, an (∞,∞)-category) and oriented functors F, G : S → ∞Cat landing in ∞Cat, LMor_{Fun^⊠(S,∞Cat)}(F, G) ≃ Fun^{oplax,cocart}_S(∫F, ∫G). Lemma 2.3.29 (their [13, Prop. 5.1.4]) defines Fun^{oplax,cocart}_S(X, Y) ⊂ Fun^{oplax}_S(X, Y) as the subcategory whose n-morphisms are those corresponding to a map X → Y^{lax}_{Dⁿ} **of cocartesian fibrations over S**. Lemma 2.3.30 identifies maps X → Y^{lax}_K over S with Fun^{lax}(K, Fun^{oplax}_S(X, Y)).

- **(A) The cocartesian condition on higher cells.** A 2-cell α : i ⇒ i′ between cocartesian maps belongs to Cor. 1.8.4's category only if the associated X → Y^{lax}_{D¹} preserves cocartesian morphisms. Unwinding this, the naturality square of α at a cocartesian arrow χ of X must be a cocartesian arrow of the fibrewise cotensor. Concretely, α is *pseudo* along cocartesian arrows. This is the same condition that appears in DJ-uni_L (κ's square against φ̃ is pseudo). §9.3 says the higher cells are "Gray cylinders over S, compatible with the comparisons", and matches them with Fun^{oplax} without this condition. What has to be shown is one of two things. Either compatibility with `inv`-marked comparisons forces α to be pseudo along cocartesian arrows: plausible, because [D¹, α] ∘ ℓ is then identified by an invertible cell with ℓ′ ∘ (α ↓ S), whose values on cocartesian arrows are pseudo by (♮). Or Fib^{cc}(S)'s higher cells must be restricted to such cylinders. Until one of these is written, the match with Cor. 1.8.4 holds on 0- and 1-cells only.
- **(B) Orientation.** The 1-morphisms of Gepner–Heine's Fun^{oplax}(X, Y) are maps D¹ ⊠ X → Y: Notation 3.1.3 gives (−) ⊠ C ⊣ Fun^{oplax}(C, −), as quoted in `conventions.md` §3. By that file's table these are oplax transformations, and the file says Gepner–Heine's names agree with the table. §9.3 reads Fib(S)'s cells as lax, E ⊗ D^{k−1} → E′. So either the kernel's Fib(S) cells are D^{k−1} ⊗ E (and §9.3's formula is a typo), or they are lax and Cor. 1.8.4 is the wrong-orientation statement. The right citation would then be the dual one (the right-morphism object RMor, or the cartesian version via (−)^{op}). This is a one-line check against spec chapter 5's cylinder orientation. It is not settled by the note.

## 2. HHLN Thm E and the (∞,1) case

Thm E: Gray(A, B) ≃ Fun(A ⊠ B, Cat), hence natural equivalences of (∞,2)-categories Cocart^{lax}(B) ≃ Fun^{lax}(B, Cat) for B an ∞-category, given on objects by straightening. Here Cocart^{lax} has all functors over B as 1-morphisms. HHLN define Fun^{lax}(X, Y) by Hom(−, Fun^{lax}(X, Y)) ≃ Hom(− ⊠ X, Y), so their lax transformations are [1] ⊠ B → Cat in *their* Gray ordering. The content is the expected one: a functor over B between cocartesian fibrations gives G(f) ∘ θ_b ⇒ θ_{b′} ∘ F(f), the lax row of the table. §9.4 writes "B ⊠ D¹". The ordering does not matter for the cocontinuity step, but it should be written in one convention.

The argument of §9.4 checks out in its scope:
- S = colim_Γ γ is the same whether computed in Cat_∞, Cat_(∞,2) or Cat_ω, since the inclusions are left adjoints.
- D¹ ⊠ (−) and Σ K ⊠ (−) preserve colimits, since ⊠ is closed on both sides.
- Maps out of the colimit are the limit of maps out of the pieces, fibred over the endpoints.
- Thm E is natural in B.

This gives DESC₁ and DESC₂ for all maps over S, at μ = all, for S and the fibres ∞-categories. In that case all maps automatically preserve cartesian 2-morphisms, because there are no non-invertible 2-morphisms. So this case does not separate "all maps" from AGH's class.

## 3. AGH and general μ

**AGH Thm A** (= 3.5.4): for an (∞,2)-category B, FUN(B, CAT_(∞,2))^{lax} ≃ FIB^{lax}_{(0,1)}(B). The right-hand side is the locally full sub-(∞,2)-category of CAT_(∞,2)/B on (0,1)-fibrations (cocartesian morphisms, cartesian 2-morphisms) whose morphisms **preserve cartesian 2-morphisms** ("but do not necessarily preserve cocartesian morphisms"). So at the (∞,2) level, lax transformations correspond to maps preserving cartesian 2-morphisms, not to all maps.

**A map outside that class.** In the first review (`archive/reviews/dj-over-l-2026-12-16.md` §3), E → D² and 0 ↓ D² → D² are (0,1)-fibrations of posetal 2-categories:
- In E(s, t_g) → D²(0, 1), the cartesian lift of α at q is a₁ ≤ q.
- In 0 ↓ D², the 2-cell (f, α) ⇒ (g, 1) is the cartesian lift of α at (g, 1).

h₀ sends it to a₀ ≤ q, which is not cartesian, since a₁ ≤ q does not factor through a₀. So h₀ is a map over D² between (0,1)-fibrations, and even preserves cocartesian 1-morphisms, but by AGH Thm A it corresponds to no lax transformation. The phrase "the same argument applies" therefore covers only AGH's class. For all maps of fibrations over a 2-dimensional base, no source is known, and the natural straightening comparison fails.

**General μ.** §9.4 sketches (colim^μ γ) ⊠ D¹ ≃ colim^μ(γ ⊠ D¹) from Thm 1.8.1 and associativity of ⊠. That is fine if the oriented colimit is a weighted colimit with the weight on the left of ⊠. Two points need care:
1. Over a 1-dimensional Γ, the oriented colimit of ∞-categories is already an ∞-category (Thm 1.8.5(1): a localised Grothendieck construction). Thm E then applies to S directly, and no commutation step is needed.
2. The identification of maps out of S ⊠ D¹ with an oriented limit uses Gepner–Heine's "Gray mapping object out of an oriented colimit is an oriented limit". Which of Fun^{lax} and Fun^{oplax} turns oriented colimits into *oriented* (rather than antioriented) limits fixes the orientation of the pieces, and §9.4 does not check it.

If Γ has 2-cells and μ leaves them unmarked, S can be a genuine (∞,2)-category, and then only AGH's class is covered.

## 4. The outbox prompt

`lax-straightening-all-functors.md` Q1 asks for Cocart^{lax}(S) ≃ Fun^{lax}(S, Cat_ω) with all functors over S as 1-cells, and descent for all functors. By AGH Thm A plus the example of §3, the comparison given by straightening is not an equivalence on 1-cells already for S = D², with posetal fibres. The question that closes the whole line (standard 11) is:

> For every (∞,ω)-category S, the (∞,ω)-category whose 1-cells are functors over S that preserve cartesian cells at every hom level (the ω-analogue of AGH's cartesian-2-morphism-preserving maps; at the top-dimensional end, maps that preserve the hom-level fibration structure of Gepner–Heine's §1.4 definition) is equivalent to Fun^{lax}(S, Cat_ω), compatibly with straightening, and R_μ is an equivalence on all cells for this class and every finite Γ, μ. Or: the exact class for which this holds.

The prompt is rewritten accordingly. AGH Thm A and the n = 2 example are added under "Known", and the old all-functors formulation is kept only as a remark saying why it fails. The prompt stays paste-ready.

## 5. Disposition

- Spec §9.0 row (DESC_{k+1}) and §9.2 Status: the (∞,2) claim is limited to AGH's class; the all-maps reading is sourced only for (∞,1) data; the Cor. 1.8.4 match is stated for 0- and 1-cells, with (A) and (B) open.
- Ledger S59(a): verdict and the open items (A) cocartesian condition on higher cells, (B) orientation, (C) the class for DESC_{k+1}'s lax reading (now AGH's class at n = 2, open in general), (D) the researcher answer. Owner: the author thread.
- `dj-over-l.md` §9.3–§9.4: pointer to this review added. The author should fold the corrections into the text.

## 6. Addendum: `dj-over-l.md` §9.6 (B′), duality does not give the lax counterpart (PR 1010)

Checked against arXiv:2607.18418 (Gepner–Heine, *Fibrations in oriented category theory*): Thm 1.7.1, Def. 3.2.2, Def. 3.2.3 and Def. 3.2.6, and the introduction's remarks on op and co. **Verdict: correct for 2-dimensional data, with two precisions.**

- **(1) holds.** Thm 1.7.1 (3) is as quoted: a GH cartesian fibration has cartesian 1-arrows and cocartesian hom functors. The definitions give the same thing independently. An *anticocartesian* fibration (Def. 3.2.6) is the naive notion: cocartesian lifts with specified source at every level. GH's cartesian notion is the coop dual of cocartesian (Def. 3.2.3), and the introduction says that op turns a cartesian fibration into an anticocartesian one and co turns it into an anticartesian one. Unwinding: a GH *cocartesian* fibration is the co-dual of an anticocartesian one. So it has cocartesian 1-arrows, and its hom functors are naive cartesian fibrations, with lifts of a target along 2-cells in C's own direction. π_a's hom functors are discrete cartesian fibrations in exactly this sense (the lift (g, θ′ ∘ αf) → (g′, θ′) of a target). So the match in (i) and (ii) holds, provided the kernel's 2-cell direction is identified with Gepner–Heine's, which is `conventions.md`'s identification. *Precision R1:* cite Def. 3.2.3/3.2.6 and the introduction's op/co remark next to Thm 1.7.1 (3). They pin the meaning of "cartesian hom functor" to the naive direction, which is the step most open to a variance slip.
- **(2) holds for 2-dimensional data.** For the (i) and (ii) rows: op reverses 1-cells, so cocartesian arrows become cartesian. Mor_{C^op}(X, Y) = Mor_C(Y, X) with its 1-cells, the 2-cells of C, unreversed, so (ii) is kept. co keeps the 1-cell universal property, because an equivalence of hom categories survives taking opposites. Mor_{C^co} = (Mor_C)^op, so (ii) flips. ° does both. This agrees with Gepner–Heine's own statements (cartesian goes to anticocartesian under op and to anticartesian under co). For the (iii) row: a lax transformation becomes oplax under op (with the direction reversed) and under co, by direct computation of the naturality cell, and it stays lax under °. Equivalently, (A ⊠ B)^op ≅ B^op ⊠ A^op and (A ⊠ B)^co ≅ B^co ⊠ A^co, with Dⁿ self-dual. The caveat for higher data is right: in dimension ≥ 3, op also reverses 3-cells, so the bookkeeping recurses.
- **(3) holds for global dualities. Precision R2:** "By AM Remark A.21 there are no other dualities of this kind" covers automorphisms of the ambient applied to the whole fibration. A second kind of operation exists: fibrewise dualisation, that is, applying Cor. 1.8.4 to d ∘ F and d ∘ G for a duality d of ∞Cat. It changes the laxity on the *functor* side (transformations d F ⇒ d G correspond to transformations between F and G of the other Gray type when d is odd). But the fibration side is still Cor. 1.8.4 itself, so its cells stay oplax, between GH cocartesian fibrations. The conclusion therefore stands, since the kernel needs lax cells on the fibration side. I suggest one sentence scoping the claim to global dualities and noting that fibrewise dualities move laxity only on the functor side.
