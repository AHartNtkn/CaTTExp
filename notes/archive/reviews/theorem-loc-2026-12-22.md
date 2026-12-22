# Independent check: Theorem LOC (`universe-classifiers-higher.md` §13)

2026-12-22, thread "Check the DJ over L derivation". This checks PR 1427 by "Extend classifiers and fibration colimits". Sources read: Gepner–Heine arXiv:2607.18418 ("GH1") and arXiv:2608.02592 ("GH2"), and Loubaton arXiv:2406.05425v2.

**Verdict: PASS WITH FIXES.** Theorem LOC is true, and Steps 1–4 prove it in ∞Cat. The conclusion meets the current CF-L definition, CF-hom and CF-wh included. Two of the citations are wrong, though the results they point to are true. Separately, §12.1 derives the fibre formula by a step that does not hold (F3). That affects how DESC-univ's uses are counted, but not the closing judgment.

## 1. Inputs against the papers

| Input | Cited | What the source says | Verdict |
|---|---|---|---|
| (S) | GH1 Cor. 4.3.15 and §1.6 | Cor. 4.3.15 is the *oplax-arrow characterisation* of cocartesian fibrations: Fun^{oplax,cocart}(D¹, C) → Fun^{oplax}(D¹, D) ×_D C is an equivalence. GH1 §1.6 only announces straightening for the sequel. | **Wrong citation (F1).** Straightening is GH2 Thm 1.8.2 (= Thm 4.3.2, 4.4.2): ∫ : Fun(S, ∞Cat) ≃ ∞Cat^{cocart}_{/S}. Maps of cocartesian fibrations preserve cocartesian cells "in every positive dimension" (GH1 §1, p. 3; GH2 Def. 2.3.38). |
| (S), second source | Loubaton Thm 4.1.4.2 | an equivalence Hom^⊖(A, ω) ≃ LCart_c(A) whose 1-cells are *lax* transformations, matched with maps that *need not* preserve cartesian lifts | true, but it is a different equivalence. It does not give "natural transformations ↦ cocartesian functors", which Steps 2 and 4 use. Cite GH2 for that. |
| (Lax) | Loubaton Ex. 4.2.3.12 | over an unmarked base, laxcolim g ≃ dom(∫g) | correct, as an object-level statement |
| (Lax) | GH2 Thm 3.4.6, empty marking | E-lax colimit(F) ≃ C[Ē⁻¹], **assuming the n-categorical Grothendieck construction is an equivalence** | correct for n = ∞ once combined with GH2 Thm 4.3.2, which discharges that assumption. Cite both (F2). GH2's lax colimit is the cartesian one: the lax colimit of a constant functor D → ∞Cat with value C is C × D (GH2 intro). The proof of 3.4.6 is a Mor-object equivalence, so the universal property holds at the level of Fun, as (Lax) states. |
| (Loc) | pushout and cartesian closure | — | correct. Fun(D⁰, Z) → Fun(D¹, Z) is fully faithful because D¹ → D⁰ is an epimorphism (its codiagonal is an equivalence), and pullbacks of fully faithful maps are fully faithful. |
| (FF) | factorisation system | — | correct. (eso, ff) is a factorisation system on Cat_ω, θ × – preserves eso, and the right class is closed under limits and cotensors. |

"Naturally in F" in (Lax) is used in Step 3: precomposition with ∫η must be the lax limit of the η_c^*. Neither GH2 nor Loubaton states this naturality in words. It follows because both sides are functors of F and the equivalence is induced by the functor ∫ of GH2 Thm 1.8.2. One sentence saying so should be added.

## 2. Steps 1–4

- **Step 1: holds.**
  - Fun^♮ ⊆ Fun is a full sub-object on a set of objects, so it is a monomorphism in ∞Cat. That makes Mrk → ∞Cat locally a monomorphism, and a functor lifts as soon as its objects and 1-morphisms do. Higher cells come for free, as the proof says.
  - Transport stability is exactly the 1-morphism condition: F(f) = f_! sends W_c into W_{c′}.
  - ℒ ⊣ (–)^♯ is enriched by (Loc). Both sides are the full sub-object of Fun(A, Z) on the functors that invert M.
  - *Wording fix:* Mrk is never constructed as an (∞,∞)-category. One line is enough, for example as a full sub-object of Fun(D¹, ∞Cat) on the maps ∐_M D¹ → A, or by citing Loubaton's marked (∞,ω)-categories (his ch. 2–3).
- **Step 2: holds**, with (S) cited from GH2. The fibre of ∫F′ over c is F′(c).
- **Step 3: holds.**
  - Nat^{lax,×} is an end of cotensors Fun(θ, Fun(F(c), Z)). A map of diagrams with fully faithful components therefore induces a fully faithful map, by (FF).
  - For the image, look at an object of the weighted limit. Its component at c, at a vertex (f : c → c′) of the weight, is h_{c′} ∘ F(f). That vertex lies in D″(c) iff h_{c′} inverts f_!W_c ⊆ W_{c′}, which is transport stability again. So "object components in D″(c)" reduces to "h|_{G_c} inverts W_c for every c", as claimed. The restriction is along the fibre inclusion, which is the canonical cocone of GH2's lax colimit.
  - Verticality gives W = ⋃ W_c.
  - Yoneda: Fun(–, Z) for all Z detects equivalences, so κ is an equivalence.
  - κ lies over C because Fun(L, C) → Fun(G, C) is fully faithful.
- **Step 4: holds.** u′ is a map of cocartesian fibrations, so by GH's definition it preserves cocartesian cells in every positive dimension. That is claim 3.

One wording point on verticality: a 1-morphism with q(w) ≅ id_c is equivalent to one in G_c (lift the invertible 2-cell along q's hom map). So taking W_c := W ∩ G_c on equivalence classes is legitimate.

## 3. The current CF-L definition

GH1 Def. 3.2.9(1) defines cocartesian as "ϕ^{co} anticocartesian". GH1 Prop. 3.2.12 shows that this is equivalent to three conditions:
1. 1-cocartesian;
2. every Mor map is (n − 1)-fibred, with variance alternating under co;
3. pre- and post-composition preserve cocartesian morphisms of the Mor maps.

These are CF-1, CF-hom and CF-wh as `dj-over-l.md` §11.3 reads them. So a GH cocartesian fibration meets all three clauses, and Theorem LOC's item 1 gives CF-hom and CF-wh for L. The gap that sank the older proof (§11: "the Assembly says nothing about the fibred homs of L") does not arise, because nothing here is assembled from G's homs. Item 3 gives "the unit preserves distinguished cells at every level", which is what (LOC-fib)'s conclusion asks for.

## 4. The closing judgment

- **DESC^∘ becomes unnecessary: correct.** §9 lists one consumer, (H3), and (LOC-fib) replaces it.
- **DESC₀ is still needed: correct as stated.** The route through (LOC-fib) needs base change along ι_x, which is not a fibration. That shows the route fails. It does not show DESC₀ is underivable, and "stays a rule" claims no more than that.
- **DESC-univ is still needed: correct**, because of (U-⊔), (U-∅), DESC_{≥1} and §9.2. But one of the uses cited is not one:
  - **F3.** §12.1 says the fibre clause L_c ≅ G_c[W_c⁻¹] follows by "pull back along c : ⊤ → C … DESC-univ applies". DESC-univ is base change *along a cocartesian fibration*, and c : ⊤ → C is not one. §12.4 says so itself ("a point is not a fibration, so DESC-univ does not apply").
  - So in the kernel the fibre formula is not derived. The fix is to put it into (LOC-fib)'s conclusion. That is sound, since it is Theorem LOC's item 2.
  - Then strike "Theorem D′ with (LOC-fib) still uses DESC-univ, to compute fibres of L" from §13, or replace it with a use that does hold.
  - The verdict "adds one clause, removes the need for DESC^∘, narrows nothing" stands.

## 5. Fixes, all owned by "Extend classifiers and fibration colimits"

- **F1.** In §13 (S) and §12.1 "Soundness", replace GH1 Cor. 4.3.15 with GH2 Thm 1.8.2 (4.3.2, 4.4.2). Keep Loubaton 4.1.4.2 only as the lax variant, and say that it is.
- **F2.** For (Lax), cite GH2 Thm 3.4.6 together with Thm 4.3.2, and add the naturality-in-F sentence.
- **F3.** Add the fibre formula to (LOC-fib)'s conclusion, and drop §12.1's DESC-univ derivation of it and §13's matching sentence.
- **F4 (wording).** Construct Mrk in one line. Add the verticality remark from §2.

Not checked: Hinich 1311.4128 Prop. 2.1.4, which is cited only as the (∞,1) precedent and is not used.
