# Independent check of the partial r6 answer (collage, crossings, low cores)

*Thread "Check kernel derivations and research answers", 2026-12-22. By hand, argument level. The files are in `notes/conjectures/outbox/`: `invertibility-cores-exactness-r6-{density,collage,crossings,homs,prisms,lifting}.md` and `-collage-check.py`. They are read against the r6 request, `invertibility-cores-exactness-r6.md`, items 1–8 and the (COLL) statement. I reran the Python file: it reproduces (91025, 8741) and (5225, 33023).*

**Verdicts.**

| File | Verdict |
|---|---|
| collage | right route and right in outline for the ambient; **not yet a proof in every dimension**: the higher-level preservation in §2 is asserted, not set up (C1, C2) |
| crossings | **correct** as a theorem in every structure, given the lemmas it cites (X1); precisions X2–X3 |
| homs, prisms, lifting | read at outline level; the steps I checked hold (L1–L4); they answer the earlier request and do not give the lifting rule for the current T_k |
| density (overview) | accurate: density at level 3, (COLL) from items 1–8, and a countermodel remain open |

## 1. Collage: (COLL) in the ambient

The route is as follows. (1) A category over I with fibres L and R is the same as an enriched L–R bimodule. (2) The crossing object H(M) is a two-sided fibration, and maps of bimodules should be its both-preserving maps. (3) This holds for free bimodules, where H(FK) is the double comma D(K) and both sides reduce to maps of families over O. (4) The general case follows by the bar resolution, with realisations computed on totals.

That is a sound strategy. It avoids a two-variable straightening for (∞,ω)-categories, which I do not know in the literature: Haugseng–Hebestreit–Linskens–Nuiten is (∞,1). Step by step:

- **§1 (1), bimodules.** The two-colour decomposition is given as an argument sketch. It is the definition of bimodules in Haugseng (arXiv:1506.07341), as algebras over the pattern Δ^op_{/[1]} [recall, not rechecked here]. If that is the definition used, (1) is immediate. *Precision C3:* cite the statement, or say that this is the definition.
- **§1 (2), the crossing object.** H(N) ≅ (L × R) ×_{A₀×A₁} H_A is right, since the collage of N is full on L ⊔ R. The fibre of (COLL)'s right side at (f, g) is therefore Map^both_{/L×R}(H(M), H(N)). Right.
- **§2, free bimodules.** The free formula has the right variance: FK(l, r) = ∫^O L(l, x) × K(x, y) × R(y, r). The two free extensions in (3) are right at the level of maps, and so is the use of the fibre over the product fibration to fix the other coordinate. The comparison of fibres at fixed poles is right.
  - **C1 (the point the coordinator flagged).** "This is the same calculation one hom lower in the crossing hom, so applies at all levels" is the whole induction, and it is not set up. The induction needs a lemma: the fibred hom of D(K) between two points (item 7's (CF-hom)) is again a double comma, for hom-level data, with the variance reversed as Def. 3.2.3 assigns, and the second free extension restricts on it to the hom-level second extension. Without that lemma, preservation at level 1 does not iterate. The 2-fibration case shows this is a real condition: morphisms of 2-fibrations must preserve cartesian 2-cells separately (Buckley). The response itself notes that testing only ordinary arrows would not justify the iteration.
  - **C2.** The same gap is in "the relative hom calculation for commas gives the same preservation at higher levels" for D(K) → H(FK).
- **§3, the resolution.** It needs bimodules to be monadic over families over O, that is, U conservative and preserving U-split realisations. This is standard for algebras over such a pattern; *precision C4:* cite it. The free formula preserves realisations, because V is cartesian closed and the variable occurs linearly.
  - The realisation argument is right in the ambient. Colimits of cocartesian (resp. cartesian) fibrations with preserving maps are computed on totals and commute with base change, because unstraightening is a weighted colimit and so commutes with colimits.
  - Fibrewise equivalence of preserving maps implies equivalence, by Gepner–Heine straightening.
  - The final step is right. Map^both is the intersection of the cocartesian-preserving and the cartesian-preserving components of the plain mapping space over L × R, and each of the three is a limit over the resolution. This needs the comparison bimodule-maps → both-preserving maps to be natural in all bimodule maps, the face maps included. It is, because it is H applied to maps. §2 only shows that it is an equivalence on free objects.
- **§4.** Restricting from the ambient before completion is fine.

*Status.* (COLL) in the ambient is right in outline, and the strategy is new and good. It becomes a proof once C1–C2 are written as a lemma about the fibred homs of double commas. It then corroborates `collage-rule.md` §2 by an independent route (bimodules and resolution, against that note's route). It says nothing about items 1–8 alone, and it says so.

The Python file checks one-object idempotent monoids up to n = 3 and interval retractions of small posets. It is a sanity check of the bookkeeping only.

## 1A. C1–C2 closed: check of `coll-ambient-homs.md` (PR 2327) and a second proof (added 2026-12-22)

**Verdict on `coll-ambient-homs.md`: CORRECT WITH ONE FIX (orientation), plus two precisions.**

*The fix: the pattern of legs alternates; it does not recur unchanged.* Lemma H's computation is right for the orientation it fixes in §1, θ : a′ ∘ σ ⇒ τ ∘ a. That orientation is the opposite of the response's: "a square from p to p′ over (a, b) has comparison b p ⇒ p′ a". It also conflicts with item 7's variance, which is a fact and not a convention.
- D → L is cartesian. By (CF-hom) taken through coop, its fibred homs over Hom_L must be **cocartesian**.
- Under the note's orientation, the first comma of D′ consists of cells φ′u ⇒ p′₀κ. So D′ → L′ is cartesian, by precomposition, which is the wrong variance.
- Under the response's orientation, the hom is the **mirror** double comma D^∨. Its cells are p′₀κ ⇒ φ′u, from K into the left side, and ψ′w ⇒ p′₁κ, from the right side into K. D^∨ → L′ is cocartesian, as item 7 requires. The hom of D^∨ is D again.

So the pattern recurs with period 2. The note's remark "the other convention reverses every θ below uniformly, and nothing else changes" is not right: reversing θ exchanges the roles of the two sides at each level.

*Repair.* State Lemma H for D and D^∨, with D ↦ D^∨ ↦ D. Run Proposition P over both forms, and check the level-1 case for D^∨ too. That case is the same whiskering check with the comparison cells reversed, where the projection to the left side is cocartesian. With this, Lemma H and Proposition P hold.

*Precisions.*
- (i) ν′ in the step is not "ν on homs". It is ν on homs whiskered by a and b′, so that ν′ lies over p′ = (p₀(–) ∘ a, b′ ∘ p₁(–)).
- (ii) The identification of E's restriction to homs with the extension map E′ is a coherence of the bimodule's two actions on homs. It is stated, not argued.

*Freeness only at the top.* Confirmed. Proposition P uses only preservation at each level, and freeness ((3) of the response) is used once, at level 0. The proof below confirms this independently: it uses no freeness at all for preservation.

### A second proof, independent of orientation (Lemma C)

This proof works with single commas and maps induced by cospans. It needs neither the identification E|_homs = E′ nor a level-1 bimodule check.

Ambient inputs:
- (h) The hom of a lax comma F ↓ G between two points is the lax comma of the two whiskering functors into the hom of C, naturally in morphisms of cospans, and in families over any P, as (CF-hom) requires. The legs are exchanged or not according to the orientation. Lemma C is stated for both slots, so the orientation does not matter.
- (u) At level 1, an arrow of F ↓ G is universal over the source leg A, that is cartesian, exactly when its B-component and its comparison cell are invertible. Dually for the target leg.
- (n) The naturality cell of a lax transformation at an invertible cell is invertible.

**Lemma C.** Let F : A → C, G : B → C, F′ : A′ → C′, G′ : B′ → C′, and u : A → A′, v : B → B′, w : C → C′. Let φ : wF ≅ F′u be **invertible**, and let τ : wG ⇒ G′v be **any** lax cell of 𝒦(B, C′). Then the induced map
```
Φ : F ↓ G → F′ ↓ G′,    (a, σ, b) ↦ (ua, τ_b ∘ wσ ∘ φ_a⁻¹, vb)
```
over u × v preserves the universal cells over A at every level of (CF-hom). The same holds with the slots exchanged: invertible comparison on the B-leg and any comparison on the A-leg gives preservation over B.

*Proof,* by induction on the level, for all data at once.
- *Level 1.* A universal arrow over A has invertible B-component β and invertible comparison, by (u). Its image has B-component vβ, which is invertible. Its comparison is pasted from the given comparison, φ and its inverse, and the naturality cell of τ at β, which is invertible by (n). So the image is universal, by (u).
- *Step.* By (h), the fibred hom of F ↓ G at two points is a comma P₁ ↓ P₂ of whiskering functors (with legs in either order). The fibred hom of the target is P′₁ ↓ P′₂, and Φ on homs is the map induced by a morphism of hom-cospans (v_*, u_*, W), where W(ζ) = τ_{b′} ∘ wζ ∘ φ_a⁻¹. On the A-leg the comparison W ∘ P₂ ≅ P′₂ ∘ u_* is invertible: it is built from associators and the naturality of the invertible φ. On the B-leg the comparison is τ's naturality cell at β, natural in β: a lax cell. The fibration to project on at this level is the one over Hom_A, in whichever slot (h) puts it. So the hom-level map is again of the form of Lemma C, with the invertible comparison on the projected leg. Apply the hypothesis. ∎

**C1 from Lemma C.** D(K) has two presentations as a single comma, both equivalent to the limit L ×_L [I, L] ×_L K ×_R [I, R] ×_R R:
- D(K) = 1_L ↓ (x π″), with K″ := y ↓ 1_R;
- D(K) = (y π′) ↓ 1_R, with K′ := 1_L ↓ x.

Take E = f ↓ g, the restriction of H(N), and the generator Φ₀, a cell f x ⇒ g y of 𝒦(K, A). The extension (l, a, k, b, r) ↦ g(b) ∘ Φ₀(k) ∘ f(a) is, in the two presentations:
- in the first, the map of Lemma C with u = 1_L, w = f, φ = 1 (invertible, on the L-leg) and τ = (g ∗ λ_{K″}) ∘ (Φ₀ ∗ π″) on the K″-leg. So it preserves the cartesian cells over L at every level.
- in the second, the map with invertible (identity) comparison on the R-leg and Φ₁'s cell on the K′-leg. So it preserves the cocartesian cells over R at every level.

The two formulas agree up to the associator, so the one map preserves both structures. It restricts to Φ₁ on K′ (b = 1), since the inclusion K′ → D(K) is induced by a cospan morphism with identity comparisons and so preserves by Lemma C. So by item 8's uniqueness it is the free cocartesian extension of Φ₁.

Hence (3) follows. Every family map gives a both-preserving extension, and every both-preserving map restricts to a cart-preserving map on K′, hence equals the extension of its restriction to K.

**C2.** Take the collage of FK, f = ι_L, g = ι_R and Φ₀ the generator inclusion. This is the same argument, so D(K) → H(FK) preserves both structures at every level.

**Comparison.** Both proofs are right after the fix above.
- Lemma C is the stronger statement. It covers any map of commas induced by a cospan morphism with an invertible comparison on the projected leg. It is insensitive to the orientation of the lax square, and its base case is (n) alone.
- Proposition P is specific to the extension map, and needs the two precisions above.

I recommend citing Lemma C for C1–C2, with `coll-ambient-homs.md` as the D-specific computation once its orientation is repaired.

**Status of §2 of the collage answer:** a proof in every dimension at argument level. It rests on the ambient inputs (h), (u) and (n), on C3 (the bimodule–collage identification, Haugseng's Δ^op_{/[1]}) and on C4 (monadicity for the resolution). Those two are citations, not gaps. With these, (COLL) in the ambient is argued in every dimension and can be cited in `collage-rule.md` §2 as an independent soundness route.

## 2. Crossings: pushouts on crossing objects

- **§1, (A).** j_! is right: R → D is a cosieve with full fibre, because I has no non-identity cells over 1. P[b] restricts to P|_L and K. The inverse uses the free property of x ↓ D and the restriction of freeness to L.
  - The equivalence P[b] → E is concluded by detection from the two ends. This needs the **points-only** detection for preserving maps (the cited note, §5, with V = Core(D)), together with the fact that every groupoid point of D splits over Core(I) = {0, 1}. The response says this. *X1:* this lemma and the finite total-space pushout lemma come from `truncation-from-homs-at-points-source-variable.md` §§2–3 and §5, so (A) is "in every structure" relative to their status.
- **§2, (B).** The pushout keeps its ends by base change along {1} → I (cocartesian) and {0} → I (cartesian), which is item 7 and its dual. Descent then gives the pullback of the right-hand sides of (A), with the end data constant on a contractible span. (B) follows by Yoneda in 𝓕(R).
  - *X2:* the Yoneda step needs (A) natural in K for preserving maps K → K′. That naturality is "natural on spaces" in the text; say how K ↦ E acts, by pushout along j_!.
  - The consequence is right: for a fixed target, (COLL) is closed under fixed-endpoint pseudo pushouts and contractible finite trees of them. The both-preserving mapping space of the pushout of the H's is the pullback, computed as an intersection of unions of components, as in §1 above.
- **§3.** Correct, and an honest statement of the obstruction: (A) already realises 1_Q by the free fibration in every structure, so extension tests cannot separate D from ΣH_D.
- **§4.** Correct.
  - The retract argument holds: D[u] → D is induced by 1_D and e ∘ Σr, it is compatible on ΣQ, and so e is a retract of the new leg.
  - A failure at I propagates to every finite poset with a comparable pair, because I is a retract of it. The Python file checks these retractions.
  - *X3:* the groupoidal-crossing case and the suspension hom formula H_{ΣQ} ≃ Q are used and should be cited by item.

## 3. Homs, prisms, lifting (earlier version of the request)

I checked these steps:
- **L1** (homs §1). The triangle colimit is the diagonal telescope. This is cofinality of the diagonal in {n ≤ m}, done internally by a cutoff induction.
- **L2** (homs §3). Q(X × N, 1 × s) ≃ X, because Q(N, s) is contractible (a ray) and X × – commutes with it by cartesian closedness. Then (2) follows from the free property by Yoneda in 𝓕(T).
- **L3** (prisms §2). D^j is a retract of D^{j−1} ⊗ I, by the principal atom followed by the quotient to ΣD^{j−1}. In the abstract structure, "the composite is the identity under its boundary" is item 3's standard presentation, not a computation; it holds up to the unit coherences. With [D^{j−1} ⊗ I, X] ≃ [D^{j−1}, [I, X]] and the induction over every graded telescope, (5) follows.
- **L4** (lifting §2). One more shift kills the boundary loop: the kernel cell gives a homotopy from i_* to a constant on the fibre, and its track at the basepoint is trivial on the trivial loop. Also, the homotopy equaliser of an endomorphism h with h³ ≃ const is contractible. The tower of every third term has null maps, so its limit is contractible. The tower of homotopy equalisers has bonding maps homotopic to the identity, so its limit is the original equaliser. Limits commute. The argument is correct.

I did not check in detail prisms §4 (the retraction through the principal atom) or lifting §§3–4 (the descent on dimension and the application of detection). These files are for the previous request's T and globe-family inputs. They do not give the lifting rule for the current T_k, which still needs (D)^k or another argument. The density note says so too.

## 4. Open items

- **C1–C2:** the fibred-hom lemma for double commas. It is needed to make §2 of the collage answer a proof in every dimension. Owner: whoever holds S90; it can be done in-house, since it is an ambient calculation.
- **(COLL) from items 1–8, density at level 3, a countermodel:** open, as the response says.
- The crossings note's §2 gives closure of (COLL) under fixed-endpoint pushouts in every structure. That reduces (COLL) to generators for any class of objects over I presented by such pushouts. For the two-point case, §3 shows the generator I itself (crossing D¹) is the obstruction.
