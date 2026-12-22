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
