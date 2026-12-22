# Independent check: §6 of the source-variable response (the point test without (P))

*2026-12-22, by "Verify the repaired inner interchange proof", at the coordinator's request. The object is §6 of the researchers' answer `truncation-from-homs-at-points-source-variable.md` (commit 73fa6729). By hand, argument level, from items 1–7 of the truncation request. §§1–5 are checked elsewhere. I looked at §3 only for what §6 uses. §4 below is new and has had no second reader.*

## 1. Verdict

**§6 is CORRECT.** No repair is needed. The reduced case is not settled by it, and iterating (4) cannot settle it (§3). New here: **the smallest case of (P) follows from (Cyl)** (§4).

Throughout, S is 2-groupoidal and its ordinary arrows ⊤ ⊗ D¹ → S are invertible.

## 2. The steps

| Step | Verdict |
|---|---|
| Ordinary arrows of P₁ are invertible | Correct. An arrow of S × I is (f, 0) followed by (x, u) at a *point* x, and V hits every point. The cocone lifts to Sub(P₁; {1}), so that mono has a section |
| P₂ is 3-groupoidal | Correct. S × D² is, by (D2), and V × I is. The same argument with Sub(P₂; ∅, 3) |
| The square quotient extends over P₁ ⊗ I | Correct. The collapsed sides are in the first factor, so over V only the second interval is left |
| Item 6 at (p, q) = (2, 1) | Correct. The premise on P₁ is about ordinary arrows, which is what was shown. The mixed cell of S ⊗ I → P₁ with 1_I has the *generic* parameter S. This is the step from points to a generic parameter |
| (5), P₂ ≃ S × I | Correct. Let g : S × D² → P₂, let δ be a face and c the collapse. Then g and g ∘ (S × δc) agree on S ⊗ D², and S ⊗ D² → S × D² is epic. Maps out of P₂ are a sub-space of maps out of S × D², which gives both inverse laws |
| The mark for item 7 | Correct. No arrow leaves the pole t, so t : ⊤ → D² is a cocartesian fibration, and so is A → S → S × D². Transport of the marked arrow (a, u) along f is (f_! a, u). So the marks are stable, with parameters |
| N over V is terminal | Correct. The chosen lifts give a section of A_V → V, so inverting along A_V inverts all of V × I. The source fibre is terminal already |
| N descends to P₂, so to S × I | Correct. This is descent for one pseudo pushout, with the terminal family over V × I. The composite S × D² → P₂ ≃ S × I is the collapse |
| The transition | Correct. The transition of N along (S ⊗ I) ⊗ I is S ⊗ I → S × I → L, because the unit preserves lifts. As N is pulled back along the collapse, the transition also factors through S. This uses that transitions are natural for maps of presentations. Since S ⊗ I → S × I is epic, S × I → L factors through S, and then L ≃ S |
| Stability of (4) under base change | Correct, by item 7 over S |
| The last reduction | Correct. S = [I, Y] is 2-groupoidal with invertible ordinary arrows. The evaluation extends to S × I by item 6 at (2, 1), and it collapses only if Y is a groupoid. On T = z ↓ S, the point 1_z is a mono because Hom_T(1_z, 1_z) ≃ ⊤ by initiality. So if T were a groupoid it would be ⊤, and the cylinder would be one ordinary arrow of Y |

*What it uses from §3:* only that ∐_z (z ↓ S) → S is cocartesian. This does not need the lemma there. Coproducts are universal and disjoint, so lifts are chosen on each summand.

*(P) is not used.* The passage to a generic parameter comes from item 6 at (2, 1), one dimension up. Item 7 then brings it back down, at the price that A must be cocartesian over S.

## 3. The reduced case is a fixed point of the method

Let T be 2-groupoidal with invertible ordinary arrows, an initial point e, and a contractible space of points.

1. *(4) says nothing about T.* T ≃ e ↓ T is the free fibration on e. So a cocartesian A → T with a point over e has a section, and restriction to A × I is no easier than T × I.
2. *T is invisible to built parameters.* For a groupoid U and u : U → T, the initial arrow e ⇒ u is invertible at the points of U, so over U, by the mono test for groupoids. So Map(U ⊗ K, T) ≃ ⊤ for every K from 𝒞. A nontrivial T differs from ⊤ only at parameters that are not built.

So a proof has to use a principle at a generic parameter, and a countermodel has to contain such an invisible object.

## 4. (Cyl) implies the smallest case

    (Cyl)   for every cocartesian E → A, the map E ⊗ D¹ → (A ⊗ D¹) ×_A E is an epimorphism

**Proposition.** Assume (Cyl). Let Y be 2-groupoidal with all ordinary arrows invertible. Then Y is a groupoid.

*Proof.*
1. Let ΣY be the suspension, with poles s, t. E := s ↓ ΣY is a cocartesian fibration over ΣY with fibres ⊤ and Y, and its transition along Y ⊗ I → ΣY is the identity of Y. It is relatively 2-groupoidal: this says that preserving maps between fibrewise cotensors are equivalences, and descent checks that on the fibres.
2. Let Z be the 3-groupoidal localisation of ΣY. By Lemma B of `truncation-from-homs.md` §2.1, with k = 2 and m = 3, E is pulled back from a fibration on Z. That lemma uses (Cyl), and it does not use (P).
3. The map Y ⊗ I → ΣY → Z inverts all mixed cells, by item 6 at (2, 1): the ordinary arrows of Y are invertible and Z is 3-groupoidal.
4. Let a : X ⊗ I → Y be any arrow, with ends a₀, a₁. The square X ⊗ I ⊗ I → Y ⊗ I → Z is constant on the two sides at the poles, so it is a 2-cell X ⊗ D² → Z from c ∘ (a₀ ⊗ I) to c ∘ (a₁ ⊗ I), where c : Y ⊗ I → Z. By 3 it is invertible.
5. So the transition of E along this 2-cell is an invertible cell. By 1, and naturality of transitions, that transition is a itself. So a is invertible. ∎

*Remarks.*
- §6 of the response is not needed for this. With it, one can take Y = T.
- (Cyl) is used only for the pullbacks of s ↓ ΣY along maps A → ΣY, with A generic.
- The same argument works without (Cyl) for any Y that is a hom object Hom_Z(z, z′) of a 3-groupoidal Z: the map Y ⊗ I → Z then inverts the mixed cells. This agrees with the known equivalence between the smallest case and the boundedness of ΣY.
- This gives the smallest case only. (P) for arbitrary W and Z, which Theorem 7 and the response's §5 use, does not follow from it by any argument I have.

## 5. Proof or countermodel?

I see no verdict from the listed items either way, and I found no countermodel. What can be said:
- *The reduction by itself* does not bring a proof closer, by §3. T is invisible to everything generated.
- *The target for a proof is now one statement.* (Cyl) for the slices s ↓ ΣT pulled back to a generic A would be enough. So follow-up questions 2 (smallest case) and 3 (the (Cyl) half) of the request are linked, and (Cyl) should be asked first.
- *A countermodel is constrained.* It must violate (Cyl), and its T may not be a hom object of any 3-groupoidal object. So it cannot contain a 3-groupoidal classifying object for its 2-groupoidal objects.
- *One attempt that fails.* Take pairs (A, B) with a map from the localisation of A at its cells of dimension ≥ 2 to an (∞,1)-category B, with ⊗ on A and × on B. Item 6 appears to hold there, and (⊤ → B) has only invertible ordinary arrows. But descent over the lax colimit D² = ΣD¹ fails, since the B-part of D² is D¹ and cannot carry the transition I × ⊤ → I.

## 6. Owners

- (Cyl) for the slices of ΣT, the second reading of §4, and the change to the request: "Verify coherence for homwise Steiner diagrams" (S82).
- Nothing changes for the cores line. Its cells and its point test have groupoidal parameters, and its request assumes the test for all W.
