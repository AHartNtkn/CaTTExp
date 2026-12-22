# Density at the smallest case: check of the shape-marks note, and (SUSP) for finite posets

*2026-12-22, ledger S64(c⁗)(ix). By "Verify the repaired inner interchange proof". Checks `shape-marks-against-density-2026-12-22.md` §§2–6 (PRs 2196, 2199, 2205). By hand, sketch level, nothing machine-checked. Notation as there and in r6: (D)² is density for (∞,1)-objects, D⁺ is detection for preserving maps of fibrations, F := A ↓ A with source a and target b.*

> **§3 read a second time 2026-12-22 (`density-susp-posets-second-reading-2026-12-22.md`): the theorem holds.** Two steps are written out there, and two phrases of §5's line for r6 should change.

## Verdict

1. **§§2, 3 and 5 are right:** the three kinds of mark are excluded, under the conventions of §1.
2. **§4 is right** as a reduction.
3. **§6 is right.** Two steps need more argument, given in §2 here. I had found the same proof before reading it.
4. **The hypothesis of §6 can be weakened a lot.** For Q a finite poset, Q = I included, base change along the relevant maps preserves pseudo colimits *by items 7 and 8*. What is missing from items 1–8 is only that such a base change has a right adjoint. So:

> **Theorem.** In a structure interpreting items 1–8 and
> **(EXP)** base change along cocartesian and along cartesian fibrations has a right adjoint,
> let A → I have both fibres a point and crossing hom a finite poset Q. Then ΣQ → A is an equivalence.

(EXP) holds in the ambient (Gepner–Heine Col, Theorem 4.7.3, as cited in `kernel-soundness.md` §2.1; the cartesian case by duality). It also holds in any presentable structure where these base changes preserve all small colimits. So **a countermodel to the smallest case can't be of that kind.**

5. **Density is still open.** The method stops at non-trivial retracts in Q (§4).

## 1. The exclusions (§§2–5 of the note)

- *The tool.* Right. J → W fully faithful is an equivalence over J, and J receives every globe of W, so detection applies. For a fully faithful mono, (CF-hom) and (CF-wh) are automatic, and (CF-1) is (∗).
- *§2.* The three cases for (x₀, y₀) are complete. The parameter Z may be taken to be D² with its marks, since a lift is tested on marks.
- *§3.* I went through the pseudo cylinders of E⁺ with a new mark at one end. The one that could cause trouble starts at the 2-cell χ_b into b and ends at (χ, k), moving b to y. It is not pseudo: χ is φ′χ_b composed with γ, and γ is not invertible. So the list in the note is complete. Vertical composites with γ don't create marks, because (γ, k) is not marked.
- *§4.* Right: a lift of V → A is (∗) for the universal cylinder.
- *§5.* Right. In E = D² ↓ D² the hom from x to y is a chain of three arrows and χ is its long edge, so again no pseudo cylinder from another point over 1 ends at a new mark.

All three depend on the convention that homs see marks only through their parameters.

## 2. The two steps of §6 that need more

**Fullness of N₂.** "Right adjoints preserve this" is not an argument: one needs that base change along e sends P ⊗ I, relative to its ends, to something that lifts along M → A. Repair:
- [I, N₂] → N₂ × N₂ and the pullback of [I, F] are fibrations in each variable, so by D⁺ and D⁻ it is enough to take P groupoidal.
- Then (P × I) ×_A G^▷ is an (∞,1)-object, since a 2-cell in it is a pair of 2-cells of (∞,1)-objects.
- *Every map from an (∞,1)-object to A lifts to M*, by (D)². So the condition holds.

**The step (CF-1)** is right: the part K of Z × {1} over t has b|_K ⇒ t pseudo, so it maps to Z ×_A (A/^♮t). Here A/^♮t is the pseudo slice. Its homs are ⊤ or homs of Core(Q), so by (D)² it is G^▷. For the second condition, compose the cylinder with the pseudo cell from an arrow of A to its end, given by the connection max on I × I.

## 3. Proof of the theorem

**The pieces.** Fix q ∈ Q. Three steps lead to A:
- O := s ↓ A → A, a cocartesian fibration with fibres ⊤ and Q. An arrow from (s, 1) to (t, p) is a k with k ≤ p.
- V := O ↓ (t, q) → O, the source projection, a cartesian fibration. Over s it is Q/q = {h ≤ q}. Over (t, p) it is a point if p ≤ q, and empty otherwise. An arrow from (s, h) to (t, p) is a k with h ≤ k ≤ p.
- W_q ⊆ V, the fibre over 1 of a map V → I. By the dual of the cone's universal property, V → I is given by a map on the part of V over s. Take Q/q → I, sending q to 1 and everything else to 0. The part over t goes to 1. W_q → V is a base change of {1} → I, hence a cocartesian fibration.

So W_q has the points (s, q) and (t, p) for p ≤ q. An arrow (s, q) → (t, p) needs q ≤ k ≤ p ≤ q, so there is exactly one for p = q and none otherwise. In particular:
- W_q is an (∞,1)-object, so W_q → A lifts to M;
- it contains the arrow I_q → A at q;
- **base change along W_q → A preserves pseudo colimits**, being a composite of three base changes along fibrations, and by (EXP) it has a right adjoint.

(With the other orientation of the Gray cylinder, replace Q by its opposite.)

**The sub-object.** Let N ⊆ F be the largest sub-object whose fibre over t is that of M ↓ A (note, §5). Let N′ ⊆ N consist of the Z → N such that, for every q ∈ Q, the source map of Z ×_{b, A} W_q lifts to M. (EXP) and finite limits provide it, since Q is finite.

1. *It is full in F*, by §2's argument with W_q in place of G^▷.
2. *It contains M ↓ A*, with the same fibres: over s both are ⊤, and over t this is the definition of N.
3. *It contains the identity section A → F.* The fibre part is trivial, and W_q → A lifts to M.
4. *It is closed under pushing.* Let Z → N′ and let b ⇒ b′ be a pseudo cylinder. Both conditions at b′ concern a map K → Z with b|_K ⇒ t pseudo, or, for W_q, the source map on Z ×_{b′} W_q. Treat them in turn.
   - *First condition.* K maps to T := A/^♮t = G^▷ over b, where G is the finite set of points of Q. T is the pseudo pushout of the arrows U_q = {q → t} along t. Let K_q be the part of K over U_q. It maps to Z ×_A I_q, hence to Z ×_A W_q, so a lifts to M on K_q. *These glue.* T ↓ K → T is a cartesian fibration, so T ↓ K is the pseudo pushout of its parts over the U_q. U_q is a cosieve of T, so the target map sends the part over U_q into K_q. So a, composed with the target map T ↓ K → K, lifts to M. Restricting along the identity section K → T ↓ K, a lifts to M on K.
   - *Second condition.* Z ×_{b′} W_q has a part over s, where b′ = s and so b = s, and a part over t. The map W_q → A factors through a pseudo cell to t: W_q is an (∞,1)-object over I, and each of its arrows s → t is q, so W_q → A lifts along T → A, by (s, q) ↦ q and (t, p) ↦ t. Compose this cell with b ⇒ b′. So again b restricted to K := Z ×_{b′} W_q has a pseudo cell to t, and the first argument applies.
5. *So N′ → A is a cocartesian fibration:* (CF-1) restricts from F by 1 and 4, and (CF-hom), (CF-wh) by 1. M ↓ A → N′ preserves cocartesian cells and is an equivalence on fibres, so it is an equivalence by D⁺.
6. The section of 3 now lands in M ↓ A. Its source is a map A → M over A. So the mono M → A has a section, and M ≃ A. ∎

**Where the lax clause enters.** In D⁺, and in the universal property of the cones.

## 4. Where the method stops

- *Retracts.* For Q not a poset, an arrow (s, 1_q) → (t, p → q) needs maps q → k → p → q with composite 1_q. If q is a non-trivial retract, W_q contains more than I_q, and {1_q} is not a cosieve in Q/q. This is the case the note found: there base change along e does not preserve colimits, even in the ambient. The first case not covered is **Q the walking retraction**, with i : q → q′, r : q′ → q and r i = 1.
- *(EXP).* Items 1–8 don't list it, and I have not derived it. I have also not shown that it is independent. Only one instance is used, for the sub-object N′. A finite term for N′ at Q = I would remove the hypothesis. My attempt to get it from cartesian exponentials failed, because the diagonal of A is not a fibration.
- *General fibres.* I did not treat A₀ a groupoid and A₁ arbitrary, which density needs.

## 5. What this means for the request (r6)

Nothing in r6 is contradicted. But its fallback names "the smallest case we cannot decide", with crossing hom I. That case is now decided under (EXP). I suggest:

**A line for "Known":**

> - *The smallest case, under exponentiability (sketch).* Suppose in addition that base change along cocartesian and along cartesian fibrations has a right adjoint, as it does in the ambient. Let A → I have both fibres a point, with crossing hom a finite poset Q. Then ΣQ → A is an equivalence. Outline: with M = ΣQ, the free fibration A ↓ A has a full sub-object N′ that contains M ↓ A and the identity section, has the fibres of M ↓ A, and is closed under cocartesian pushes. By detection N′ = M ↓ A, so M → A has a section. N′ is cut out by the condition that the source map lifts to M after base change along certain maps W_q → A. Each is a composite of cocartesian and cartesian fibrations that picks out the arrow q. If q is a non-trivial retract of another object of Q, no such map is available, and base change along the arrow q does not preserve colimits even in the ambient.

**For the fallback**, replace the last example by:

> The smallest cases we cannot decide: let A → I have both fibres a point. (i) With crossing hom I, is ΣI → A an equivalence without the exponentiability assumption above? (ii) With crossing hom Q the walking retraction (q, q′, i : q → q′, r : q′ → q, r i ≅ 1), is ΣQ → A an equivalence, with or without it?

## 6. As an extra former: how far, and what would be enough

**How far (EXP) goes.** Add to items 1–8: for a cocartesian or cartesian fibration p : E → B, the functor E ×_B – has a right adjoint Π_p.
- *Covered:* A₀ and A₁ points, Q any finite poset. Q groupoidal is covered already without (EXP), by r6's result (a).
- *Probably covered, not written out:* Q an (∞,1)-object without non-trivial retracts, provided two things are given. Its groupoid of points must be used as a parameter in place of a finite set. And for each q there must be a map Q/q → I that picks out exactly 1_q. For a poset one writes this map down. For a general Q it has to be assumed.
- *Not covered:* Q with a non-trivial retract, Q with non-invertible 2-cells, and general A₀, A₁. So (EXP) does not give density by this proof.

**Is a retract exactly where it breaks?** For the method, yes, when Q is a finite 1-category. The proof needs {1_q} to be a cosieve in Q/q. An arrow out of 1_q in Q/q is an i : q → h with a retraction h → q. So the condition is that every such i is invertible. This says nothing about whether the theorem fails there: in the ambient it is true.

**Splitting idempotents does not help.** In the walking retraction the idempotent i r is split already, and the splitting is the problem. Adding splittings makes more retracts. *One variation:* replace {1_q} by the cosieve it generates, which consists of all split epimorphisms h → q. Base change then preserves colimits again. But the larger W_q has crossing homs that are categories of factorisations of 1_q, which are not groupoids. So "W_q → A lifts to M" is no longer an instance of (D)², and needs density again. I have no proof along this line.

**A rule that would be enough.** For Z → I put H_Z := Z₀ ×_Z [I, Z] ×_Z Z₁, the object of crossing arrows. It is a two-sided fibration over Z₀ × Z₁.

> **(COLL)** For Z and A over I, restriction is an equivalence from maps Z → A over I to triples (f₀ : Z₀ → A₀, f₁ : Z₁ → A₁, φ : H_Z → H_A over f₀ × f₁, preserving the cartesian and cocartesian cells), and likewise for cells.

- *It gives density at every finite level.* Take A → I, k : A → W and J → W fully faithful, with k lifting on A₀ and A₁. Put M := A ×_W J. Then M₀ = A₀ and M₁ = A₁, and H_M = H_A by full faithfulness. So the identities give a map A → M over A, which is (SEG). By `k-core-by-homs.md` §3 that gives (EF), and by induction on k it gives (D)^k for every k. So all the terms T_k would have their lifting rules. Density for W with non-invertible cells at every level is not reached, because that induction starts from a finite level.
- *It should be sound* [argued, unchecked]. In the ambient, objects over I are bimodules between their fibres, and maps over I are maps of bimodules. The product here is the cartesian one, not ⊗. The existing notes on the cartesian collage (`dj-over-l.md` §§14–15) are the place to check it.
- *It is not a cheap way out.* (SEG) is close to a special case of it. It is a universal property of the interval, "an object over I is determined by its fibres and its crossing arrows", and it has the form of a LIFT rule with finite data, like the other rules. Whether it is natural enough for the kernel is a design question. It would settle the k-cores without SUB.

**Does the kernel have (EXP) in some form?** Only special cases:
- *constant fibrations:* cartesian exponentials, chapter 9 §9.6;
- *{1} → I and {0} → I:* the cones X^◁ and X^▷;
- *over a set:* R-cot⁺ (spec §9, line on R-cot⁺);
- *not (G-abs).* It is about sections over a groupoid G, where families are glued from their fibres. The base here is A, which is not a groupoid, and what is needed is an object over A that represents sections, not sections alone;
- *not the lax hom.* The residuals are right adjoint to W ⊗ –, which is base change along a projection only.

`truncation-from-homs.md` met the same gap: it needs "a dependent product along the cartesian fibration X → S, and no current rule is known to form it over a generic base". So (EXP) has a second use. Its soundness is the cited Gepner–Heine theorem. Its gluing for C5⁺, its form as a head, and its marks have not been looked at.

## 7. Open items

| Item | Owner |
|---|---|
| Put §5 into r6 | "Get the groupoid core by comprehension" |
| A second reading of §3, steps 1 and 4 first | the coordinator to assign |
| (SUSP) at the walking retraction, and general A₀, A₁, under (EXP) | "Check the strict inner interchange proof" |
| (COLL): soundness in the ambient, and whether it is a good rule; (EXP) as a kernel rule | the coordinator to assign; it bears on "Get the groupoid core by comprehension" |
| (EXP), or a finite term for N′, from items 1–8 | "Verify coherence for homwise Steiner diagrams" |
