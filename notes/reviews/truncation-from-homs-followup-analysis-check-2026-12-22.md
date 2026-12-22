# Independent check of the researchers' partial answer to the truncation follow-up

2026-12-22, thread "Check the DJ over L derivation". The file checked is `conjectures/answered/truncation-from-homs-at-points-followup-analysis-2026-12-22.md`, at commit 7da8cab5. The check is by hand, at argument level. The kernel is read from spec chapters 6, 8 and 9 as they stand on main.

## Verdict

- **§2 holds.** For bounded targets, (G) is equivalent to the point test (P) on cartesian cylinders. Without a bound, (G) still implies (P).
- **Spec chapter 8 has no point test at a generic W, and neither does any other chapter.** Step 4 of Lemma A uses (P) for a bounded target, so Lemma A proves "(P) for bounded targets ⟹ (G) for bounded targets". That is the sufficiency half of §2. It does not derive (GLT) from the kernel. My earlier review (`truncation-from-homs-bounded-detection-check-2026-12-22.md` §1, "Point test") was wrong to treat this as a citation. An erratum has been added there.
- **§3 holds**, together with the suspension obstruction and the three-way equivalence.
- **§4 holds**, with the two limitations the analysis states itself.
- **§5 holds.** It reduces the source variable to one representability condition. The condition is essentially colimit preservation of – ×_S A for a *cartesian* A → S, which is the same obstacle as our note's §5.
- **P3 is not closed.** Nothing in the answer addresses the cylinder formula over a generic cocartesian base. §6 of the answer names the same gap from the other side: "the descent proof … uses a cylinder pushout tested against arbitrary targets".

## 1. Is there a point test in the kernel?

(P): if b : W × I → Z collapses the interval along every U → W with U a groupoid, then it collapses over W.

I looked for (P), at a generic W, in four places.
- **Chapter 8.** (MIX-intro) and (×-out) take a map W ⊗ D¹ → Z to W × D¹ → Z, and stop there. No clause of §8.1 tests a pseudo cell at points.
- **Chapter 6, FULL.** FULL-uni factors W → D¹\ᵐZ through Full(D¹\ᵐZ; x. x inv) when the arrows at a generic point are `inv`. Concluding that the cell over W collapses needs the universal arrow over Full to be `inv` at the parameter Full. That is (P) at W = Full. FULL-mark explicitly refuses it: the pattern needs domain ⊤, "for c(x) = x, a map W → Full ending in ι is not a point, and judging it inv would be unsound".
- **Chapter 6, SUB.** SUB-uni tests ordinary cells at the non-tail levels and generic cells at the tail. Neither is a point test for cells over W.
- **Chapter 9.** LOC-fib (§9.2) and §9.7 give the localisation at a W-indexed family of vertical arrows, as the product-presented pushout G ⊔_{W × D¹} W × J. Its universal property tests the family *as a cell over W*. It does not test it pointwise. (LAM-inv) concerns Λ on cells of BREP binders only.

**So the kernel has no (P) at a generic W.** In the truncation prompt, §1 of the answer is right that the groupoid argument gives (P) only over groupoids. The cores prompts state (P) outright (item 6, "as soon as its restriction along every groupoid-parametrised point … is invertible", for every X). So within the cores prompts it is available, but the kernel does not have it. `groupoid-core.md` §1.14 says "the indexed-edge reading of item 6 … is LOC with its object-indexed product pushout, spec §9.7". As far as I can see, LOC supplies the pushout but not the "as soon as" pointwise clause. That sentence should be checked.

## 2. §2, (G) ⟺ (P) for bounded targets

*Necessity.* Restrict the Gray cylinder of b along U ⊗ Dᵏ → W. The groupoid factor rule and ι(Dᵏ × I) ≃ Dᵏ × I make it a map Dᵏ × I → R_U Z in 𝒞. Its edges at vertices are equivalences, so it collapses by pointwise detection of strong transformations in 𝒞. (G) then collapses the cylinder, and the epimorphism W ⊗ I → W × I carries the collapse to b. This holds.
- The step uses that ι preserves the products Dᵏ × I. The answer flags this, citing the generated-object sketch. It is a real input and should be listed with the items.

*Sufficiency.* The argument is a downward induction on j, and it is the same as Lemma A.
- Its mixed test covers every i, for a : X ⊗ Dⁱ → W, by the atom test in [Dᵗ, R_X Z].
- It also covers every v : Dˡ ⊗ Y → I, through the product localisation in 𝒞. This is the general form of the P1 repair I gave for Lemma A, where (MIX-intro) needs only i = l = 1.
- The last step is (P) for [Dʲ⁻¹, Z], which is bounded, because R_X commutes with cotensors and lax functor categories keep the bound.

So §2 and Lemma A agree once (P) is named. "At m = 2 what remains is exactly (P)" is correct: the mixed test is automatic there by item 6 with p = q = 1.

*Orders.* The remark that the reversed (G) needs the bound in the reversed order is correct. In the kernel the grpd marks read the slot in any gap (§8.1), so a kernel bound serves both orders.

## 3. §3, the higher-cell test, and the suspension obstruction

**The main argument.** W has its ordinary cells in degrees 1..p−1 invertible, Z is (p+1)-groupoidal, and the 2-cell collapses at points. I followed each step.
1. The 2-cell collapses over the core V, by the groupoid mono argument.
2. Item 6 at (p, 1) gives a factorisation through W × D².
3. Form L = (W × I) ⊔_{V × I} V. Its ordinary low cells are invertible: factor the cocone through Sub(L; {1..p−1}), using item 5, whose lifting rule tests ordinary cells. An arrow of W × I is a horizontal arrow followed by a vertical one, which collapses in L because its point lifts to V.
4. The square quotient extends to L ⊗ I, since over V it factors through V ⊗ I.
5. Item 6 at (p, 1), with the *generic* parameter X = W, inverts the mixed cell of W ⊗ I → L and 1_I. Its principal atom is the original 2-cell.

The argument holds, and the point hypothesis enters only through L, as it must. Kernel transfer is fine. Item 5's ordinary-cell test matches SUB-uni at the non-tail levels ("a generic j-cell of W", spec §6). Item 6's bullet is (MIX-intro)'s target clause.
- *Consequence (bounded, all ordinary positive cells invertible ⟹ 2-groupoidal).* This holds. Take W = [D², Z]; RW = [D², RZ] is a space. Pass to higher cells by the presentation Dʲ = D² ⊗ Dʲ⁻² rel boundary, applied in [Dʲ⁻², Z], which is again bounded with invertible ordinary cells.

**The suspension obstruction.**
- *Forward.* This holds, by Sub(ΣY; ∅, 2).
- *Converse.* The retraction ρη ≃ 1 comes from the glued fibration with pole fibres ⊤ and Y and the diagonal transition. That uses the arbitrary-map clause of item 3, and it holds. "F is free" is not needed.
- *Collapse.* For u : X ⊗ Dᵏ → Y, every k ≥ 1, item 6 at (p, 1) inverts the mixed cell of u and 1_I in ΣY. Both horizontal faces go to the poles, so this is ηu with its poles fixed. Then ρ gives that u collapses. The answer does k = 1 and "propagates". Item 6 covers all k at once, so no separate propagation is needed.

**The exact special case (1 ⟺ 2 ⟺ 3).** This holds.
- 2 ⟺ 3 is the obstruction.
- 2 ⇒ 1 uses item 6, the point premise of (G) at U = ⊤, k = 0 for the vertical arrows, and the 2-groupoidal wide sub-object.
- 1 ⇒ 2 uses W = [I, Y], where every globe test is verified as in the necessity half of §2. That again uses ι(Dᵏ × I) ≃ Dᵏ × I.

## 4. §4, the universal parameter

Let J := Sub(E; {1..p−1}). Ordinary (n+1)-cells of C are invertible, since they are n-cells of homs that are (n−1)-truncated. Read each hemisphere over J as a 2-cell of 𝒦(J, [Dʲ⁻², C]) with its boundary constant. Then §3 applies, with W = J and target [Dʲ⁻², C], which is bounded, and it holds.

The two limitations are stated correctly.
- J ≠ E in general.
- Over J the two collapses need not agree relative to their common boundary.

So §4 is a partial result about the swap. It does not give σ ≃ 1.

## 5. §5, the source variable

The sufficiency proof holds.
- Over a groupoidal u : G → S we have u*e ≃ 1, because a is an equivalence there (§1 of our note, Proposition Q).
- So u*e* is an equivalence. Cocartesian detection (Proposition 2, which needs (G) in the original order) makes e* an equivalence.
- An idempotent equivalence is ≃ 1. Evaluating at the section classified by 1_A gives e ≃ 1_A, so r_y is an equivalence.

The reduction to U = Core(C) is correct. So is the remark that the reversed (G) is never used.

The condition itself contains colimit preservation of – ×_S A for the cartesian A = E_y → S. That is the obstacle that `truncation-from-homs.md` §5 names for the dual trick. So §5 is a sharper statement of the same open step, not a way round it. N's fibres are mapping objects into the total object A, which is not known to be bounded. So detection for N needs either (G) for unbounded fibres, or Proposition 1′ with P3.

## 6. Bearing on P3 and on our §2.1

- **P3 stays open.** The answer derives (G) for bounded targets from (P) directly, without Lemma B. But detection (Proposition 1) tests the pushout P against *every* Z, which needs (G) for unbounded targets. Proposition 1′ replaces this with the bounded L_m, and that replacement is exactly where Lemma B, and so P3, comes in. The answer's §6 states this same dependence.
- **What changes in our §2.1.**
  - Lemma A needs (P) for bounded targets. So does Proposition 1′, including the monic case that replaces the gluing lemma.
  - Within the cores prompts this is harmless, since their item 6 contains (P). For the kernel, the gluing lemma needs (P) for bounded targets as an added input. It still does not need (GLT) or P3.
  - (T-hom-pt^b) needs descent^op, (P) for bounded targets in both orders, and P3.
- **For the revised request.** The answer shows that for bounded objects only (P), equivalently the 2-groupoidal-implies-groupoid question (special case 2), separates the two notions of groupoid. That is the sharp question to put first. P3 is a separate, purely descent-theoretic question that our side can still attempt.

## Owners

- The revised request and the §2.1 repairs, now including "(P) is an input", belong to "Verify coherence for homwise Steiner diagrams".
- The LOC sentence in `groupoid-core.md` §1.14, and the fact that the gluing-lemma replacement needs (P) in the kernel, belong to "Get the groupoid core by comprehension".
