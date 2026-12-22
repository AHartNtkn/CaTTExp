# Check of `truncation-from-homs.md` §§2–6, and of the drafted follow-up message

2026-12-22, thread "Check the DJ over L derivation". By hand, at argument level, in presentable models, like the note. The note is at commit d90345ea. The message is `/mnt/project-files/truncation/follow-up-message.md`.

## Verdict

**The note holds at argument level, with two repairs (N1, N2) and three smaller points.** Propositions 2, 3 and 4, Corollary 5 (as an "iff") and Theorem 6 all go through. No step needs a new axiom beyond those the note names, except that Theorem 6 needs (GLT) in the reversed order too, which the note states and the message leaves out.

**The message can go out after one fix (M1).** Its consequence 4 must also assume (G) with the factors of ⊗ swapped. A corrected copy is at `/mnt/project-files/truncation/follow-up-message-checked.md`. Everything else in it matches what holds.

## 1. Proposition 2 (points suffice for cocartesian maps)

**N1, the evaluation map.** V is defined as ∐ Core([Dᵏ, W]) × Dᵏ → W "by evaluation". But [Dᵏ, W] is right adjoint to – ⊗ Dᵏ, so evaluation is a map G ⊗ Dᵏ → W, G := Core([Dᵏ, W]). It factors through G × Dᵏ only if G ⊗ Dᵏ → G × Dᵏ is an equivalence for groupoidal G. That is true in Cat_ω, but it is not one of the note's inputs. The same identity is used again when G × Dᵏ is presented as a pushout of (G × Dᵏ⁻¹) ⊗ D¹, which needs G × (Dᵏ⁻¹ ⊗ D¹) ≃ (G × Dᵏ⁻¹) ⊗ D¹.

*Repair.* Put V := ∐_k G_k ⊗ Dᵏ. Every U ⊗ Dᵏ → W with U a groupoid is U → [Dᵏ, W], which factors through the core, so it factors through G_k ⊗ Dᵏ. Write Dᵏ = (Dᵏ⁻¹ ⊗ D¹) with each end Dᵏ⁻¹ ⊗ {i} collapsed to a point. G ⊗ – preserves colimits and ⊗ is associative, so G ⊗ Dᵏ is (G ⊗ Dᵏ⁻¹) ⊗ D¹ with each end collapsed to G ⊗ ⊤ = G. Nothing else changes.

**The descent step (asked about specifically).** The note says that descent reduces a cocartesian map over G ⊗ Dᵏ to its components over the two copies of G. That is right, but it takes two uses of descent, and the note shows only one.
1. *The pushout.* The pieces are A := (G ⊗ Dᵏ⁻¹) ⊗ D¹ and G ⊔ G, glued along the two ends of A. By the colimit clause of descent, a cocartesian map over the pushout is an equivalence iff it is one over A and over G ⊔ G.
2. *The cylinder.* A is the lax colimit of the identity of X := G ⊗ Dᵏ⁻¹. By the lax-colimit clause, cocartesian fibrations over A are triples (E₀, E₁, a transition E₀ → E₁ over X), and the maps clause makes cocartesian maps the compatible pairs. So a cocartesian map over A is an equivalence iff its two components over X are. Each of these is pulled back from G along the collapse X → G, where it is an equivalence by hypothesis.

So no induction on k is needed. My first worry was that A is a lax colimit over a non-point X, and so would need its own reduction. That worry is unfounded: the lax-colimit clause applies to a generic X, and the ends are pulled back from G. The step holds. The proof should spell out step 2, since it is where cocartesianness is used. For a map that is not cocartesian, the maps clause gives nothing, which matches the note's closing remark.

## 2. Proposition 3 (C is `grpd_{n+1}`)

Holds. I checked the presentation of Dᵐ as D¹ ⊗ Dᵐ⁻¹ with D¹ ⊗ ∂Dᵐ⁻¹ collapsed to ∂Dᵐ⁻¹ at m = 1, 2, 3. The top cell D¹ ⊗ (top) becomes the m-cell between the two ends. The collapse σ_m is the collapse of the factor D¹. The equivalence "h is `inv` iff h′ factors through W" holds in both directions, because the boundary condition is automatic once h′ is constant along D¹. Restricting along U ⊗ Dᵏ → W commutes with currying, and U ⊗ Dᵏ is built.

*Point (inputs).* "Built parameters" (§5.3 item 1) uses item 2 of the corollary to Proposition Q, which uses (D2). So Proposition 3 rests on Proposition E, Lemma C and Proposition Q, all argued and checked, as well as on (GLT). §0 should say so. It also uses Core(–) with its universal property for maps from groupoids, as Proposition 4 does. That is fine in models, but in the kernel it is the open line "Get the groupoid core by comprehension".

## 3. Proposition 4 (groupoidal source, generic target)

**Is K ↓ C → K × C cocartesian?** Yes. It is the pullback of [D¹, C] → C × C, which is cartesian in the source variable (the dual free fibration of the prompt's item 3, or the coop-dual used in Lemma C step 3) and cocartesian in the target variable. Over a groupoid K, the cartesian lift along an invertible a is the cocartesian lift along a⁻¹. So arrows (a, g) of K × C lift. Higher levels are the same, because every cell of K is invertible.

**Are E_K and B_K cocartesian?** Yes. They are the fibrewise cotensors by ∂Dⁿ⁺¹ and Dⁿ⁻¹, by the suspension identification of `reviews/filler-half-k2-prime-check-2026-12-22.md` ([∂Dᵐ, K] ≃ K ×_L [D¹, L] ×_L K). The argument of Proposition E step 3 does not use that S is a pasting object, so it applies.

*Point (orientation).* The suspension in Proposition E step 3 is A ⊗ D¹ with its ends collapsed. The one in the prompt check is D¹ ⊗ A. Both give globes, but up to a duality that swaps the two n-faces of Dⁿ. This does no harm: ∂Dᵐ is self-dual, and the reduction of §1 is symmetric in which face r restricts to. One line in the proof would remove the doubt.

**Is r_K cocartesian?** Yes. Restriction to a face commutes with the lifts, because the lifts are natural in the cotensoring object. The fibre over a point (x, y) : U → K × C is r over U × U, which is an equivalence by §1 (Proposition Q). Proposition 2 then applies with W = K × C.

## 4. Corollary 5

**N2, the cocartesian fibrations are asserted without argument.** The claim that E → C and B → C, the target projections, are cocartesian, with r cocartesian, is the whole content of the corollary. It holds, as follows.
- [D¹, C] → C at the target is the free cocartesian fibration 1_C ↓ C of item 3, with q = 1_C. Its cocartesian cells have an identity source component.
- Its fibrewise A-cotensor over C is cocartesian, by the argument of Proposition E step 3.
- E is the pullback of that cotensor along Δ : C → [A, C] at the sources, with A = ∂Dⁿ⁺¹. The same holds for B with A = Dⁿ⁻¹. The cocartesian cells lie over identities of [A, C], so they restrict to the pullback. Universality survives, because a factorisation keeps the source component of the original cell, and that component lies over Δ.

With this, Proposition 2 over W = C gives: r is an equivalence iff every r_y is, for y : U → C with U a groupoid. Together with §1 (C is `trunc n` iff r is an equivalence), **Corollary 5 really is an equivalence.** The direction from `trunc n` is trivial.

*The remark after it.* E_y and B_y are cartesian over C in the source. This follows by the mirror of the same argument, from the dual free fibration C ↓ y, without descent. r_y is an equivalence at every point of C, by §1.

## 5. Theorem 6, and §§5–6

Theorem 6 holds. The mirrored inputs are descent^op (all clauses, including lax colimits and maps, for Proposition 2^op) and (GLT) with the factors of ⊗ swapped (for Proposition 1^op). These are both named in the theorem. The mirrors of §1, of Proposition Q and of Proposition E step 3 need nothing new. In the mirror, Proposition 4 gives r over C × K, and over C × U this is exactly the condition of Corollary 5.

*Point.* The sentence "a countermodel must violate (GLT) or treat the two variances differently" should say "(GLT) in one of its two orders".

The remark on the dual trick (§5) and the loop test (§6) hold as stated. Proposition 2 detects; it does not construct the missing map.

## 6. The drafted message

Checked claim by claim against §§1–5 above.
- **(G)** is (GLT). It matches.
- **Detection** is the r5 proof together with Proposition 2. It is correct, and the last sentence correctly needs cocartesian cells to be preserved. The message does not mention V, so N1 does not affect it.
- **Consequences 1 and 2** are Propositions 3 and 4. They are correct.
- **Consequence 3** is Corollary 5. It is correct. It is even an "iff", but "as soon as" is all that the argument needs.
- **Consequence 4. M1, needs a fix.** It needs (G) with the factors of ⊗ swapped as well as the cartesian form of item 3 (Theorem 6). As written, it claims more than is shown.
- **Question 1, weaker form.** It is enough without the swapped (G). It is exactly what Corollary 5 needs, because r_y preserves cartesian cells and is an equivalence at points.
- **Questions 2 and 3** should name (G) "in either order". That is a wording point and follows from M1.

So the message can go out with M1 applied. The corrected copy changes only consequence 4 and the mentions of (G) in questions 2 and 3.

## Owners

N1, N2 and the three points are text repairs to `truncation-from-homs.md`, owned by "Verify coherence for homwise Steiner diagrams". M1 is in the corrected copy of the message, and that thread should adopt it. Open items 1–3 of the note's §7 keep the same owner.
