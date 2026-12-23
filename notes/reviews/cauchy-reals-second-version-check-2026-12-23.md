# Check of Theorems 38a, 38b and 38c (Cauchy reals, second version) and of the prompt on families over infinitary initial algebras

*2026-12-23. Thread "Check kernel derivations and decidability", at the coordinator's request (PRs 3853, 3857). By hand, argument level, against `notes/sketched-rows-written-out.md` §15.7 as of PR 3857 and `notes/conjectures/answered/families-over-infinitary-initial-algebras-prompt-2026-12-23.md`. The places to press were 38a steps 2 and 4, the limits of cuts in 38b, the join in step 3 of 38c, G38-2, and the general sketch in the prompt. This reading follows G38-1 of `sketched-rows-reals-and-bisimulation-check-2026-12-23.md`.*

## 0. Verdict

- **G38-1 is repaired.** The new closure rules (symmetry, the triangle inequality with source N ×_R N, and the rule x_δ ∼_{δ+θ} lim x) are first entries into N over a term of ℚ₊. So the declaration is still one the sheet accepts.
- **Theorem 38a holds.** I checked steps 1 to 8, steps 2 and 4 in full. Five small points should be written in (R-1 to R-5).
- **Theorem 38b holds.** The limits of cuts are right, with one ε′ for both directions (R-6).
- **Theorem 38c holds.** Step 3 is right.
- **G38-2 is stated correctly as open.** One remark on where a counterexample has to live is in §4.
- **The prompt is correct and self-contained.** Two changes are wanted (P-1, P-2).

## 1. Theorem 38a

**Step 1.** Induction on N keeps R fixed. (R, Q) is a structure for a locus Q ⊂ N, because approximations with respect to Q are approximations with respect to N, so lim restricts. Separation and joining hold in Q as in N. The composite is an endomorphism of the first structure, so it is the identity, and N ⊂ Q. Reflexivity, monotonicity, roundedness (in the last rule only θ/2 is used, with no induction hypothesis) and density all hold.

**Step 2 (a place to press).**
- *Y as a structure.* N_Y is the object of the (ε, a, b) with a ∼_ε b. Its fibres are propositions, so joining holds. A morphism (h, h_N) is a short h, since h_N is unique if it exists. Every short h keeps lim: h(lim x) ∼_{2δ+2θ} lim(h x) for all δ, θ, then separation. So extensions are unique.
- *Lipschitz.* x ↦ (δ ↦ x_{δ/L}) sends approximations for ∼_{L·} to approximations for ∼, and the last rule goes over. This holds.
- *Two variables.* The short maps R → R form a set, a subobject of the internal hom. Separation holds pointwise. The limit is short, and this uses roundedness of R from step 1. g_δ ∼_{δ+θ} lim g holds with ε′ = δ + θ/2. For q ↦ F_q, the locus "F_q v ∼_{ε″} F_r v for all ε″ > ε′" contains ℚ, by shortness in the first variable. It is closed under lim, at cost 2δ + 2θ, which can be made as small as needed. Then some ε‴ in (ε′, ε) gives closeness in the function space. This holds.

**Step 3.** Equations between maps that are Lipschitz in each variable go to R. Inequalities are equations of max, so they go too. This holds.

**Step 4 (a place to press).** The locus of N where |u − v| ≤ rat ε holds is closed under each of the four rules:
- *Rule 1* needs rat |q − r| = |rat q − rat r| and max(rat a, rat b) = rat(max(a, b)). Both hold, because the maps extend those of ℚ (R-1).
- *Symmetry* is an equation.
- *The triangle rule* needs |u − w| ≤ |u − v| + |v − w| and that + keeps ≤. These are equations in three variables, from step 3.
- *The last rule:* its premise is the points of N in the source, so the induction hypothesis gives |x_δ − x_η| ≤ δ + η. The inequality |x_δ − w| ≤ δ + θ then holds at every w = x_η with η ≤ θ, so at lim x by step 3.

Roundedness then gives |u − v| ≤ ε′ < ε, and this is u, v at distance < ε in the sense of the note's <, with q = ε′, r = ε. This holds.

**Step 5.** The arithmetic adds up: ε′ + 2θ + θ from the rational step and 2θ from the two approximations make ε. The other branch gives rat a ≡ rat b with a ≠ b, and then all rationals have the same image. The last clause, |x_δ − lim x| ≤ δ, goes from "< δ + θ for all θ" to "≤ δ". That step needs ≤ to be closed (R-2): max(a, rat(δ + θ)) = rat(δ + θ) for all θ, and both sides are continuous in θ.

**Steps 6 to 8.**
- *R-3.* In step 7, u² is defined from "merely u ∈ [−n, n]". This needs unique choice: a weakly constant map from a proposition into a set factors through it. Say so, and say that S_m and S_n agree on [−n, n] for m ≥ n, through S_m ∘ clamp_n = S_n ∘ clamp_n.
- *R-4.* In steps 7 and 8, "by 3 on each interval" uses step 3 for maps composed with clamp_n. Say this, since the product is only defined through the clamps.
- *R-5.* In step 8, "|u| > 0 gives u > 0 or u < 0" needs three cases. Take s with |u − s| < r/4, where |u| ≥ rat r. If s ≥ r/2, then u > 0. If s ≤ −r/2, then u < 0. If |s| < r/2, then rat r ≤ rat(3r/4), so R collapses by the end of step 5, and both disjuncts hold. The note does not give the third case.

## 2. Theorem 38b (the limits of cuts, a place to press)

- *Upper cuts are upward closed*, from the "iff" with q′ := q. Separation holds: from U(q) take q′ < q with U(q′), and apply ∼_{q−q′}.
- *lim U is an upper cut*: move the ∃ over q′ outside. ⋁ over δ ∈ ℚ₊ uses an enumeration of ℚ₊.
- *The limit rule.* Direction 1 gives U_η(q + η). Direction 2, with δ := θ/3, gives (lim U)(q + 2θ/3 + η). The definition of ∼ asks for one ε′ < η + θ for both directions. Take ε′ := η + 2θ/3, using upward closure in direction 1 (R-6: say this).
- *The map from ℚ.* f is short with ε′ := |r − s|, and f 0 ≢ f 1 at q = 1.
- *The equivalences* (i) to (iii) hold. (i) ⟹ (ii) reflects the order because < is decidable in ℚ.
- *Countable choice.* Σ = Bool^ℕ / ∼, and ⋁ by choosing representatives. The result does not depend on the choice, by extensionality.

## 3. Theorem 38c (the join, a place to press)

- *The objects.* W is a W-type, with sup over Σ_i Fun(C_i, W). T is the image of an inductive family over W with no equations, so its fibres are given by inversion. Σ is extensional, and truth is a locus of Σ, because the quotient is effective.
- *Step 3.* Y = {(n, a) | [a] = s_n} → ℕ is a surjection from a set, because the quotient map is surjective. A refinement C_i → Y over ℕ is a w : C_i → W with [w_c] = s_{p(c)}. Then T(sup(i, w)) ⟺ ∃c T(s_{p(c)}) ⟺ ∃n T(s_n), by surjectivity of p. The class is fixed by its truth value, so the map from "merely (i, w)" into the set Σ is weakly constant and factors (unique choice again, as in R-3). This holds.
- *The remark on why the proof does not give its own hypothesis* is right.

## 4. G38-2

- *The claim is right as stated:* nothing in the note or the literature I know of shows 0 ≢ 1 without a hypothesis.
- *What it rules out.* Roberts ([arXiv:1311.3074](https://arxiv.org/abs/1311.3074)) gives a topos in which WISC fails internally at its natural numbers object. So the hypothesis of 38c is not provable even in toposes. That topos has a subobject classifier, though, so (∗∗) holds there. A counterexample to (∗∗) needs a category with neither a subobject classifier nor WISC(ℕ) in which every first structure still exists.
- *Candidates.* Setoid or realizability models of a type theory without universes, in the style of Smith's independence proof.
- *The note should say this*, so that the open question has its shape.

## 5. The prompt

- *Correct and self-contained.* It has no project words, its definitions are given, and its citations check out: Fiore–Pitts–Steenkamp use WISC, Smith 1988, and Roberts as above. The known (∗∗) ⟸ "an extensional Σ′ with countable joins" is 38b. The WISC(ℕ) proof is 38c.
- *The general sketch* ("covers of every arity … the algebra A × Σ′"). I checked it for domains A^B:
  - Σ′ gets each operation (Σ′)^B → Σ′ from the covers of B, as in 38c, with ∀ handled the same way as ∃ through a surjection.
  - The equations of A hold on the second factor, because the clauses respect them for arbitrary subobjects and Σ′ is extensional.
  - The section A → A × Σ′ comes from initiality.

  So it holds for that class.
- **P-1.** Setting 3 allows domains built with Σ, Π and finite limits, which may mention other sorts. An example is lim, whose domain is cut out by the second sort ∼. The sketch covers only A^B. The bullet should say what is needed for a dependent arity B(d) over a domain D: covers in the slice over D, which is WISC in slices. It should also say that conditions in the domain may mention only the sorts of A, not Σ′. Question 2 should then say that the known positive case is this class, so that the question is the general one.
- **P-2.** Question 2 should say that Roberts's topos fails WISC already at ℕ, which is stronger. It should also add the remark of §4: since that topos has Ω, a counterexample to question 1 must lack both.

## 6. Items

| Item | Owner |
|---|---|
| R-1 to R-6: write-ins in §15.7 (rat commutes with max and \|–\|; closedness of ≤; unique choice for u² and for ⋁; clamps in step 3's use; the third case in step 8; one ε′ for the limit of cuts) | "List wanted results from the literature" (author) |
| G38-2: add the shape of a counterexample (no Ω, no WISC(ℕ)) | the author |
| P-1, P-2: the prompt | the author |
