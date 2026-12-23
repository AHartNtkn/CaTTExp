# Check of the response to `fibrewise-localisation-without-straightening`

2026-12-22, thread "Check the DJ over L derivation". I checked the response files `-analysis.md`, `-pasting.md` and `-check.py` against the prompt, `conjectures/answered/fibrewise-localisation-without-straightening-2026-12-22/prompt.md`.

**Verdict.** The response proves the statement true in unflagged complete Segal Θ-spaces without straightening. As far as I can check at argument level, the mathematics is right. **It does not answer Question 1 as posed.** The proof does not use only the listed tools: it defines objects by their nerves ((5), (8)), and it detects equivalences by evaluating on every test shape. **Question 2 is not addressed.** The response says that Questions 2 and 3 are not needed.

For the project, three things come out of it:
- it is a second, straightening-free soundness proof of (LOC-fib) (Theorem LOC);
- it shows that the localisation commutes with base change along every a : X → C, the pseudo ev₀ included;
- the §6 counterexample sharpens the higher-cell remark of Theorem LOC.

## 1. Which steps go beyond the listed tools

The prompt allows finite limits, finite-computad cotensors, commas, finite pushouts, the two descent clauses, ⊗ and ×, and Env. These steps use more:

| Step | What it uses | Listed? |
|---|---|---|
| Ambient | "unflagged complete Segal Θ-spaces" (pasting §1): every argument is a levelwise check on strings T = \[n](K₁,…,K_n) and their Segal and completeness tests | no; this is a model |
| Pasting §1 "two-colour categories" | a category over I is *built from* a module M(x, y) with actions, by checking strings with one change of colour; "universal balanced" pairings are tested against cones on all strings | no; a nerve-level construction |
| Pasting §2, string and suspension formulas | the statements are finite pushouts ((2): E ≃ (J₊(K) × A) ⊔_{K×A} B, where J₊(K) = Env({0} → ΣK)); the proof is an induction on the height of test shapes using B and R, i.e. on nerves | statement yes, proof no |
| Analysis §1, "localisation with parameters" | U × – preserves the localising pushout, and cells of Fun(U, Z) are invertible iff they are pointwise invertible (cartesian closure for arbitrary U) | partly: × is listed, its closed structure is not (only ⊗'s is) |
| Analysis §4, (5) | Y → C defined by its space at each test shape; B = Map(T, C) as a parameter space; "a map over a space which is an equivalence on fibres is an equivalence", proved by evaluating on shapes and using contractible groupoid completion of test shapes | **no**: nerve definition, groupoid core and groupoid completion, density of Θ |
| Analysis §5 | the hom-pullback condition of CF-1 and the CF-hom lifts are verified "over every diagram H → C(q_L y, q_L z) with H a test shape" | **no**: density (test shapes detect equivalences of hom objects) |
| Pasting §3, (8) | R → S defined by its nerve, with Map_{/S}(X, R) ≃ Map(X ×_S P, Z): a dependent product along p, i.e. exponentiability of cartesian fibrations, built by hand | **no**: not a listed tool (only the cocartesian consequence is listed) |

The response says so itself, in the scope remark at the end of pasting §3: it "does not assert that an abstract syntax without a nerve interpretation has a constructor for (8)". The same holds for (5). The finite part (§§1–3: suspensions, strings, maps of shapes) has finitary *statements*, but its proofs are nerve-level. The passage from test shapes to an arbitrary base C (§§4–5) is infinitary in its statement too. That passage is the step a kernel derivation would need.

## 2. The steps

- **§1, gluing strong maps: holds [argument level].**
  - D(v) = (P × I) ⊔_{P×{1}} Q → S × I is cocartesian, with mixed hom Q(vx, y). The cross-colour lifts are the identity at vx followed by a lift in Q.
  - Gluing over (base pushout) × I needs (S₁ ⊔_{S₀} S₂) × I to be a pseudo pushout. In the kernel that follows from DESC-univ along the projection S × I → S.
  - Recovering v from D, and the strength check (precomposition by the crossing e_x identifies the hom objects), are right. This part uses only listed tools, apart from the suspension calculation over I, which is the case K = ⋆ of (2).
- **§2, localisation over ΣK: holds.**
  - The universal property is checked correctly. h : G → Z inverts W_A at {0} × A, and at every upper vertex k as well, because the restriction there is h_B ∘ t(k, –) and t(k, –) sends W_A into W_B. These are all the vertices of J₊(K). Localisation with parameters then extends both maps, and the matching on K × A′ is unique.
  - The response is right that no condition on higher cells of K is needed: inversion is tested at objects only.
  - The general form, "any strong map over a suspension whose endpoint maps are the localisations is the total localisation", follows from naturality of (2) for strong maps.
- **§3, base change along any map of shapes r : U → T: holds.** This is the best idea in the response. G_{σr} → U ×_T L_σ is a pullback of a strong map, so it is strong. U ×_T L_σ → U is cocartesian. Its vertex fibres are the vertex localisations. So it is the localisation by the characterisation above, and no fibre of a pushout is ever computed.
- **Base change along every a : X → C (claim (1)): true, by an argument beyond the tools.**
  - The proof is (5) with X in place of C. In ∞Cat it also follows from Theorem LOC: both sides are cocartesian over X with the same fibres, and the comparison is strong.
  - It includes the pseudo ev₀, which settles the prompt's sub-question semantically: localisation does commute with pullback along ev₀.
  - The "literal pushout" remark is right. P = X ×_C W can have non-invertible arrows, but the pushout along P × I → P tests inversion only at the objects of P, by localisation with parameters.
- **Pasting §3, cartesian base change: true, proved by constructing p_* by nerves.**
  - R in (8) is the dependent product along p. Its Segal tests reduce to the string and suspension formulas for cartesian fibrations, and completeness reduces to the constant and suspended-point tests.
  - It agrees with GH2 Thm 1.8.11 transported by coop (`universe-classifiers-higher.md` §12.2). The point of the prompt's sub-question was whether this follows "using only the listed facts about cocartesian ones". It does not: the proof constructs an object the tools cannot form.
- **§6 counterexample: correct.**
  - In G = I × D² → I, the mixed hom from (0, a) to (1, b) is D¹, generated by (0→1, α). The mark lies over the identity 2-cell of the non-identity 1-cell 0 → 1. Whiskering never moves it into a fibre, and the base hom is a point, so the prompt's optional closure conditions hold.
  - Localising makes the mixed hom a point. If e = (0→1, 1_a) stayed cocartesian, the upper α would have to become invertible.
  - The map to the join ⋆ ⋆ D² (mixed homs terminal) inverts the mark and keeps the upper α. So the upper α is not inverted in L, and the cocartesian conclusion fails.
  - This shows that "over an identity cell" must mean over an identity cell of an *identity* (inside a fibre). **Consequence:** the higher-cell remark in Theorem LOC (`universe-classifiers-higher.md` §13, Remarks, "n-cells over identity cells, stable under whiskering and the hom transports") is false in the reading the counterexample uses. It should say "n-cells in the fibres". (LOC-fib) as stated uses vertical 1-cells only, so it is unaffected.
- **Script: runs, and the counts match** (I ran it with `python3 -I`):
  - cocartesian {unchanged 377, enlarged 1378, unstable 1045}, and the same for cartesian;
  - 175 × 16 = 2800 per variance.
  - It tests only thin posets: formula (2) against the naive quotient, the connectivity of copies under marked whiskerings, and the direction of lifts. It is a sanity check of the slice formula. It is not evidence for the claims about higher coherences, and the response says so.

## 3. What this means for the filing

- Question 1 as posed (from the listed tools) and Question 2 (impossibility, or the weakest finitary addition) are both still open. The response locates the infinitary step exactly. Everything over test shapes is finitary in statement. Going from shapes to an arbitrary C needs either density of test shapes or a nerve construction.
- So (LOC-fib) remains the kernel's clause. This response gives it a second soundness proof that does not use straightening, and it supports adding base-change stability to the clause's conclusion, along every a : X → C, the pseudo ev₀ included. That is sound by both proofs.
- A round-2 prompt is only needed if derivability from the tools is still wanted. Its lead question would be Question 2 as posed: a model of the listed facts in which the passage from test shapes to C fails, or a finitary principle that replaces it. This response is evidence that the obstruction is that passage and nothing earlier.
- Fix to Theorem LOC's remark (§6 above). Owner: "Extend classifiers and fibration colimits".
