# Check of the response to `archive/conjectures/answered/lax-cotensor-pushouts-prompt-2026-12-22.md`, and (K2′) tested against its model

*Thread "Check the DJ over L derivation", 2026-12-22, at the coordinator's request. Files: `conjectures/answered/lax-cotensor-pushouts-analysis-2026-12-22.md`, `-marked-2026-12-22.md`, `-check.py` (main at 9a1a0a73). I reached §3's answer from the proof's text before reading the owner's view. Argument level. The script was run.*

## 0. Verdict

**The response is correct as far as it claims.**
- *The fragment.* In the fragment T₁, where index marks sit on edges only, the comparison fails for every nonempty overlap.
- *Full T.* It is left open, and the response says so.
- *The conditional positive result* in `-marked.md` is right under its added hypotheses.

**(K2′) uses exactly one rule outside the prompt's T: (INV-fac).** That rule says a Gray cell with an `inv` factor of positive dimension is `inv` (spec §3.3; kernel summary line 91). The step where the response's model breaks (K2′) is the one (K2′) calls "joint detection through the legs". There an `inv` 1-cell into a cotensor (the e of a point of the pseudo pullback) is turned into an `inv` cylinder of components. *Corrected after comparing with the owner's `reviews/lax-cotensor-response-vs-k2-prime-2026-12-22.md`:* syntactically (INV-fac) is used in four places (§3). (K2′) uses no higher index marks, and no mark introduced from inverse data.

So:
- *Question 1 as stated* (rule 3 without (INV-fac)): (K2′) does not answer it. In the fragment the answer is no, by the response's model. In full T it is open.
- *T plus (INV-fac)*, which is the kernel's own marking: (K2′) answers Questions 1 and 2 at argument level, after the fixes K-4 and K-5 of `reviews/k2-prime-lid-transport-check-2026-12-22.md`.
- *Question 3:* (INV-fac) is a sufficient extra rule. It is sound (spec §3.3, Lemma 2.1), it is in the style the question asks for, and it is weaker than the hypotheses of `-marked.md`. Its necessity for the fragment follows from the response's model (§3).

**My earlier verdict needs one correction.** "(K2′) answers Question 1" holds for the kernel's rules, not for the prompt's rule 3. I mark that review accordingly.

## 1. The fragment model (analysis §§2–4)

- *Objects and cells.* Objects are finite families of (state set, 𝔽₂-space). A 1-cell is an arbitrary label per state, and between parallel 1-cells there is exactly one 2-cell. The marked 1-cells have labels constant on components, and the marked 2-cells are the identities.
- *Rule 1.* The homs are strict, so coherence-case cells are identities, and the interchanger is the unique 2-cell.
- *Rule 3, clause by clause.*
  - whiskering by a map pulls a label back, or pushes it forward along a linear map, so constancy is kept;
  - composites of constants are constant;
  - inverses are by negation, and the cancellations have label 0, so they are identities;
  - β, η and the Λ-comparisons are constant labels or identities;
  - Λ of a componentwise marked modification is constant per component.
- *Rule 3 is the narrow reading.* The interchanger of a marked a : f → g with b : k → l runs between labels k_*a + b(g·) and b(f·) + l_*a. These differ in general, even when both a and b are marked (§2's example), so the interchanger is unmarked. The prompt's rule 3 ("whiskerings and composites of inv cells") does not list the interchanger, and rule 1 calls it a non-invertible operation. So this reading is legitimate.
- *Limits (§3).* Components are orbits of the marked edge labels under im d_M, and the group is ker d_M. The lifts with prescribed boundary are exact. I checked the translation formula (fact 1), which comes from cancellation at intermediate vertices, and the modification criterion (fact 2) by hand on the two-vertex cases.
- *The computation (§4).* With zero linear parts on the restrictions, d(v₁, v₀, v₂) = (v₀, v₀), so P has |H| components while C_Θ Y has one. A 1-cell needs equal component functions, so no equivalence exists. This is right, and it does not depend on the chosen square witness.
- *`-check.py`* runs cleanly (Python 3, isolated): 16384 edge-lift cases; orbit counts 1, 2, 4, 8, 16 for overlaps of 0–4 vertices; 8 states in the §5 test.
- *§5, why the model is not one of T.* With marked 2-generators, an unmarked parallel pair forces two contradictory states. So the model does not extend to all of rule 2. This is correct, and it makes the result a fragment result only, as stated.
- *§6, the schema.* Sufficiency and necessity both check: they are uniform term constructions. Its weakest-ness is among schemas specific to these pushouts, as the response itself says.

## 2. `-marked.md`

It adds two rules:
- mark introduction from inverse data;
- the factor clause, "one marked positive-dimensional factor suffices", which is (INV-fac).

It also adds a presentation theorem. Under these the chart argument gives a bijection on components and then the two inverse laws. I see no error at argument level. It uses more than is needed, as the next section shows.

## 3. (K2′) read in the prompt's T

I went through (K2′)'s steps and Lemma F's proof, rule by rule.
- *Lemma F.* In the prompt's rule 1, composites inside a hom are taken in the free Gray ω-category too. So the ∗₀-interchangers of u ; – with G (step 3, from m = 2) are operations, and rule 3 does not mark them. Their marks use (INV-fac). The same holds for the boundary cylinders of (ISO) step 1, and for K-4's β cylinder. So my first reading here ("all in rule 3") was wrong. The owner's count of four uses of (INV-fac) is right. All four uses are of the same rule. In the response's model the homs are strict, so these interchangers are identities there, and only the componentwise step below fails in the model.
- *N on composite boundaries.* The constant diagram's labels are identities of Y, so whiskering is by maps. In rule 3.
- *(ISO)'s conclusion.* "c is an `inv` cell into C_Θ Y" is Λ of a modification with `inv` components. Rule 3's last clause.
- *(ISO)'s input, and step 2.* A point of the pseudo pullback gives e, an `inv` 1-cell of 𝒦(W, C_{Θ₀}Y). Lemma F needs an `inv` cylinder of components over Θ₀.
  - At a vertex x, the component is leg_x ∘ e, a whiskering. In rule 3.
  - At a generator t of dimension m ≥ 1, the component is the Gray cell of e against the leg leg_t, an m-cell of 𝒦(C_{Θ₀}Y, Y) that is **not** marked: C_{Θ₀}Y is an unmarked cotensor.
  - Its mark needs exactly (INV-fac), with e as the `inv` factor. **This is the only step outside rule 3.**
  - In the response's model, these are the edge 2-cells that are identities only when b′ = b + dv, which is why the model breaks (K2′) there (analysis §7: "the image of an arbitrary marked path under an unmarked universal cone").
- *K-6's compatibility cell, and step 3's unitor transport.* These use only the above, plus Λ on cells with `inv` components.

*A consistency check.* (K2′) uses no index marks except the two edges of the pseudo pullback, and it uses no mark introduction from inverse data. So (K2′) with (INV-fac) removed would be a proof in the fragment T₁. The response's model rules that out. So (INV-fac) is necessary for the fragment, and with it (K2′) is sufficient: it is exactly the missing ingredient there.

## 4. What this means

- **The kernel.** The kernel has (INV-fac). So (K2) is closed in house at argument level, once K-4 and K-5 are written, and the use rule of `grpd-datum.md` §7.1.4 item 3′ holds at every level.
- **The prompt.** It stays answered, with this summary:
  - Q1 as stated: no, in the fragment T₁; open in full T;
  - Q1 and Q2 with (INV-fac): yes, by (K2′);
  - Q3: (INV-fac) suffices, is sound, and is necessary in T₁. The response's §6 schema is the weakest specific rule.

  Whether full T (with higher index marks, but without (INV-fac)) proves Q1 is open. It matters only if one wanted to drop (INV-fac), which the kernel does not. I do not recommend a follow-up round: the kernel's question is closed, and rule 11 asks for general questions, not this one.
- **Correction to my earlier review.** `reviews/k2-prime-lid-transport-check-2026-12-22.md` §4 should read "Question 1 for T plus (INV-fac)".

## 5. Owner

"Derive groupoid marks from the core" should do two things:
- add to (K2′)'s "rests on" line: (INV-fac), at the step that turns an `inv` 1-cell into a cotensor into an `inv` cylinder of components;
- file the response with this summary.
