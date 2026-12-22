# Check of (K2′), generator-wise lid transport (`grpd-datum.md` §7.1.4, item 3′, PR 1841)

*Thread "Check the DJ over L derivation", 2026-12-22, at the coordinator's request. Argument level, by hand. I checked Lemma F (`mark-schemes.md` §9.6) earlier, in `archive/reviews/mark-schemes-9-6-lemma-f-and-lid-check-2026-12-22.md`.*

## 0. Verdict

**(K2′) holds at argument level, with fixes K-4 and K-5 to the statements of steps 2 and 3.** It answers Questions 1 and 2 of `archive/conjectures/answered/lax-cotensor-pushouts-prompt-2026-12-22.md` positively. Question 1 is answered in a more general form: any computad pushout along an inclusion, with no Cat_ω-pushout hypothesis. Question 3 is moot, because no further rule is needed. **Recommendation: do not send the prompt.** Retire it as answered in house once K-4 and K-5 are written.

| Question asked | Answer |
|---|---|
| Orientation of the cylinder | **A bookkeeping issue only (K-1).** At each generator take Lemma F's filler or its inverse, according to the parity of the cylinder side |
| Generators whose boundaries are composites | **Handled by the action alone (K-2).** N is defined with the lifts of the boundary built first, so the actions on literally parallel boundary terms agree on their common boundary |
| Lemma F's hypotheses at every stage | **They hold (K-3).** But generators of every dimension are used, so the result rests on Lemma F at every m, which is argument level (Agda has m ≤ 2), and on N at every depth |
| A real equivalence, not only an isofibration? | **Yes (K-6),** in the prompt's sense: an inverse and two `inv` cells. One composite needs its compatibility cell written. Higher cells between maps then follow from Λ on cells |
| Step 2, "assemble literally" | **Not literal as stated (K-4).** The fix is a transport along the β cells and a flattening coherence, by (ISO) itself |
| Step 3, the collapse | **Needs (ISO) between two computads (K-5),** and a comparison with the prompt's map |

## 1. The four questions

**K-1. Orientation.**
- Lemma F's filler at m = 1 goes from F ; e_b to u ; F′, that is from A ; e_b to e_a ; B.
- Spec §5.3.1's right cylinder has f⊗e : x_e ; f_b ⇒ f_a ; y_e at m = 1, which is the opposite direction, and its direction alternates with the parity of m.
- Every filler that Lemma F produces is `inv`, and the inverse of a cell has the same boundary with source and target exchanged. So at each generator, use the filler or its inverse (a destructor), whichever the parity asks for. Then conjugate by the RC rebracketing that Lemma F already uses to pass between the hom reading and the Gray cylinder.
- The components below a generator are not affected, because only the top cell of each generator's cylinder is replaced.
- The Λ-on-cells modifications are cones over W ⊗ D¹ ⊗ Θ with the time slot first (the prompt's rule 2 and the spec's orientation of cotensors). That fixes which side of §5.3.1 is meant. The note should say "the right side, filler inverted at the odd dimensions" (or the even ones, by that convention) once, and not per generator.

**K-2. Composite boundaries.** For a generator t of dimension m, the cone context gives p_t : P⁻ → P⁺ with P^± literally parallel terms, as in CaTT's type formation. The cylinder over ∂t is N(P⁻) and N(P⁺), applied to the cylinder built so far. Spec §5.2 defines N by recursion, with "the lifts of the boundary of B … already built", and then the filler. So the boundary of N(P^±) is literally N(∂P^±), the two agree on the common boundary, and together they form an `inv` cylinder over ∂Dᵐ as Lemma F needs.
- A composite is coh_{P,B}[γ] with P a pasting context. N runs over P↑(γ⁻¹Y) and then substitutes γ's lifts. That is the "strong Steiner cylinder" case for which spec §5.2 states N as proved.
- When γ sends a variable to an identity, its lift is the lift of that coherence term. This covers the identity labels of the constant diagram and the collapsed boundaries of step 3.
- So no comparison beyond the action is needed. **This part of "not yet written" passes.**

**K-3. Lemma F's hypotheses.** At each stage the boundary cylinder is `inv`:
- its components are the cylinder components built so far, which are `inv`;
- the composites and whiskerings of these are `inv` by (OP-inv) and (INV-fac): every interchanger has an `inv` factor;
- the fillers of N are coherence-case cells, which are `inv` by (COH-inv).

Lemma F applies in any hom 𝒦(W, Y). The dimensions used are those of Θ's generators: up to j + 1 for (★), so unbounded. So the result rests on:
- Lemma F at every m. That is argument level. The Agda version (`Schemes/ConjLid`) has m = 1 and 2 only, and m ≥ 3 is exactly where step 3 of its proof ("every face of B at once") first matters.
- N at every depth (spec §5.2: N ⇐ RC, proved; mechanised only to dimension 1, ledger C1d).

Both are already in the "rests on" line. The status of (K2′) should be "argument level, relative to Lemma F at all m".

**K-6. Equivalence, not only isofibration.** The prompt's "derivable equivalence" asks for v and two `inv` cells.
- *v ∘ u ≅ 1 on C_Θ Y.* A ↦ (A|Θ₁, A|Θ₂, 1), then transport A|Θ₁ along the identity cylinder. Lemma F's fillers along an identity cylinder give `inv` cells F′ ≅ F. Λ of the modification made of those fillers and of identities is `inv` by (LAM-inv). This is as written.
- *u ∘ v ≅ 1 on the pseudo pullback.* (z₁, z₂, e) ↦ (z₁′, z₂, 1). A cell of the pseudo pullback is a triple, so it needs a compatibility cell besides c⁻¹ : z₁′ ⇒ z₁ and 1 : z₂ ⇒ z₂. With c|Θ₀ = e (after K-4), that cell is the cancellation of e against c⁻¹|Θ₀, and it is `inv`. *This is not written. One sentence.*
- *Higher cells between maps* follow: once u has an inverse up to `inv` cells, Λ on cells of the pseudo pullback gives the comparison on cells of every dimension. Nothing further has to be built.

## 2. Step 2: "assemble literally" (K-4)

"Transport z₁ along e to z₁′, with z₁′|Θ₀ = z₂|Θ₀ as cone data" is not literal. There are two reasons.
1. z₂|Θ₀ is res ∘ z₂, a point of C_{Θ₀}Y. Its cone data, legs ∘ res ∘ z₂, are only β-isomorphic to the pasted composites of z₂'s components. When Θ₀ → Θ₂ sends a generator to a composite, these pasted composites are what Θ's cone context writes at that generator.
2. For t ∈ Θ₁ ∖ Θ₀, the type of z₁′_t mentions the Θ₀-components, each of which is then a composite in Θ₂'s generators. So it is a nested composite, while Θ's cone context writes the flattened one. The two are different terms with the same image.

*Fix.* Take as (ISO)'s target B₀ the literal Θ₀-cone data that Θ's cone context asks for. Take c₀ := e followed by the β-comparison, and, at each t ∈ Θ₁ ∖ Θ₀, follow the action cylinder with the flattening coherence (coherence case, `inv`). (ISO) accepts any `inv` cylinder, so the proof is unchanged; only the statement of step 2 changes. Then z₂ and z₁′ do assemble to a Θ-cone literally.

**No Cat_ω-pushout hypothesis: correct.** C_Θ Y is defined from Θ's cone context, generator by generator. Semantically it is the cotensor by the free (∞,ω)-category on the computad Θ, and that free functor turns pushouts of computads along inclusions into pushouts, since they are iterated cell attachments. The hypothesis in the prompt is about the strict Steiner presentation, as in its Eckmann–Hilton remark. So the in-house result is stronger than Question 1, and it does not contradict that remark.

## 3. Step 3: the collapse (K-5)

The generator count matches. Θ = (I ⊗ Dʲ) ⊔_{E⊗Dʲ} E has the 2 points and the 2j + 1 generators e ⊗ x, and D^{j+1} has 2j + 3 generators with the same dimensions. Their boundaries differ by unitors, where the ends were collapsed to identities.
- *(ISO) is stated for cones over one computad*, with an inclusion. Here the cones are over two computads with matched generators whose boundary terms are joined by coherence cells. State (ISO′): given a bijection of generators and, for each generator, a coherence-case cell between the two boundary terms, an `inv` cylinder over ∂t is the action cylinder followed by that cell, and Lemma F extends it. The proof is (ISO)'s.
- *Which map is an equivalence.* (K3) uses the specific comparison of (★): restriction along the collapse I ⊗ Dʲ → D^{j+1}, paired with the endpoints. Steps 2 and 3 give "restriction from C_Θ Y" composed with the (ISO′) transport C_{D^{j+1}}Y → C_Θ Y. This composite is ≅ to the comparison, by Λ on a modification whose components are the unitor cells. One sentence. Then the comparison is an equivalence by two-out-of-three, and its naturality in Y and in σ_j is that of restriction, as (K3) needs.

## 4. Which questions of the prompt are answered

- *Correction (2026-12-22, `reviews/lax-cotensor-pushouts-response-check-2026-12-22.md`):* the answers below are for the prompt's T **plus (INV-fac)**, which (K2′) uses to read an `inv` 1-cell into a cotensor as an `inv` cylinder of components. For rule 3 as stated, Question 1 fails in the response's fragment model and is open in full T.
- **Question 1:** yes, derivably, uniformly in Y, for every pushout of finite computads along an inclusion, with an arbitrary map Θ₀ → Θ₂. No loop-free or Cat_ω-pushout hypothesis is needed. This is argument level, given Lemma F at all m and N.
- **Question 2:** yes, by step 3 with K-5.
- **Question 3:** no further rule is needed. The "transport rule for cones along invertible boundary cells" that it asks about is derived: it is (ISO), from Lemma F and N.

So the prompt should not be sent. After K-4 and K-5 are written, move it to `conjectures/answered/` (or retire it), and close (K2) in the ledger (S78(a3″)) at argument level.

## 5. Owner

K-1 to K-6 go to "Derive groupoid marks from the core".
