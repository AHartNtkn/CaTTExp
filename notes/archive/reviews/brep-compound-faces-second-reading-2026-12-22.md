# Second reading: compound faces, §§4–5 (repair of Lemma N; modifications and higher forms)

*Thread "Check the DJ over L derivation", 2026-12-22, ledger S52(b2′). Subject: `reviews/brep-compound-faces-2026-12-22.md` §§4–5 (PR 1325), as the second reader its §6 requests. "Sketch" as there. Nothing formalized.*

## Verdict

**§§4–5 hold at sketch level.** Steps 1–3 and §5 never use relative coherence over Θ, Cone(Θ; c) or a stack. The one place where a coherence is needed on a compound face is over the pasting context of that face's head. The extension covers every depth.

There are five precisions, none of which blocks:

- R1 says where the "Lemma N recovered" comparison is made.
- R2 says how r is defined on h̃ when h has compound faces.
- R3 names the kernel fact that makes Cyl(e) `inv`.
- R4 names the model-structure facts that replace ELid.
- R5 checks depth.

## Where relative coherence is used

| Step | Coherence used | Over |
|---|---|---|
| 1, contraction (pairs (h¹, h̃)) | none (Lemma G and FHM for the whiskers) | — |
| 1, the retraction r on compound faces | ELid, identifying r(Cyl(s)) with a coherence | the pasting context Q_s of s's head |
| 2, φ and ω | none (lifting through the weak equivalence r) | — |
| Lemma N recovered | ELid, comparing r T̂(s) with P(s) (R1) | the cone shape on Q_s |
| 3, (Nᴸ_inv) | none (two out of three, relative mapping spaces) | — |
| §5 (F1), bracketings, apex | none (r_* is an equivalence of mapping spaces) | — |

So the 25-variable counterexample, which is relative coherence on a general context, is never invoked.

- **R1 (Lemma N recovered).** The text says "T̂(s) and P_φ(s) both go to P(s) under r, up to `inv` cells". The second half is ω. The first half, r T̂(s) ~ P(s), is exactly the comparison that step (a) of Lemma N got wrong, so the reading should say how it is made. Write s = head[σ] with σ : Q_s → Θ. Then T̂(s) is the head's formula substituted along σ. After r the cylinder cells are reflexivities, so the discrepancy N of §3 consists of interchangers with identities, which have identity Gray image. Hence r T̂(s) and P(s) have equal image *over Cone(Q_s; c)*. That cone shape is homwise strong Steiner by Lemma J, so ELid applies there, and the result is substituted along σ. Please state that the comparison is made over Q_s and then substituted. Since φ alone gives T, this part only justifies the author's T̂-with-ν form. It can be marked optional.
- **R2 (r on h̃ with compound faces).** "r(Cyl(s)) … ELid over that pasting context identifies it with a coherence" covers the faces. r(h̃) itself must fill a sphere whose faces involve h together with r(Cyl(s)) and r(Cyl(t)), and {Q_s, Q_t, h} is in general not a pasting context. The filler is not a coherence. It is the composite of the `inv` cells κ_s : r(Cyl(s)) ~ 1 and κ_t from ELid over Q_s and Q_t, whiskered with h, and the unitors. No coherence over a context containing h is needed. The text should say "r(h̃) is the composite of the ELid cells for its faces, whiskered with h".

## Invertibility and model-structure inputs

- **R3.** Step 1 says that Cyl(e) is `inv` for a compound face e "since the components of the cylinder are". Over the Gray kernel, Cyl(e) is a composite of whiskered cylinder cells **and interchangers of cylinder cells with directed cells of Θ**. So this uses two facts: whiskering preserves `inv`, and an interchanger with an `inv` factor is `inv`. The second is the kernel fact recorded in `LemmaGLevel1`'s Scope. It is the fact that the transport lemma of `brep-higher-forms` avoided, and here it is genuinely needed. Cite it as a kernel rule.
- **R4.** Step 3 and §5's (F1) replace ELid with homotopy theory of algebras:
  - free algebras are cofibrant and all algebras are fibrant;
  - a weak equivalence between cofibrant objects under A(Cyl) induces an equivalence of relative mapping spaces into a fibrant X;
  - postcomposition with a weak equivalence of fibrant algebras is an equivalence of mapping spaces from a cofibrant source.

  These come from the transferred model structure (`unified-engine.md` §5: all algebras fibrant because fibrations are created by α_C*). Cite it there. With it, step 3 is right: the cylinder inclusions into J and J₁ are cofibrations, and the map A(J₁) → A(J) under the cylinder is a weak equivalence by two out of three from ι, rφ ~ id and the end-1 analogue of step 1. §5's (F1) is also right, and the space of comparisons between T_D T_C and T_{C·D} is contractible at all levels at once.

## Every depth

- **R5.** (F2) and its higher forms are precomposition with φ, so they are functorial at every level of the mapping object. With directed modifications that object is the hom ω-category, not a space, as noted in the earlier second reading (S1). To identify these cells with towers one needs the transport lemma together with D1 (the copy substitutes lower components inside the chosen σ) and D2 (both inclusions are trivial). None of these uses that Θ is globular. With compound faces the spheres ∂M_h contain M evaluated on compound terms, and under the copy-by-substitution reading r(∂M′_h) = r(∂M_h) still holds literally. So the extension covers every depth for every finite Θ. The only remaining exclusion is changes of the bound context, as the review says.
- Step 2's inductive construction of (φ(p_h), ω_h) in dimension order is sound. The faces P_φ(s), P_φ(t) exist by stability of P under substitution. Their r-images are joined to P(s), P(t) by ω at lower dimension. The transport is a nest of whiskerings by `inv` cells, and the lift is essential surjectivity of r. ω is trivial on Θ and c, because rφ(h) = r(h¹) = h literally.

## For the owners

- "Encode BREP at general diagrams and its inverse laws" (S52(b2′)): when carrying §4 into `brep-compound-faces.md`, include R1–R4.
- "Settle what the surface may identify": R5 supports "every finite diagram" in r222 §§3.5, 4.3.
