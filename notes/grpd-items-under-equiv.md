# Three object-data items, restated for the kernel without marks (S101)

*2026-12-23, thread "Derive groupoid marks from the core", at the coordinator's request. These are the items this thread owns, restated for t ≡ u (`kernel-without-marks-rules.md`): S90's `grpd_k` cotensor in Rocq at k ≥ 2, Lemma D.3 (legs strong at ε), and S88(c). By hand, argument level. In ≡ form an invertibility is an element of Inv(t) := (c : a ≡ b, d : |c| ≡ t). A `grpd_k` datum is s_C : C_kC → C_{k−1}C with ε_C : d_C ∘ s_C ⇒ 1 and an element of Inv(ε_C); as a signature entry, ε is an `inv`-labelled (CELL). The closure rules (INV-fac), (OP-inv) and (DES-inv) are derived terms (N §3).*

## 1. Lemma D items 2–3 (legs strong at s and at ε): one instance of Lemma A, no longer a sketch

`grpd-k-cotensor.md` §5 left item 3 as a sketch: "κ is natural in the object". Items 2 and 3 together are an instance of Lemma A of `object-mark-certificates.md` §1, which is checked. (Not Lemma B: the sections lie over C_k(p), not over the identity. Read and confirmed in `reviews/grpd-items-under-equiv-check-2026-12-23.md` §1.)

**Setting.** A leg p : R → A of a former whose source R and target A carry data (s_R, ε_R) and (s_A, ε_A).

**The two sections.** Take r := d_A ∘ – on maps C_kR → C_{k−1}A, with inverse s_A ∘ – and with θ from Lemma R at A (s_A d_A ≅ 1). Over the map C_k(p) there are two sections:
- f := C_{k−1}(p) ∘ s_R. Its cell χ : d_A ∘ C_{k−1}(p) ∘ s_R ⇒ C_k(p) is the naturality of d in the object, a coherence-component Λ (cotensor functoriality), followed by C_k(p) ∘ ε_R;
- f′ := s_A ∘ C_k(p), with χ′ := ε_A ∘ C_k(p).

**The proof.** Lemma A at φ := χ′⁻ ∘ χ gives ψ : f ⇒ f′ with r ψ ≅ φ, so Ψ : χ′ ∘ r ψ ≅ χ.
- ψ is item 2, J_p.
- Ψ is item 3, the cell of a strong morphism at ε. It is a cylinder from (f, χ) to (f′, χ′) that is the identity on r.

Both are terms in the data. Their invertibilities are (INV-fac) and (DES-inv) as in Lemma A's proof, so elements of Inv by N §3. ∎

**What changes.** "Lemma D item 3 … is a sketch" in spec §9.3 (*The carrier datum*, Status) can be replaced by a reference to this section. It also removes the need for κ's naturality in the object as a separate argument. In ≡ form nothing else changes: Proposition B.1's strong morphisms at an `inv`-labelled (CELL) are asked for the same cylinder, and Lemma A supplies it.

## 2. The `grpd_k` cotensor in Rocq at k ≥ 2

At k = 1 (`rocq/Kernel/GrpdCotensorExamples.v`, PR 2312) the file builds:
- C₁, r₁, t₁, u₁, d₁ and ζ₁;
- the datum, with examples that read the mark judgment (`datum_mark_read`, `zeta_inv_u_not`, `lemma_R_needs_mark`).

Restated for ≡:
- **Gone:** the examples that read the mark judgment. A datum is s, ε and an element of Inv(ε), and nothing decides a mark. "Lemma R needs the mark" becomes "Lemma R takes the element of Inv(ε) as an argument".
- **Shorter:** u_C `inv` iff datum (Lemma U) becomes two terms. *(Corrected, F1 of the reading.)* From (s, ε, Inv(ε)) to Inv(u_C): ε_C is an invertible cylinder from a degenerate cell to u_C, and Inv moves along it. At k ≥ 2 the ends move too, so this is conjugation along a cylinder (Lemma U, a ⇒ b), not only transport along t ≡ t′. (r_C is the inverse of the *map* d_C, not of the cell u_C.) From Inv(u_C) to the datum: the datum is (r_C, κ_C), and Inv(κ_C) is `lift(i)`, with i built from coherences and the given element. The substitution at X := C_kC is the step before that, from (GRPD-intro)'s premise to Inv(u_C).
- **One refused example stays:** a term of Inv(ε ▹ r₂) over the telescope without the element of Inv(ε), with ε itself put where the element is expected.
- **Left to encode, at k = 2, on the new base:** C₂C := [⟦D²⟧, C], the source-face restriction r₂, the degeneracy d₂, u₂, and the datum (s, ε, Inv(ε)). Then Lemma R's span s ≅ r₂ at the 2-cell diagram, using Λ on cells above dimension 1 (PR 2537, at the 2-cell diagram and C2). D³ and up wait on the cylinder fillers (PR 2427).

## 3. S88(c): records from rows

Restated for ≡:
- **Gone:** (SUB-lift) at non-`inv` cells, since K_A has no SUB.
- **Shorter:** the rows' (LIFT-inv) clause is the witness `lift(i)`, which turns an element of Inv of the cone cell into one of the lift. *(Corrected, F2 and F3 of the reading.)* A row record keeps the **labels of its cone**: the labelled components from μ in lim^μ and colim^μ, and from the labels of a signature at general Φ. Today these are the field `tm : marks` of `many` in `rocq/Kernel/LiftCone.v`. They become a list of labelled entries, and the cone context contains their Inv entries. Without them a lax cone passes for a pseudo limit, and in Cat every arrow would be invertible. The record also keeps the rows' **conditions**: the fibration types in FULL's Π, θ cocartesian in DESC at a partial μ, and Dist(χ) in tr. Besides these it carries the diagram, the fillers, θ and the legs, as in LiftCone's `many`, and an optional Inv argument for `lift`. The comparison of a lift has the witness `cmp` for every θ.
- **Left to encode, on the new base:** row records for BREP at general Φ, G-abs, tr and DESC, generated from the row table, with `lift` as the one invertibility rule for lifts, and the labels and conditions above.

## 4. Items

| Item | Becomes | Owner |
|---|---|---|
| Lemma D.3 (legs strong at ε) | derived (§1), an instance of Lemma A | this thread: spec §9.3 status sentence, after a reader |
| Rocq `grpd_k` cotensor at k = 2 | the datum and Lemma R at k = 2 on rocq/Equiv; the mark-reading examples are gone | this thread, on rocq/Equiv |
| S88(c) | rows for BREP at general Φ, G-abs, tr and DESC, with `lift`; SUB's row is gone | this thread, on rocq/Equiv |
| An independent reading of §1 | | the coordinator assigns it |
