# Check of Theorem K (`kernel-soundness.md` §51), its Theorem R cases (§52, `theorem-r-proof.md` §4.11), and row 54

*2026-12-22, by "Verify the repaired inner interchange proof", at the coordinator's request (PRs 2385 and 2390; ledger E11, E31; gaps G2, G3, G5 of `kernel-coverage.md`). `ks` is `kernel-soundness.md`, `TR` is `theorem-r-proof.md`, `ms` is `marks-soundness.md`. By hand. This reader wrote the coverage audit, `kernel-coverage.md` §5 and `desc-cell-match.md`, so A1 and A2 need other readers. The kernel sheet was re-read after PR 2413.*

**Verdict: CORRECT WITH FIXES.**
- §51: (K-D) and (K-C) say what the parts prove. (K-Gl) and (K-cons) are looser than Theorem C5⁺ and need its wording (K1). No rule on main is missing. The list of assumptions is incomplete, and the sentence "Everything else is checked" is not true (K2, K3).
- §52 and `TR` §4.11 agree case by case, except where noted. **One case is wrong as argued, on both sides: FULL at a certified user scheme (R1).** The rule survives with a corrected test. The (SLOT-coh) case claims a contractibility that is false as stated (R2), and conj at gap marks has the wrong reason (R3).
- Row 54 is right (§4).

## 1. The statement of §51

**K1. (K-Gl) and (K-cons) are not C5⁺.** "Joined in Gl to a closed term, and its syntactic part is that term" is satisfied by a itself, so it says nothing. The parallel CaTT ends, the class D and the unfolding of a are also missing. Replacement:

> 3. **(K-Gl)** The marked gluing Gl over C, restricted to right triples, models 𝒦 without opaque definitions. Hence C5⁺ (§40.1): let Θ be a pasting context, k ≥ 0, and w, w′ parallel CaTT terms over Θ of dimension k − 1 (no ends at k = 0). Every closed derivable k-cell a : e_Θ w → e_Θ w′ is joined to e_Θ v by a cell in D, with fixed ends, for some CaTT term v : w → w′.
> 4. **(K-cons)** e_Θ : F(Θ) → N⟦Θ⟧ is an ω-weak equivalence. It is surjective at fixed ends by 3, and injective by C5-full (§15), which uses (K-D) and not the gluing. If a uses opaque definitions, the statement holds for its unfolding |a|. It is false for a itself.

**(K-D).** It is what the cited parts prove, with one condition that the spec does not state yet: S1 of `mark-schemes-9-5-prime-items-3-6-check-2026-12-22.md`. A scheme being declared may not mark a parameter of its own ∀-clauses. Without S1, a context with a variable marked by such a scheme has no interpretation, so "every derivable judgment holds" is false for 𝒦 as written. (K-C) and (K-Gl) need S1 too.

**(K-C).** It is also right, and stating it for a kernel 𝒦⁻, not for "tower-free evidence", is what makes it closed under substitution (F5 of the §50 check). Two clarifications:
- §46.2 lists the tower sources as INV-clock and cyclic certificates into Inv. §51 adds fixE and entailments into Inv. The longer list is the right one, since a user scheme shaped like Inv, with an entailment into Inv, is a tower source. §46.2 should say the same.
- Property certificates with a tower-sourced `inv` member are not in 𝒦⁻. That is X1 of `prop-exemption-check-2026-12-22.md`, and it follows from the longer list. One sentence should say so, because FULL and (CYL-ind) in C depend on it.

## 2. Rules and rows

- *Rows of §40.3.* The five lines of §51's table together cite every surviving row: 1–33 and 35–54.
- *Rules of the kernel sheet.* I went through its §§1–9 against the table of `kernel-coverage.md` §1. Every rule has a line there. Nothing on main is missing.
- *Soundness places that §51's table does not cite.* Rows of §40.3 are about the gluing, so these rules have no place for D and C in the table: FULL (`ms` §10 with `kernel-coverage.md` §5), (FIB-tr) (`ks` §43), (G-abs) (§44), Fib(X) as a finite context (§45), v = − (`kernel-duality.md`), (LAM-inv) and (BREP-mark) (S-row 17), and (SLOT-coh) (`slot-coherence.md` §4). Add them.

**K2. Assumptions left unnamed.**

| To add | What it is | Used by |
|---|---|---|
| The base of the gluing | (G-a)–(G-c) of §40.1. They are checked, but the theorem uses them in every row | (K-Gl), (K-cons), and C5-full through (G-a) |
| Hypotheses of Theorem R | H1–H7 of `TR` §0, one Grothendieck universe in the metatheory included. A5 names only the relative form in Gl, but Theorem R is used in D and C too | all parts |
| Cited theorems | Descent (Gepner–Heine 2608.02592; Loubaton), with §22's transfer to D; Campion's cube density for (C1′) | DESC, chapter 8 |
| **An owed citation** | That the complete Segal Θ-spaces, with Rezk completeness at every level, are Loubaton's C ("the inductive half", S53). (E_FULL) in C needs it (P1 of `e-full-c-diagrams-check-2026-12-22.md`), and so does (MIX-intro) in C | (K-C), and through C the gluing |

A1 is up to date on main. A2–A4 need new text:
- *A2.* It has been checked and is correct, relative to the owed citation, and with R1 below at user schemes.
- *A3.* Items 3′ and 6′ have been read. They are right, given S1. So A3 becomes the formation condition S1.
- *A4.* `k-core-inputs.md` and the K1–K3 repairs have been read: correct, with small fixes F1–F5 (`k-core-inputs-check-2026-12-22.md`).

**K3. "Everything else is checked at argument level" is not so.** The coverage table has other unread or sketched entries: `ks` §13, the destructor exception of (coh), (T-fill) at levels ≥ n + 2 and the truncation witnesses (all G11), and row 6 at (G-abs) and tr. Replace the sentence by "What else is unread is in the *Read* column of `kernel-coverage.md` §1 (G11)".

## 3. The Theorem R cases, side by side

| Case | §52 (gluing) | `TR` §4.11 (syntactic side) | Result |
|---|---|---|---|
| Multimaps, slot action | item 1: composites, no package | P11: a composite with its identification | agree. P11's form is the one to keep: in a presentation a composite is a choice, so it is a package, though a contractible one |
| ⊗, I, \, / | items 1, 2 | P11, P2 | agree. Residuals are ends over j/J in both |
| (SLOT-coh), (SLOT-coh⊗) | item 3 | P1 at the free planar multicategory | **R2** |
| (A1), (C1′), (a′), gap marks | items 4, 5 | marks as properties | right. `inv`, `ps` and `mix` over J are detected at the vertices |
| Evidence intro, conj, cut | item 5 | same | intro and cut right; conj **R3** |
| (EQ-pt), (MIX-intro) | item 6 | P12 | right, and each needs the other. P12 says that the evidence is contractible once it exists. Item 6 shows that it exists at shape J: at a vertex k, a test object at k extends to the constant diagram over k/J, because k is initial there, so the generic premise over k/J gives the premise at k |
| FULL at a certified scheme | item 7 | last paragraph | **R1** |

### R1. FULL at a certified user scheme: the test is evidence over j/J, not at the vertices

Item 7 reads the test "c(x) carries P" vertex by vertex, and says that transitions preserve passing points because the certificate's recipe is natural along strong maps. The recipe compares two given pieces of evidence. It does not produce evidence, and it does not make evidence at two vertices compatible.

**Counterexample.** `cocart` has a property certificate (`property-certificates.md` §4), so FULL admits it. Take Γ := (E, X : ⋆, p : E → X) and Full(⊤; p `cocart`), at the shape Λ = (e⁻ ← r → e⁺):
- X is constant at [1].
- E(r) = E(e⁻) = [1], with p the identity.
- E(e⁺) = [1] × [1], with p the first projection.
- The transition r → e⁺ is the diagonal h.

Then:
- p is cocartesian at each of the three vertices.
- p has no `cocart` evidence in 𝒱^Λ. The lift of 0 → 1 at 0 ∈ E(r) goes under h to (0,0) → (1,1). The lift at h(0) is (0,0) → (1,0). So the vertex lifts ℓ^♮ do not commute with the transition, while a left adjoint in 𝒱^Λ has to.
- With the vertexwise test, Full(⊤; p cocart) is ⊤ at every vertex. (FULL-mark) then asks for `cocart` evidence for p over Λ, and there is none.

So the vertexwise reading does not model FULL. For `inv`, `ps`, `grpd_k`, `linv_p` and `mix` it does, because these are detected at the vertices.

**Repair.** At a user scheme, put
S_j := the points x of L(j) such that c, at the extension of x to j/J, has P-evidence **in 𝒱^{j/J}**.
- *Proposition.* The evidence over j/J is contractible when inhabited, because the certificate's recipe is a term and so has a value over j/J (row 54).
- *Replete.* P-evidence moves along `inv` cylinders over j/J (P10, H6b).
- *Functorial.* For j → j′, j′/J is an end face of j/J. Evidence restricts to it, so S_j goes into S_{j′}.
- *End faces.* For j in an end face U, j/U = j/J, so S_j does not change. So (E) holds.
- *(FULL-mark).* Every shape J of □ has a vertex j₀ with j₀/J = J, up to H6a at the 𝔼 factors. A J-point of Full is determined by its value in S_{j₀}, which is the evidence over J. It is chosen by Lemma S, as it is contractible.
- *(FULL-uni).* If c ∘ h carries P at the generic point w of W, take x ∈ W(j), extend it to j/J, and substitute. This gives evidence over j/J, so h(j) sends x into S_j. The rest is `kernel-coverage.md` §5 without change.

In the counterexample S_r = ∅ and S_{e^±} = ⊤, which is a diagram. For the detected marks the two tests agree.

*In the gluing* the same change applies to the displayed evidence in row 33: it is read over j/J.

*Text to change.*
- §52 item 7, first two bullets.
- `TR` §4.8, "marked at every object of j/J": add "at a user scheme, carries P over j/J".
- `TR` §4.11, last paragraph. The test is the existence of evidence, not the value of the certificate's recipe. The recipe gives that the test is a proposition. Invariance comes from P10. "S35" and "S-row on (PROP)" should be (PROP) and row 54.
- `kernel-coverage.md` §5, by this reader, had the same vertexwise wording. It is corrected with this review.

### R2. (SLOT-coh): what is contractible

Both texts say that the space of fillers is contractible. In 𝒱 it is not. `slot-coherence.md` §2.6 says so ("𝒱's own path spaces are not contractible; only the image is determined"), as does review A5 (`ks` §19). What the side condition gives is that the ∞-operad O⟨Π⟩ presented by Π has discrete operation spaces. So the filler is unique in O⟨Π⟩, and its image in 𝒱 is determined.

> **Corrected 2026-12-23** (`slot-coh-package-check-2026-12-23.md`): the identifications below must be read off from the subterms' recorded solutions, not chosen, and directed cells need P_Π in place of O⟨Π⟩.

**The package that works.**
- *Data:* the values of the nodes and cells of Π. The head's type is fixed syntax over Π.
- *Solutions:* a map φ : O⟨Π⟩ → 𝒱^{(J)} extending these values, identifications of the chosen values of the subterms of the type with their φ-images, and a filler identified with the φ-image of the unique path.
- *(S-contr):* the extensions φ form a contractible space, by the universal property of O⟨Π⟩. By induction on the subterms the identifications do too, relative to φ: the value of a subterm that is itself a (SLOT-coh) instance over Π′ comes with its own φ′, and φ′ ≃ φ ∘ σ by the same uniqueness. Given these, the filler with its identification is a point of a based path space.

Data are values, so (S) is strict. This also gives the "one coherent choice" that `slot-coherence.md` §4 and `ks` §34.9 leave open as (S2′): Lemma S makes it. *This paragraph is new and needs a reader.*

### R3. conj at gap marks: the reason is out of date

§52 item 5 says both that conj is P10 with A := the evidence, and that gap marks do not move along cells. In that form they conflict: A may not depend on the parameters through a gap mark. Spec §3.9 has since replaced the reading. t mix(P|Q) is interderivable with "□_t `inv`" (Lemma M of `object-mark-certificates.md`), and conj(θ; e_θ; m) is (S-conj) along the square of θ. So conj is P10 at the evidence of □_t, where nothing is excluded. `TR` §4.11's "conj is P10" is right in this form, and should name □_t. The remark in item 5 that (Core_J) is excluded by the scan can go.

### Smaller points

- `TR` §0 and §9 should mention §4.11. "Every head has a package (§4.10)" now needs both sections.
- §52's status line says that it rests on A2. With R1, item 7 rests on the corrected §5.

## 4. Row 54

Right. The recipe is a term over the doubled context, so its glued value is uniform in the pair. A uniform `inv` cylinder between any two pieces of evidence makes the evidence contractible when inhabited. It adds no term, so there is nothing else to glue. Two precisions:
- Repleteness comes from (S-conj) (row 15), not from the certificate.
- "Displayed P-evidence over one glued cell" is, at shape J, evidence over the whole of J (R1).

## 5. Open items and owners

| Item | Owner |
|---|---|
| K1–K3, R1–R3 in §§51–52, row 54 and §46.2's list | "Prove the whole kernel sound" |
| R1–R3 in `TR` §§0, 4.8, 4.11, 9 | "Review the conservativity reduction proof" |
| Reading R1's repair and R2's package | the two threads above, each reading before applying |
| S1, the formation condition | "Prove the whole kernel sound" |
| The owed Θ-space citation (S53) | the groupoid-core thread, "Get the groupoid core by comprehension" |
