# Reading of `surface-faithfulness.md` §3 and `layer-decomposition.md` Lemma 3

*2026-12-23, by "Review the conservativity reduction proof", at the coordinator's request. This is the single reader for §3.2(b), §3.4 and §3.5 and for Lemma 3, and the second reader for §3.1. I read against the version in which §1 defines ≈ as a typed congruence (PRs 2559, 2570), and did not compare notes with the first reader of §3.1 (PR 2578).*

## Verdict

| Part | Verdict |
|---|---|
| Lemma 3 (layer-decomposition §2.1) | **correct** |
| §3.1, collapse lemma | **correct**, and it is the statement my steps 2 and 4 use, loops included. One precision (P1) |
| §3.2(b), loops through binders | **correct**, given (FU) at cells in every dimension, which should be cited (P2) |
| §3.2, (CYL-ind) as a binder | **right in outline**. The motive of the comparison needs one sentence (P3) |
| §3.4, assembly | **right**, except step 4. Its "commute" needs a filled square, not only naturality (G1) |
| §3.5, typed steps | **correct** |
| §3.5, Lemma 1 | **correct** |
| §3.5, Lemma 2 | **correct**, with one gap (G2): the templates j⁺ must be checked as certificates |

There are no counterexamples. The two gaps G1 and G2 are routine but unwritten.

## Lemma 3

In a strong Steiner complex a cell is its table of chains, and composition along (N − 1)-cells:
- fixes the rows below N − 1;
- concatenates in row N − 1;
- adds in row N.

So ℓ_i's table is: x's rows below N − 1; source x⁻_{N−1} + Σ_{j<i} ∂z_j; target that plus ∂z_i; row N equal to z_i. That is the proof, and it is right. The cell exists, since it is given.

*The closing remark,* that two terms for ℓ_i are related "with z_i occurring once throughout", also holds. Every law of strict ω-categories preserves the occurrences of N-dimensional generators: associativity, units, interchange, and distribution of a whisker u ∗ⱼ (a ∗ₖ b) for k > j. A whisker has dimension ≤ k < N, so distribution duplicates only lower cells. ✓

## §3.1 Collapse lemma (second reading)

- **Is it the right statement?** My steps 2 and 4, in `conservativity-reduction.md` §§7–9 and the case split, use it in this form: w ≈ w′, a substitution σ in T with w[σ] = w′[σ] literally, in any context, including loops and identity boundaries, and κ a composite of whiskered coherences between ≈-equal words. Then κ[σ] ≃ 1.
  - The note states exactly this, for every finite pure computad, with no pasting condition on the target.
  - The loop case is included, because G may have loops and identity boundaries.
  - It gives an invertible cell rather than a single coherence. Neither step needs more. ✓
- **The proof.**
  - Step 2: every coherence in κ is between ≈-equal words, so its instance has value 1 by (ii), and κ[σ₀] and 1 share a boundary and a value.
  - Step 3: (P) relative to that boundary gives the join.
  - Raw substitution carries it back. ✓
- **(P1) Step 1 needs one more sentence.** G has to be a pure computad: the types of the new variables must be pure terms over earlier variables. An atom's type can contain further atoms, which are replaced too, and values P(w)[γ] are pure terms over atoms. But a type may also carry marks. G then has marked variables, and (P) is quoted for pure computads.
  - Since no clause of ≈ reads a mark (§1, item 3), one can forget the marks on G's variables and restore them afterwards.
  - Say so, or cite the round-6 hypothesis that allows marked generators.
- **Hypotheses of (P).** I did not reread the round-6 follow-up itself. The note quotes (P) "for every D", with loops, identity boundaries and compound boundaries. If the follow-up states (P) only for computads with *globular* generators, compound boundaries are reached by first replacing each compound boundary with a variable of that type, which is again a computad. *This should be checked against the follow-up's §1 wording* (owner below).

## §3.2

**(b) Loops through binders.**
- Restriction along the universal cell sends B(κ) and B(1) to κ and 1, up to the β cells. So the restrictions are joined, and the lifting rule one level up joins B(κ) to B(1). This is right.
- **(P2)** It uses the *uniqueness* half of the universal property for cells: two cells into B whose restrictions are joined are joined. For spheres it uses this in every dimension. That is (FU) at fixed parameters, in every dimension, for each binder (BREP via Λ on cells, FULL via (FULL-uni), μ by initiality). Cite it: `conservativity-reduction.md` §11, row 6.

**(CYL-ind) as a binder.**
- Comparing ind(A; d) with ind(A′; d′) by ind needs a motive over the telescope, which is the dependent path type over the cylinder A ⇝ A′. That type exists as a lid.
- **(P3)** State that this motive is admissible for (CYL-ind): no gap mark moves in it. That holds when none moves in A or in A′, so it adds no exception to item 1 of §6.

## §3.4 Assembly

- Steps 1–3 and 5 are right.
- **(G1) Step 4.** "The two kinds of change commute, because the cylinders of atoms are natural in the word around them." Naturality gives two composites, lift then representative and representative then lift, that agree up to a cell. For coherence in every dimension, that cell must itself be coherent: every sphere built from such squares has to be filled.
  - It is, because the square is the action of a pure word on a cylinder of atoms. Its filler is (CYL-ind) applied to the word-context, and spheres of these are filled by (CYL-ind) one level up, as in §3.2(a).
  - *This should be written, since it is the step that joins the two inductions.*

## §3.5

- **Typed steps.** The Θ/Θ′ example is right. P(f ◃ (α ∗ β)) has one interchanger and P((f ◃ α) ∗ (f ◃ β)) has two, and they are not ≈. So untyped one-argument steps leave the typed fragment. ✓
- **Lemma 1.** The closed support is ≈-invariant.
  - Every coherence instance coh_{Δ,w→w′}[σ] has w using all of Δ's variables, by fullness. So (ii) drops no atom from the closed support.
  - (U) keeps the atoms of the faces.
  - The descent argument picks members as subterms, so they have smaller derivations. ✓
- **Lemma 2.** The table is right row by row. I checked (SC), the index and (FIL), BREP, FULL, (FULL-mark) and (FIB-coind) against the spec rules.
- **(G2) Certificates.** The construction of j⁺ adds templates to a certificate. A certificate in T has to pass the certificate check: its recipe must be a term, its stages well founded, and its property clause must hold (`reviews/property-certificates-check`).
  - Stages: j⁺ uses k⁺ exactly where j uses k, so they hold. ✓
  - **The property clause for j⁺ is not checked.** The recipe of j⁺ is j's recipe moved by lids along c. Its comparison of two pieces of evidence at s″ is the comparison at s_j, conjugated by c. It is therefore again a term, and the clause follows by (S-conj).
  - Add this sentence, and add j⁺ to the certificate checker's list, or state that the checker accepts j⁺ whenever it accepts j.

## Owners

| Item | Owner |
|---|---|
| P1–P3, G1, G2 (writing them into the note) | "Verify coherence for homwise Steiner diagrams" (author) |
| (P)'s hypotheses against the round-6 follow-up's own wording (§3.1) | the first reader of §3.1 (PR 2578) has it; otherwise the author |
