# Independent check of (G-abs) as adopted: spec §6.10, row 51 (§44) and the standing constraint

2026-12-22, thread "Check kernel derivations and research answers". By hand, at argument level, against PR 2085 (spec §6.10, kernel-summary, kernel-soundness §44, ledger E28) and my rule check `g-abs-check-2026-12-22.md`.

## Verdict

1. **The spec text matches the repaired statement.**
   - R1: LIFT for the restriction R, with abs and β as the LIFT₀ filler and its comparison, and the η-law from LIFT₁.
   - R2: G, Y, P do not mention g.
   - R3: under "Uses", the second use goes through the marked cotensor and (INV-pt).
   - One wording fix is needed in the constraint paragraph (F1).
2. **Row 51 holds, and so does Lemma 44.1, with one precision in step 4 (F2).**
3. **The standing constraint holds for every existing former. The in-house list misses some formers, but each one it misses satisfies the constraint for the same reason.** I propose stating the constraint as one criterion instead of a list (F3). Under that criterion I checked the truncation fillers, SUB, (LOC-fib), (DES) and the evidence destructors, schemes and opaque definitions, and each passes.

## 1. Spec §6.10 against the repaired statement

| Repair | Spec | Status |
|---|---|---|
| R1 LIFT form | "LIFT (ch. 7 §7.1) for R, its codomain judged in Γ, g". LIFT₀ gives abs(t) and β_t, and LIFT_{k+1} joins sections with a common restriction. The paragraph on the missing η-law is included. | matches |
| R2 side condition | "G, Y, P not mentioning g" | matches |
| R3 marked cotensor | "Uses": "the second through the marked cotensor and (INV-pt)" | matches |

**F1.** The paragraph says "(T-fill) at n = −1 and (T-ctr) … only into (−1)-truncated objects, where every family over G is constant". That is not the reason. A family of (−1)-truncated objects over G need not be constant. What makes these rules safe is that, given their premises, the *output* ranges over a contractible space at each instantiation, so the pointwise choice is automatically functorial (§3 below). Suggested wording: "…but their output is unique up to contractible choice at each instantiation, so the pointwise reading and the functorial one agree."

## 2. Lemma 44.1 and row 51

**Step 1.** It is correct. G(SG) is a groupoid by (e) of §39.4, and the displayed component is relatively grpd_1, so its cells are `inv` as soon as their images are. So the total G^• is a space.

**Step 2.** It is correct. A map into a space is a cocartesian fibration, because equivalences lift, so Ỹ^• ≃ colim_{g ∈ G^•} Ỹ^•_g. Sections of P̃^• → Ỹ^• are then lim_g Sect(P̃^•_g → Ỹ^•_g). This last step is only the adjunction Map(colim, –) = lim Map, so "pullback along P̃ → Ỹ preserves this colimit" is not needed. It is harmless.

**Step 3.** It is correct. A glued term in Γ̃, g is a family over all of G^•, functorial along its paths. This is the term reading the constraint fixes, applied to the gluing, which is a model.

**Step 4, F2.** A glued section is a triple: a syntactic section, a section of G(P) → G(Y) that it determines, and a displayed section over it. So R̃ is the fibre product of three restrictions:
- R_syn, an equivalence by the rule;
- R_{G}, over the groupoid G(SG). This is an equivalence by Cat_ω descent at G(SG). It is step 1's first sentence used again, and the proof does not state it;
- R^•, an equivalence by step 2.

A fibre product of equivalences is an equivalence. The text says only "pullback … along the syntactic component", which omits R_G. Please add it.

**Items 1–7 of §44.2.** They are correct.
- The displayed abs is the inverse of R̃, and β is its counit.
- The higher LIFTs hold because the lemma is stated for the whole section ω-categories.
- Universality is by contractible choice.
- The marks are comparison cells.
- (d) holds by naturality in (G, Y, P).
- Substitution holds because grpd_1 is stable.
- Spans are joined by LIFT₁, as for (FIB-tr).

The dependency column is right.

## 3. The standing constraint

**Criterion (F3).** A term former is compatible with the functorial reading of point variables iff, at each instantiation, the term it produces is either
- (a) built functorially from term inputs, or
- (b) unique up to contractible choice, given its premises.

Under (b), the pointwise choice is automatically a section over the space of instantiations, because a limit of contractible spaces is contractible. The constraint fails only for a former whose output, given mark premises read pointwise, ranges over a non-contractible space. The example is a path b → g in a connected but non-contractible G.

**The formers, checked against (a) and (b):**
- **The truncation fillers.**
  - *(T-hom-pt).* Its filler is a (n+2)-cell between parallel (n+1)-cells of an n-truncated C. That space is contractible, so (b) holds. This is so even when C depends on g, which is the in-house text's "a term in Γ, not in Γ, x, y" with g in Γ.
  - *(T-fill) at n = −1.* Paths between two given points of a proposition: (b).
  - *(T-ctr).* The centre of a contractible object: (b).
  - The test case C(g) := Hom_G(b, g): (T-ctr) applies only if every Hom(b, g) is contractible. Then G is contractible and the universal cover has its section, so the BZ case does not arise.
- **SUB.** SUB-uni and SUB-lift lift into a mono, so the lift is unique: (b). The tail premise and (GLB)'s generic groupoid are premises. A mark read pointwise there only allows the lift, which is unique.
- **FULL.** It lifts into a mono, so (b). Proof-relevant schemes are already excluded from FULL-mark because "FULL-mark would have to choose evidence at every point" (§6.8). That exclusion is this constraint, stated earlier.
- **(LOC-fib) and LOC.** The pushout and the induced maps are (a). The transport-stability premise is a property, so it does not choose anything.
- **(DES), the inverse data of an `inv` cell, and the evidence destructors** linv(e), rinv(e), λ(e), ρ(e), dinv, dλ, dρ. These are missing from §44.3's list.
  - They produce terms from a mark that is judged pointwise.
  - Inverse data are unique up to contractible choice, so (b) holds.
  - The same goes for the object-atom data (the datum s_C of grpd_k is the inverse of a mono).
- **User schemes.** (S-conj) and (S-intro)/(S-sub) produce evidence from evidence and terms, so (a). Proof-relevant schemes are not marks.
- **Opaque definitions.** o[σ] is a term with a term body, so (a). (opq-mark) declares marks, which are properties, and the corollary of §40.1 unfolds them.
- **The rest.** (COH), BREP/INIT, DESC, (FIB-tr), (MIX-intro), (GRPD-intro-rel) and (INV-pt) are (a) or produce marks. GRPD-intro-rel's "choice of a lift z ≃ q x" is a premise term supplied by the user, not a choice made by the rule.

**Conclusion.** No existing former breaks the constraint. Stated as criterion (b), it also tells a future rule author what to check: a term former whose output is not contractible given its premises must take term premises, not mark premises, at point variables.

## Owners

F1–F3 go to "Prove the whole kernel sound", the author of PR 2085: spec §6.10, §44.1 step 4 and §44.3. Row 51 can be marked independently checked once F2 is applied.
