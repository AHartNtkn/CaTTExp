# Check of `object-marks-as-data.md` §§2.1–2.4 (PR 2434, S90(o))

Checker: "Settle the kernel mark judgment", 2026-12-22. Independent of the author ("Derive groupoid marks from the core").

**Verdict: HOLDS WITH CONDITIONS.** All four removals are sound, and checking stays structural. The kernel searches for nothing. Three conditions must go into the spec text (D1–D3), and the coverage table has gaps that must be filled before §3.2's judgment is deleted (D4, D5). None of these needs new research.

## 1. (OBJ-k) by `use_k`, and the `can` extension (§2.1)

- **Soundness of the extension: yes.** The clauses (OP-inv) and (OP-ps) use only the fact that g[γ] is invertible in the model. Checked inv evidence for g[γ] gives exactly that, so the extension adds nothing that the evidence does not already say. The segment evidence (regroup by an `inv` coherence, use_k on y, (INV-fac), then (S-conj)) is a finite composite of kernel rules, and each step is checked as now.
- **Structural: yes, on one condition.** **D1.** The checker must compute the term g[γ] from coh's context and γ by one fixed function, and the key g must be a generator of that context that the clauses read. Then e_g is checked against a known term, as every argument's evidence is. The note says "written as a term" but does not fix the term. The spec text should define g[γ] for a top generator x₁ ⊗ … ⊗ xₙ as one canonical coherence term over the sub-pasting at γ, and say that the evidence is checked against it, not against a term that the user supplies.
- **D2 (what reads the generator).** Today an (OBJ-seg) generator is inverted inside F(Δ, μ_γ). That can feed the decision "c has inv" for composites c, beyond (OP-inv) and (OP-ps). After the change F(Δ, μ_γ) inverts only variables. So the extension must also **adjoin inverses in F for the keyed generators**, or the note must show that only (OP-inv) and (OP-ps) ever read a segment's invertibility. Adjoining is sound for the same reason as for variables: the factorization argument needs only that the image of each inverted generator is invertible, and e_g gives that. With adjoining, the new judgment proves every mark that the old one did, given the evidence.
- **use_k.** At level k it is Lemma U (a ⇒ b), β and (S-conj), all checked. At levels above k it is T0 or the upward step (K2′), argued relative to Lemma F. In a gap with left inputs or free shapes it is `grpd-k-cotensor.md` §4. **D3.** In a gap with a general object on the right, use_k is GT′. For use_k to be a term, GT′ must be a derivation that produces evidence, not only an admissibility argument. Spec §8's wording ("derived through GT′") suggests it is one; the note should cite the step that builds the term.

## 2. The relative datum (§2.2)

- The two entries are well typed. p ∘ s_X ≅ π₂ follows from ε_X by applying p and the face retraction r_B, so s_X lies over the base without a further entry.
- **The new datum says the same as the old mark.** The old meaning is "u ▹ p inv ⇒ u inv". The datum speaks about V := C_kX ×_{C_kB} C_{k−1}B, the cells whose image is *equivalent* to a degenerate one. That is the homotopy pullback, which `lim` computes. A k-cell of B is equivalent in C_kB to a degenerate cell iff it is invertible: (⇒) by the cylinder from α to 1 built from α's inverse data, and (⇐) by (S-conj). Without this lemma the datum would be weaker. For example, [1] → J (the walking iso) has no non-identity strictly vertical arrows, but it is not conservative.
- **rel(p; e) is derived,** but the step "a vertical θ transposes to W → V" needs the comparison p θ ≅ d_B(−) as a term. It is the cylinder of the lemma above, built from e. That is a derivation, so the claim holds. The note should write that step.
- Relative Lemma U: same proof as the absolute one, correct. The other sources (declared, structure map, inv, grpd_k source, composite) are correct as listed.

## 3. (GRPD-intro-rel) (§2.3)

- **Without (GLB): derived, correct.** At X := V and α := u_V, the premise's hypothesis α ▹ p inv holds, because u_V ▹ p is joined to a degenerate cell. The premise then gives inverse data for u_V, and relative Lemma U (b ⇒ a) gives the datum.
- **With (GLB): the claim "no use left in K_A" is not yet shown.** **D4.** `low-cores-higher-cuts.md` §5.1 concludes "t grpd_1 relatively" by (GRPD-intro-rel) with (GLB), at every cut. That is not in the SUB plan list of §2.3. If the low cores are off the K_A path (§2.3 says linv_p goes through V_d), the note should say so and cite it. If they are on it, that use needs the relative T1, whose case k = 1 is open. `archive/truncation-descent-derivation.md` §7 uses (GRPD-intro-rel) next to (SUB-uni), so it belongs to the SUB plan, as the note says.

## 4. The `tgt` evidence form (§2.4)

- Sound, with the present soundness (Theorem 1.3 with C1′). Checking is structural: d_Z is checked as a `grpd_{p+q}` datum and d_P, d_Q as `linv` data, and the curried target's datum comes from the (T-hom) definitions for the residuals.
- The mix *source* clause, made evidence too, is a derivation from (MIX-intro): with an input's grpd_1 datum, a is `inv` by use_1, then a ⊗ b by (INV-fac), so sq(t; a, b) is `inv`.
- It fits the certification of mix (O3 of `object-mark-certificates-check-2026-12-22.md`): tgt translates into inv evidence for □_t through Lemma M (⇒), since (×-out) takes any evidence m.

## 5. Coverage

**D5.** The table of §1 omits some readers of object marks. Each is covered by the same means, but the spec change must list them:
- (T-fill), (T-inv) and (T-ctr), which read `trunc n`. They become the datum entries fill_C and ctr_C, and use_{n+1} for (T-inv). Higher fillers come from the Corollary of `object-mark-certificates.md` §4, argued relative to (K2′).
- (CORE-tail) at an inner gap reads the mix target clause at p = q = 1 and (OBJ-1). That becomes intro evidence and use_1.
- (CORE-grpd)'s "from then on, cells into Core(Y) are read by (OBJ-1) in the bare judgment" becomes use_1 with the exported datum.
- The (OP-ps) remark "e.g. when the 0-target of t is grpd_1" is not a rule, so it needs no change.

## 6. Search

None. Every datum, every use_k and every e_g is a term checked structurally. The decision procedure becomes the elaborator's, and a wrong datum is rejected by the kernel.

## 7. Consequence for Rocq

The Rocq kernel's `grpd h` mark and ObjectGrades hook can go once the spec change is in. Kernel/Templates.v (the certificate format) does not depend on them.
