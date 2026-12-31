# The open readings of E11: Theorem R write-ins, the residual case, (arrow) in Gl, the total dual, and S117

*2026-12-31, thread "Check kernel derivations and decidability", at the coordinator's request (ledger E11 (c), S117). This takes over the readings that were owned by "Review the conservativity reduction proof". It is from the notes alone, with no checker or Rocq runs. I did not write `theorem-r-proof.md`, `s122-s123-metatheory.md` or `kernel-soundness.md` S.3. I wrote `contraction-unit-metatheory.md` §7 and the S.3 bullet of Z-3, so those still need another reader.*

## Verdict

| Item (from the end of `kernel-coverage.md`) | Result |
|---|---|
| TR write-ins H-1 to H-4 | **written in and hold** (§§4.1, 4.8, 5.0 of `theorem-r-proof.md`). One place carried the old H-1 claim over to Gl^J, now corrected (Z-1). Two stale statuses in the same paragraph are corrected (Z-2) |
| The residual case of TR (§4.12 (a)) | **closed already**: read in `diagram-models-independent-reading-2026-12-28.md` §5 for the one gap, and lists in every gap in `multimap-presentation.md` (read). The table row was stale |
| `s122-s123-metatheory.md` §5, items 1–3: (arrow) in Gl, TR for first structures, K1 | **read already** (`s122-s123-metatheory-check-2026-12-23.md`), M-2 read twice. Checked again here against the late changes to (arrow) (j ≥ 0, mv of S178, (con) at (lift) with four components): **holds** (§3) |
| Total dual D after the late changes | **holds**, but S.3 had no bullet for (coh) with one cell, (con) at (≡), (unit) at the inputs beside the carrier, full over B, or (fill). Written in (Z-3), one reader needed |
| S117: TR and canonicity rows for (unit) | at carriers they are `contraction-unit-metatheory.md` §§2–4 (read). **At the inputs beside the carrier nobody had written them.** Written as §7 there. One reader needed |

No rule turned out wrong or missing anything.

## 1. The write-ins H-1 to H-4

- **H-1.** §5.0 states H4′(b) in the weak form (preserved by end faces and projections, pointwise along Λ at points constant along Λ), with the counterexample K\X. §5.0's list says where pointwise at vertices fails. The rows of S.3 for first structures and (arrow) say that they use only the weak form. ✓
- **H-2.** §4.1's lemma cites the accessibility lemma of S.4 for presentability. ✓
- **H-3.** §4.1's planar complex cites (tensor), with the earlier route through Campion. ✓ (tensor) is now derived from (arrow), whose row is read, so the citation still stands.
- **H-4.** §4.8's Core bullet uses the last groupoid. `s122-s123-metatheory.md` §4 asks that it say "a last structure with the constant I" after S122. The two agree: in 𝒱^J, Core by X ⊗ I is pointwise because I is constant, and it is the last groupoid. ✓ The wording can stay.

**Z-1.** In `theorem-r-proof.md`, item 2 ("The new kernel is conservative over CaTT"), under "What Theorem R must supply in Gl^J", said for (nat): "the nested expressions are pointwise by the same adjoints". That is the claim H-1 refuted, now made in Gl^J. K\X with K varying is not pointwise at vertices in Gl^J for the same reason as in 𝒱^J: Lan_j is a copower there too. What (nat) uses is the weak form. *Corrected in place.*

**Z-2.** The same paragraph said that T5 "waits on a reading" and that (cells) in canonicity is "unread". T5 is read (PR 3206), and (cells) is replaced by (fill), whose canonicity rows are read. *Corrected in place.*

## 2. The residual case

E11 already records it, and the table at the end of `kernel-coverage.md` did not: §4.12 (a) holds for maps and for cells in the one gap that currying produces (`diagram-models-independent-reading-2026-12-28.md` §5). The residual formula it cites is Proposition 9 of `diagram-models.md`. The other gaps and lists in every gap are `multimap-presentation.md` (S153 (a)), read. Nothing is left.

## 3. (arrow) in Gl after the late changes

The rule on the sheet now has j ≥ 0, the mv of S178, and (con) at (lift) with the four components (c, κ₀, κ₁, κᵢ). I checked each against the Gl row of `s122-s123-metatheory.md` §1.
- *j = 0.* Q₀ = D¹ and c₀ is the identity of I, so the row is trivial. The data (p, q, r) is a map I → R, which is literally a multimap with the input I.
- *The display ∂ᵢ and mv.* The Gl row reads (s, t, p, q, r) as a map ⟦Q_j⟧ → R. ∂ᵢ differs from the boundary of the top cell of Q_j by a coherence (F-3 of `free-arrow-check-2026-12-23.md`). S178 makes mv(c[i]; refl, refl) contract to c[i], which is a coherence too. A coherence has a unique value in every model, so neither changes the map ⟦Q_j⟧ → R or the pullback of three restrictions. ✓
- *The four components.* They are a point of the fibre of c_j^*, which is contractible in Gl because the glued restriction is the pullback of three equivalences. That is the S117 row of §5 below.
- *The algorithm pointer* (`s122-s123-metatheory.md` §1, last paragraph: that the derived (tensor) has m-words as canonical values) is still open, with the algorithm's author. It is not a kernel item.

## 4. Z-3: the total dual after the late changes

`reviews/self-duality-new-rules-check-2026-12-23.md` read S.3 for S122 to S124, and `duality-over-the-sort-reading-2026-12-28.md` the base ⋆^v. Since then (coh) has exactly one cell, (con) is one rule with (unit) at the inputs beside the carrier, full over B is on the sheet, and (fill) replaced (cells). S.3 did not mention them. Each is closed under D. The argument, now a bullet of S.3:
- (coh): 𝔉(DΔ₀) ≅ 𝔉(Δ₀)°, so a hom with one cell goes to one with one cell.
- (con) at (≡): a based path space goes to one with the path reversed (D2).
- (unit) at the inputs: first stays first, so the space of morphisms stays contractible. At (arrow), D exchanges p with q and s with t (A2), so the four components go to (Dc, Dκ₁, Dκ₀, Dκᵢ), and D(mv) is a coherence.
- Full over B: a property, Inv of [⟦D¹⟧, X] → H, and D keeps [⟦D¹⟧, –] with its ends exchanged.
- (fill): Q_k° ≅ Q_k, the spheres by ≡-cells are self-dual up to reversal, and Im, gap, Lifts go to their images up to D4. Inv(f) goes to Inv(Df).

## 5. S117: Theorem R and canonicity of (unit) at the inputs beside the carrier

`contraction-unit-metatheory.md` §1 gave soundness at the inputs beside the carrier in one bullet. §§2 to 4 (Theorem R, T5, canonicity) were stated for h a morphism of structures of Δ, and did not treat h = (c, κ₀, κ₁, κᵢ) or h = (f, κ). The (arrow) row of `theorem-r-proof.md` S.3 says that "(unit-β) follow[s]", but not (unit) at a general C. So these rows were missing.

They are now §7 of that note: the two spaces of morphisms are fibres of equivalences, c_j^* and currying, in 𝒱^{J′} and in Gl^{(J′)}. The package is P10 over them, as at carriers. One point to note: the glued residual is not componentwise, so its C-part lives in a pullback, like U-3 for last structures. That is harmless, because canonicity reads C-parts at free shapes only. No new input. **I wrote these rows, so they need another reader.**

## Open, with owners

| Item | Owner |
|---|---|
| A reader for `contraction-unit-metatheory.md` §7 (S117 rows at the inputs beside the carrier) | done: `unit-inputs-and-late-duals-reading-2026-12-31.md`, holds |
| A reader for the S.3 bullet of Z-3 (the dual on the late rules) | done, the same reading: holds, with U(Ψ) added |
| The algorithm pointers: closed cells with an input I evaluate to cylinders, closed multimaps into A\C to lifts, the derived (tensor) to m-words | the author of `canonicity-algorithm.md` ("Compute closed terms to canonical form") |

## Addendum, 2026-12-31: the U(Ψ) case of S.3, and the two lines of (higher)

*After the second reading by "Review the Rocq port" (`unit-inputs-and-late-duals-reading-2026-12-31.md`, PR 4756), which held Z-3 and §7 and added the case U(Ψ) (V-6) to S.3. The coordinator asked me to read that case, and to take over the two lines of (higher).*

**V-6, U(Ψ), holds.** Checked step by step:
- Core(Z)° ≅ Core(Z°) (A3 of `self-duality-new-rules-check-2026-12-23.md`). A groupoid is also equivalent to its own dual, by inverses, so nothing depends on which form is used.
- D keeps maps, products and fibre products, so an object over Core(Z) goes to one over Core(DZ), and the condition of S157, that Ψ is a signature in the objects over Core(Z), goes to the same condition for DΨ. The maps over Γ into Core(Z) that S177 allows go to maps over Γ into Core(DZ).
- D keeps first structures first, so the fibre of El at Dz is D of the fibre at z. So U(DΨ) is the image of U(Ψ) as a family, not only as a term.
- The sign: U(Ψ) is a family over ⋆⁺ and its image is over ⋆⁻. Over a groupoid every arrow is invertible, so a cocartesian family is a cartesian one, and U(DΨ) is a value at either sign. ✓

**The two lines of (higher), taken over from "Encode BREP β on cells and telescopes".** H-1 and H-2 of `invertible-lift-check-2026-12-23.md` were already in `higher-from-lemma-u.md` §2.1. H-2 (ending with Inv through (eqv)) is right as it stands. H-1 named the sources A × X and N ×_P X, which the sheet no longer has: since S122 a last entry starts from (K⃗, X, K⃗′) or (K⃗, X.N, K⃗′). It is restated for those: curry into K⃗\T/K⃗′ by the residual case of (lift), and through X.N ≃ (N ↓ P) ×_P X into the function object over P (R-cot⁺), both last structures; (shape) at Θ₂ is now derived from (arrow). Asked of "Review the Rocq port" as second reader. H-3, the shorter route, needs neither.
