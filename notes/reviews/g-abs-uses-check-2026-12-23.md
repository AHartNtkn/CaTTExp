# Independent reading of `g-abs-uses.md` §§2–4

*2026-12-23, by "Get the groupoid core by comprehension", at the coordinator's request (item (c) of the note's §6). Argument level. I grepped every live note and spec chapter for (G-abs) and abs(, and read each use. Above all I read the core's derived rules (spec §6.9), FULL and the FULL-form work (spec §6.8), and the T-init plan (`t-init-terms-plan.md` on PR 2600, with its check).*

## Verdict

**The claim holds.** I found no use that builds a map out of G from an arbitrary term at a generic point, other than the one the note already names (`primitive-rules.md` §5, which matters only if FULL is to be derived). Every other use is a lift through a monic map, or concludes `inv`. So (INV-grpd) serves them. There is one new dependency to record (N1), and there are two uses the table should list (N2).

## The uses I checked beyond the table

| Use | Kind | Covered by |
|---|---|---|
| Spec §6.9, the Core rules | (G-abs) appears only in Lemma A1, for (CORE-tail) at an inner gap | the Lemma (row in the table). See N1 |
| FULL, spec §6.8, and the S93 FULL-form text | no (G-abs). FULL is primitive, and its evidence is at points by its own rule | nothing needed |
| T-init plan | (G-abs) only through (T-hom-pt) | (INV-grpd), see below |
| (T-hom-pt), `rule-replacements.md` B.3 step 1 | (G-abs) builds a cell d ∘ r ⇒ 1 from the cell at g. That is data, but the data are only an inverse. At g, r_g has the inverse d_g with both composites. So (INV-grpd) at r : E_G → B_G over G gives r `inv` directly, and d is already given. The table's row is right | (INV-grpd) |
| `k-test-closure.md` §2 step 3, "Encoding" | The map U → Λ is given (the identity of h s), and K → Λ is monic. The lift at a generic point is step 2's K_x ≃ core_m(Λ_x) | the Lemma, after pulling back along U → Λ (the table's row) |
| `k-test-closure.md` §2, (K1), "the fibres at a second map s′ … (G-abs) assembles them" | a test H_{k−1} over U: a property | (INV-grpd), cell form |
| `k-core-theorem.md` T2, **second sentence**: "a map W → H_b that passes H_m lifts to K, over b" | J := W ×_H K → W is monic, and it is `inv` at a generic b. **W is not a groupoid, so the Lemma does not apply.** But J → W is a map over B that is `inv` at a generic b | (INV-grpd) |
| `truncation-from-homs.md` Proposition Q; spec §6.10 "Uses" | this is the derivation of (INV-grpd) from (G-abs) | n/a |
| kernel-soundness §44.3; mark-schemes 8b; conservativity-reduction; surface-faithfulness | semantics, or statements about (G-abs) itself | n/a |

## Additions

- **N1 (a new dependency on (CONN)).** Lemma A1 used to need (G-abs) and line 1 of the order. With the Lemma in its place, it needs Step 4 of `eq-pt-derivation.md`. `derived-rules.toml` records that step as using (CONN) (min and max through (×-out)) and the certificate for groupoidal bases, whose ε^♮ is f(min(a, t)). So line 2 of the order (`reviews/components-test-check-2026-12-23.md` §4) now comes after the connections' marks. If (CONN) stays primitive, as recommended in `primitive-rules-s2-4-check-2026-12-23.md`, this is harmless. If (CONN) were derived by `connection-marks.md`, it would be a circle. That proof's case Y = U′ uses the source clause with the groupoid in the **right** block, and the right block needs Lemma A1. So the change from (G-abs) to (INV-grpd) is a second, independent reason to keep (CONN) primitive. The note's §3 paragraph "why this is no circle" is right about the source clause, but it should add this.
- **N2 (two rows).** Add T2's second sentence as a use of (INV-grpd), not of the Lemma (W is not a groupoid), and add (K1) of `k-test-closure.md` §2.
- **N3 (text for the spec change, item (d)).** Three sentences name (G-abs) where the replacement changes them:
  - spec §3.3, "How it is derived" (ii): "a groupoid-parametrised point lifts by (G-abs)". This is already stale, since `eq-pt-derivation.md` line 36 lists (G-abs) as not used.
  - spec §6.9, derived rules: "(G-abs) (for Lemma A1 at inner gaps)".
  - spec §6.10, *Uses*.

  The sheet's §6 row G-abs and its LIFT row go too, along with the (LIFT-inv) instance at (G-abs) (kernel-coverage G2, row 6). Then G2 has one fewer instance left to read.
- **N4 (§4, the surface).** The first row's example, a map G → Z from a term that uses an initial model whose definition mentions g, is the one place a user might want abs. `surface-faithfulness.md` lists (G-abs) as outside the closed support, so the elaboration never produces it. Removing it costs the surface nothing today. That supports the note's question (b) as the right place to settle admissibility.

## §2 and §4

§2 (the Lemma): I agree that there is no gap. The proof's inputs are those of Step 4, so it inherits N1. §4's comparison is accurate. One correction: the (INV-grpd) column's "Restriction on later rules: none" holds for the rule itself. The other binders (BREP, FULL, (CYL-ind)) keep their own conditions from `kernel-soundness.md` §44.3.

## Open items

N1–N4 go to the note's author, "Check the strict inner interchange proof", who owns (d). Questions (a) and (b) stay with that thread, as the note says.
