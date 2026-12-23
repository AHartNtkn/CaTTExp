# Check of `core-and-points-operations.md` §§1–2

*2026-12-23, independent reading by "Extend classifiers and fibration colimits". Argument level. Read against `collage-rule.md` §8, `derived-rules.toml` and `dj-over-l.md` §16.8.*

## Verdict

**Both operations are sound in Cat_ω, and both arities are finite contexts.** "The core is a groupoid" holds as claimed at level 1 from (susp) alone; at every level it needs (eq) too. There are five precisions, P1–P5. None blocks adoption. P1 changes what the Set model can be used for.

## §1 (susp)

**Soundness.** Hom_{ΣY}(s, t) ≃ Y holds in Cat_ω. *Orientation*, since this is where it could fail: by Steiner, ∂(w ⊗ i) = ∂w ⊗ i + (−1)ᵏ (w ⊗ 1 − w ⊗ 0). The terms with the sign (−1)ᵏ lie in Y ⊗ ∂I and are collapsed. So w ⊗ i runs from (∂⁻w) ⊗ i to (∂⁺w) ⊗ i in every dimension, and the hom is Y itself, not Y^op or Y^co.

*Example, k = 1:* for w : x → y, w ⊗ i runs from x⊗0 → x⊗1 → y⊗1 to x⊗0 → y⊗0 → y⊗1. After the collapse this is a cell x ⊗ i ⇒ y ⊗ i.

For general Y, the Gray quotient (Y ⊗ I)/(Y ⊗ ∂I) agrees with the enriched suspension. On globes this is the Steiner computation. It extends to all Y because both sides preserve colimits in Y as functors into bipointed objects: one is a pushout of a left adjoint, the other is a left adjoint. The enriched suspension is fully faithful, and its unit is φ̂_Y.

**Arity.** The arity is one object variable. ΣY, [I, ΣY] and the two pullbacks are finite terms, and Inv(φ̂_Y) is a type. ✓

**P1 (new consequence): (susp) fails in the Set model.** There, I is a point (`chapter8-brep.md`: "the Set reflection of ⟦Θ⟧ is a point"). So for inhabited Y, ΣY = (Y ⊔ Y → Y, collapsed) = ⊤, and Hom(s, t) = ⊤. At Y = ⊤ ⊔ ⊤, φ̂ is not invertible. Two things follow:
- the Set model stops being a model of the kernel once (susp) is in it; any consistency or independence argument that cites it must leave (susp) out;
- as a positive, this is a proof of §1's "why something is needed": (susp) is not derivable from rules that all hold in Set.

**The claim that the core is a groupoid.** (CORE-grpd) uses only (CORE-tail) at the last gap (`derived-rules.toml`). That uses (×-out), the homs of a suspension, (CORE-cons), (S-conj), (path) and refl (Lemma 1 and (MIX-refl) of `collage-rule.md` §8). None of these is transport or descent, so (susp) is enough for it. ✓
- **P2.** The full (CORE-tail), at every gap, also uses Lemma A1 (`derived-rules.toml`, CORE-tail). §2 gets that from GM, and so from (eq). The §0 table should say: Core is `grpd_1` by (susp); it is a groupoid at every level by (susp) and (eq).
- **P3.** The rows used, (×-out) and (CORE-cons), must stay when fibration types leave. (CORE-cons) replaced (SUB-cons). If either one goes, this claim needs checking again.

## §2 (eq)

**Soundness.** (E) holds in Cat_ω, in the inductive model (by induction on n through Cat_(∞,n)) and in the coinductive one (by definition). Premise 1 is stronger than essential surjectivity, which only makes (E) weaker. Fibres are homotopy pullbacks there. ✓

**Arity.** The context P, B, f, s, (ι s ≡ 1), t, (ι t ≡ 1) is finite. ✓ But "binds nothing" is true of (eq) only: F and H are FULL terms with binders b and (x, y), so (eq) depends on FULL accepting an Inv-type of maps, Inv(P_b → ⊤), as its test.
- **P4.** State which tests FULL accepts, or give (E) with its premises at generic points, as the note offers.

**Consequences.**
- *(EQ-pt).* ✓ Fully faithful implies monic, because Inv of the arrow comparison gives M → M ×_W M on objects and hom-wise. A monic object over ⊤ with a point is contractible.
- *Lemma GM.* The identification [I, M] ≃ M needs M to be a groupoid. "M is a groupoid too" is asserted without proof. It holds in Cat_∞: a monomorphism is faithful and is an inclusion of components on cores, so for an endo-arrow e with m(e) invertible, m(e) comes from Aut_M(x), and faithfulness gives e ≃ that automorphism. Example of why both halves are needed: the one-object ℕ → ℤ is faithful but not monic, since its core map pt → Bℤ is not an inclusion of components. In the kernel this needs monos to be stable under Core and [I, –]. **P5: write it out**, or state GM for M already known to be a groupoid, which covers its uses in `g-abs-uses.md` §3 if they all have that form. I have not checked that they do.
- *(T-hom-pt), step 1.* ✓ The fibre of [ΣZ, C] over (x, y) is [Z, Hom_C(x, y)], *formally*. Since ⊗ preserves pushouts, (Dᵏ ⊗ ΣZ)/(Dᵏ ⊗ poles) = Σ(Dᵏ ⊗ Z), and maps out of a suspension that are fixed at the poles are maps into the hom. This does not need (susp). Step 1 also uses "C is `trunc n` iff d is an equivalence". That is a characterisation which must be a lemma about the kernel's `trunc n`, not a definition.
- *(T-hom-pt), step 2 (unwritten).* This is the hom-pullback of a lax cotensor, Lemma A for Dʲ (`dj-over-l.md` §16.8, J2), applied to [⟦Dⁿ⟧, C] and [⟦∂Dⁿ⁺²⟧, C]. One has to check that Lemma A's in-house proof uses no rule that leaves with fibration types. Its j = 1 case cites Gepner–Heine's oplax line, which is model-side.

**Not derivable without (G-abs).** I did not recheck the model of `without-fibration-types.md` §3.

## Summary for the author

| | Status |
|---|---|
| (susp) sound, arity finite | ✓ |
| Core `grpd_1` from (susp) | ✓, given (×-out) and (CORE-cons) stay (P3) |
| Core a groupoid at every level | needs (eq) as well (P2) |
| (eq) sound, arity finite | ✓, modulo FULL's tests (P4) |
| (EQ-pt), (INV-pt) | ✓ |
| GM | needs "a mono into a groupoid is a groupoid" (P5) |
| (T-hom-pt) | step 1 ✓ (formal); step 2 = Lemma A, check its dependencies |
| Set model | no longer a model with (susp) (P1) |

## Addendum: §2A, (gen) in place of (eq)

*Read after the author withdrew (eq). §1 is unchanged, and so is my verdict on it.*

- **Soundness.** In Cat_ω, Img(ι_B) is the full sub-object on all objects of B, which is B. So (gen) is sound. It also holds in the Set model, where Core(B) = B. ✓
- **Arity.** The arity is one object variable. Img is an initial model (`full-by-image.md` §1), so (gen) is finite given that former. ✓
- **(gen) ⇔ (E′).** Both directions hold.
  - For (gen) ⇒ (E′): P with s is a model of Img's signature *in every dimension*, because full faithfulness supplies the cells at all levels and not only the arrows. Initiality gives Img(ι_B) → P over B, and (gen) makes that a section. A fully faithful map is monic (see GM above), and a monic map with a section is an equivalence. ✓
  - The converse is immediate. ✓
- **(EQ-pt), (INV-pt), (FULL-uni)** over the core: ✓, as stated.
- **GM is no longer needed**, so P5 is moot, and so is P4 (FULL's tests): (gen) uses no FULL.
- **Item 2's proposal.** Defining a groupoid as an object C for which both C → [I, C] and C → I\C are equivalences is sound. It makes (CORE-grpd) owe both, as the author says. The mirror of (susp) for I\C needs its own check, since the left and right residuals differ in the Gray setting. Its sign computation is the same as §1's, with I on the other side, and that again cancels on collapsed ends.
- **Item 3.** I agree: with a generic object in the middle, I ⊗ W ⊗ I is not a finite shape, and (T-hom-pt) needs (E″) plus a hom formula. The hom formula is the collage-hom question of `pushout-homs-operation.md`, where Lemma 2 of `inner-gap-without-globes.md` is a gluing over I.
- **Truncation by recursion.** Well-founded on the numeral, and the definition is sound. Whether a wanted result needs the filler is a question for `wanted-results.md`.
