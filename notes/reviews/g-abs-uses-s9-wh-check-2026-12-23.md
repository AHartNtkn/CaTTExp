# Reading of `g-abs-uses.md` §9: (W) as the CaTT operation (wh)

*2026-12-23, by "Get the groupoid core by comprehension", at the coordinator's request. Argument level. Read against the mark-free sheet (`spec/kernel-summary.md`: types, |·|, `data`), FULL's rules, and `g-abs-fixed-marks.md` §8 for (W).*

## Verdict: correct. (wh) and (W) have the same strength, the arity is legal, and FULL makes no circle. Three precisions, and one strengthening.

**Same strength.**
- *(W) ⇒ (wh).* F_f is `grpd_1`. A cell into F_f is `inv` iff its image under ι is. The inverse of the image lifts by (FULL-lift), and LIFT₁ compares the composites, so ι reflects invertibility. Since B is `grpd_1`, the universal cell of F_f at the last gap is `inv`, and (GRPD-intro) (Lemma U of `grpd-k-cotensor.md`) gives F_f's datum. P ×_B F_f is a limit of groupoids. Its fibre over a generic q is P_{ιq}, which is contractible by (FULL-pr). So (W) applies. **It holds.** The proof should say that the datum of F_f is built this way, since (W) takes the datum as premise (**P1**).
- *(wh) ⇒ (W).* (FULL-uni) at 1_B, from the premise at a generic b, gives s with ι s ≡ 1. The pullback of the equivalence along s is P ×_B B → B, which is f up to ≡ by base change along ι s ≡ 1. A pullback of an equivalence is an equivalence (limits, (S-conj)). **It holds** in every context Γ, since (wh) is used by substituting its arity.

**The arity is legal.**
- Γ_wh = (B, P : ⋆, their `grpd_1` data, f : P → B). The data are telescopes whose ≡-variables have positive dimension, as for every datum (sheet: the datum's ε : d ∘ s ≡ 1). This is not a pasting context, but the kernel already has operation symbols over arbitrary contexts (the witness `data(s, s′; l, r)` in the sheet), so the form is not new.
- whc_f : P ×_B F_f ≡_⋆ F_f is an identification at type ⋆. The sheet allows it: "t ≡_B u … B is ⋆, an arrow type or a multimap type", with |c| defined for B = ⋆. The ban on ≡-labels on object variables (`kernel-without-marks.md`, *Labels*) concerns indices of limits, not types of operations, so it does not apply.
- **P2.** whc identifies two objects, and the only constraint is whd : |whc| ≡ π. Say explicitly that the pair (whc, whd) is the telescope Inv(π) of the agreed form, so that no stray identification of P ×_B F_f with F_f is introduced beyond the one over π.

**No circle with FULL.**
- F_f's body is Inv(P_b → ⊤), a property in which b occurs (through P_b). So it satisfies FULL-form, including the occurrence condition of spec §6.8 (S93).
- FULL is primitive. Its rules (FULL-uni, FULL-lift, FULL-pr) do not use (W), (G-abs) or (wh). The users of (W) — (T-hom-pt), and through it (O-pd) — come after FULL. (EQ-pt) uses FULL, but it does not use (W). The derivation of FULL from a full image (`primitive-rules.md` §5) used (G-abs) for data, but that is not on the path. **No circle.**
- **P3 (what moves where).** The generic-point premise does not disappear. It moves into (FULL-uni), which already binds a point. So the count of binding formers drops by one because (G-abs) goes. The judgment "at a generic point" stays in the kernel, through FULL. The note's wording ("it needs no judgment about a generic point") is right about the operation but should add this.

**Strengthening (standard 4).** The arity can drop P's `grpd_1` data. Every map into a groupoid is `cocart` (`former-certificates.md` §7.1, the template with X relatively `grpd_1`). A cocartesian fibration over a groupoid whose fibres are contractible is an equivalence. This is sound in Cat_ω, for the same reason that (W) is. With P arbitrary, (wh) is more general, and P ×_B F_f is then a groupoid as a consequence. If the stronger form is kept, (W) ⇒ (wh) needs (W) at a non-groupoid source. So the equivalence of §9 holds between the two stronger forms, or between the two weaker ones. Choose the general one unless a use needs the restriction. I found none: (T-hom-pt) applies it at groupoids, where both forms agree.

**Open:** derivability of (wh), the same question as for (W). It stays with the note's author.
