# Verification of the oriented-descent response (2026-12-22)

The prompt is `prompt.md` and the response is in three files: `response-analysis.md`, `response-cosieves.md` and `response-walking-arrow.md`. The verification below was done in house, and an independent check has been requested.

## V1. The DJ obstruction (analysis §§1–2): correct, and a defect of the prompt, not of the spec

- *Recount.* 0 ↓ I ≅ (I, id). A map 0 ↓ I → I × I over I is a section, i.e. a functor I → I, and there are three: constant at 0, the identity, and constant at 1. The fibre Q₀ = I has two objects. So the all-map reading of DJ fails. Requiring the arrow of the slice to go to a cocartesian arrow, here (u, id), forces the second coordinate to be constant, which leaves two maps. That matches.
- *The collapse argument (§2)* is right too. All-map DJ with K arbitrary makes 1 → I an equivalence.
- *Where the all-map reading appeared.* It appeared only in the prompt, whose (DJ) axiom said "maps x ↓ C → Q over C". It does not appear in:
  - the spec. DJ-sec_L gives a cocartesian-preserving h, and DJ-uni_L quantifies over strongly cocartesian h, h′ (spec §9.4);
  - the 1-truncated Agda. `DJOneTruncated.CFMor` has the field `cocart : IsCocart (h₁ g)`.
- *Uses in the notes.* `dj-over-l.md` §15 step 2 (and §16.2 step 2, and the lists derivation) wrote "maps P_a → Q into a cocartesian Q". Those must be *cocartesian* maps, and that wording is corrected. The arguments go through unchanged with the cocartesian reading. DJ's uniqueness identifies the free cocartesian fibration among cocartesian maps, and the lists derivation's algebra maps are strong morphisms, i.e. cocartesian. Review B1 already pointed this way.

## V2. Cosieve pushouts and exponentiability over D¹ (cosieves file): correct, at model level

- The two-colour description of categories over I (fibres plus a mixed bimodule) is the standard enriched-collage presentation (Gepner–Haugseng; Haugseng's bimodules).
- The pushout's mixed module is the two-sided bar ∫^x M(a, x) × Y(fx, y). Its universal property is checked by the usual free-module argument (the extra degeneracy). It works for arbitrary f and arbitrary Z → I. This is exactly the lemma our §16.2 route (i) needed for Z = (B ⊗ D¹) ×_B E₀.
- Exponentiability of every map to I is proved by constructing the right adjoint D (section categories and the mixed section hom). The construction is the standard one, enriched.
- *Scope.* These are proofs in the cartesian-enriched presentation of Cat_ω, without straightening. They are not derivations from the kernel's rules.

## V3. Relative collage, maps into it, and C2 over B = D¹ (walking-arrow file): correct as stated

- The Gray square's mixed hom from (0,0) to (1,1) is σ : U → L, with U the path that crosses the cylinder first. That matches our orientation (§16.3 (i): the cell runs from the upper to the lower path).
- §1's transport data (t₀, t₁, δ) with a possibly non-invertible δ, §2's collage and §3's maps into it all hold for (∞,1)-fibres. §5's C2 over I holds with no bound on dimension. It uses the mixed-cell test, which is our §16.8 (L-inv), together with Gepner–Heine Cor. 2.3.24 and Loubaton Prop. 2.3.3.6.
- General B and higher-dimensional fibres for the collage are not covered. As the response says, the derivation from the corrected axioms is open.

## V4. What the kernel needs

- **Nothing uses all-map mixed descent.** No rule, derived theorem or encoding in spec §9 depends on it (§11.6 audit; every gluing there is of cocartesian maps). The kernel's DESC_{k+1} is the cocartesian form, which is sourced (round 2, Q3).
- **Soundness is a model question, and the statement is true in Cat_ω.** All-map mixed descent holds there by straightening (round-2 check R2). The response adds straightening-free proofs for B = D¹. So *if* the statement were ever made a rule, its soundness is already covered by citation.
- **A derivation from the rules is not needed.** It would matter only if mixed descent became a derived theorem that something uses. Nothing does. So no follow-up prompt is written (Anthony: nothing in the outbox that the project does not need).
- **What the response does settle for us.** (i) The cosieve formula and exponentiability over D¹ hold in the model. (ii) The prompt's DJ axiom was mis-stated, and the spec is not affected. (iii) Our chain (§§16.2–16.9) is confirmed in the model for B = D¹.

## Consequences

- S59's mixed-descent part is closed: it is true in Cat_ω, not a kernel rule, and nothing depends on it. The in-house chain stays in `dj-over-l.md` §16 as partial work.
- `dj-over-l.md` §15 / §16.2: "maps" → "cocartesian maps" in the freeness steps.
- The prompt is retired as answered.

## Independent check (`notes/reviews/oriented-descent-response-2026-12-22.md`)

V1–V3 are confirmed. V4 is refined. (a) "True in Cat_ω" rests on the round-2 R2 sketch, and is proved only over D¹. (b) A missed consequence: relative G₁-tot and G⁺ widen to all B_e in the mixed form. Both are carried into the spec and `dj-over-l.md` §16.10.
