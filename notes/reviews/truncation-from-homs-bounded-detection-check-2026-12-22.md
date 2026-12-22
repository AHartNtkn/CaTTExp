# Check of `truncation-from-homs.md` §2.1 (detection without (GLT), for bounded fibres)

2026-12-22, thread "Check the DJ over L derivation". By hand, at argument level, in presentable models, like the note. Rules are read as spec §8.1 (MIX-intro, (×-out)) and §6 (FULL) state them. The cores files are the round 5 answers in `conjectures/answered/invertibility-cores-definability-r5-*` and the round 3 gluing lemma.

## Verdict

- **Lemma A holds**, given one added paragraph (P1). Its bound is on the right object, the target Z.
- **Lemma B holds for monic families** with a two-line proof. **For k ≥ 1 it rests on an unproved step (P3).**
- **Proposition 1′ therefore holds unconditionally for monos.** For relatively `grpd_k` fibres with k ≥ 1 it holds conditionally on P3.
- **The monos claim holds.** The only use of detection in the round 5 low-cut reduction is the gluing lemma, which concerns a mono. The other steps that look like detection are per-cell or per-point tests and do not use Proposition 1. So the *detection steps* of the low-cut reduction need no (GLT). One scope remark (S1) concerns a different (GLT) entry point, which §2.1 does not address.
- **Truncation.** Proposition 3 for C `grpd_m` needs only Lemma A. Propositions 4 and 5 and Theorem 6 go through Proposition 1′ with k = m ≥ 1. So **(T-hom-pt^b) follows from descent^op alone, conditionally on P3** (in both orders).
- **The bound sits on the right object every time** (§4).

## 1. Lemma A

**Rule use.** Step 4 uses (MIX-intro) for t := h′ : (W, ⟦D¹⟧ ▸ Z′), with Z′ = Z/⟦Dʲ⁻¹⟧, and then (×-out) to extend h′ to W × D¹. That is how §8.1 reads the mark. The premise is quantified over every X, as asked: step 2 takes a : X ⊗ D¹ → W generic, and the induction is "for all W at once".

**P1, the right-hand parameter is missing.** (MIX-intro)'s premise is sq(t; a, b) for generic X, *Y*, a and *b : (⟦D¹⟧, Y ▸ ⟦D¹⟧)*. Step 2 treats only Y = ⊤ and b = 1. The general case follows from that one:
1. Put Φ := h′ ∘ (a ⊗ 1) : X ⊗ D¹ ⊗ D¹ → Z′. The case Y = ⊤ says that Φ inverts the generating square at parameter X.
2. D¹ × D¹ is the pushout of D¹ ⊗ D¹ along σ_□ : D² → D¹ ⊗ D¹ and σ₂ : D² → D¹. This is a pushout in Cat_ω, preserved by 𝒞 → 𝒦, and X ⊗ – preserves it. So Φ factors through X ⊗ (D¹ × D¹).
3. Hence sq(h′; a, b) = Φ̄ ∘ (X ⊗ g), where g : D² ⊗ Y → D¹ ⊗ D¹ → D¹ × D¹ is (1 ⊗ b) ∘ (σ_□ ⊗ Y) followed by the comparison κ.
4. D¹ × D¹ is `grpd_2`, because ⟦[1]⟧ is `trunc 1` (`truncation-of-initial-models.md` §5.2, without (T-hom-pt)) and products are taken componentwise. A grpd mark reads the slot in any gap (§8.1). So g is `inv`, and so is sq(h′; a, b).

One paragraph to this effect should be added to step 2.

**Steps 1–3.**
- I checked the quotient Q at j = 1 and j = 2. At j = 2, D² ⊗ D¹ with D² ⊗ ∂D¹ collapsed leaves the two squares s ⊗ e and t ⊗ e, sharing their boundary, and the 3-cell α ⊗ e between them. Collapsing θ gives D¹ ⊗ D¹.
- "Inv iff θ* inv" holds because D² ⊗ Dʲ⁻¹ → Q is an epimorphism and X ⊗ – preserves the pushout. Q and Q/θ are images of polygraphic pushouts of Cat_ω, which is the same transfer that Proposition 3 already uses (P2). The text should say so.
- Step 3 holds. Inv along a colimit parameter is checked on the pieces, because Map(– ⊗ Dʲ⁻¹, Z) → Map(– ⊗ Dʲ, Z) is a mono, and a limit of monos is a mono.

**Erratum (later the same day, `truncation-from-homs-followup-analysis-check-2026-12-22.md` §1).** The paragraph below is wrong. The kernel has no point test at a generic W. Full(D¹\ᵐZ′; inv) ≃ Z′ is not a citable fact, because it is the point test (P) itself at W = Full, and FULL-mark refuses it. So Lemma A proves (P) for bounded targets ⟹ (G) for bounded targets, and everything below that rests on Lemma A (Proposition 1′, the monic case, the gluing lemma) also needs (P) for bounded targets.

**Point test (superseded).** The kernel form is FULL-uni on the pseudo cotensor D¹\ᵐZ′ with the mark `inv`, tested at a point variable, together with Full(D¹\ᵐZ′; inv) ≃ Z′. The note should cite the second fact.
- It is *not* the lax Inv(Z′), which is not Z′ (spec §6, Example).
- Point variables are covered by the hypothesis at U = ⊤, k = 0.

**Bound.** The base case j ≥ m uses only that Z is `grpd_m`. The induction stays in Z: Z′ is used only to curry, and θ* lands in Z. W and X are generic. So the bound belongs on Z, as stated.

## 2. Lemma B and Proposition 1′

**Construction of L_m.**
- A ⊗ σ_j is an epimorphism, so its codiagonal is an equivalence, and only pushouts along A ⊗ σ_j and transfinite composites occur.
- A may range over a small generating set, because A ⊗ – preserves colimits.
- By descent, it is then enough to treat a single A ⊗ σ_j, as the note says.

**P5, the bound is local on the base.** This is used tacitly in Lemma B and in "the result has relatively `grpd_k` fibres". It holds.
- Relative `grpd_k` says that the fibrewise cotensor comparisons V_{j−1}(𝓔) → V_j(𝓔) over B are equivalences, for j ≥ k. Here V_j(𝓔) := [Dʲ, 𝓔] ×_{[Dʲ, B]} B.
- These are cocartesian fibrations, by the argument of Proposition E step 3, which works over a generic base. The comparisons are cocartesian maps.
- Fibrewise cotensors commute with pullback. So the maps clause of descent checks the comparisons on the pieces, and over the lax cylinder on its two ends.

One sentence in Proposition 1′ should say so.

**The monic case.** Lemma B holds for monic families, k = −1, with no further input. Let E₁ → A be monic. Then τ is determined by E₀ → E₁, its value at a vertex of Dʲ⁻¹. The map (A ⊗ Dʲ⁻²) ×_A E₀ → E₀ → E₁ supplies τ′, and uniqueness of maps into E₁ over A gives τ = τ′ ∘ (σ ×_A E₀). Maps of families are the same. So Proposition 1′ holds for a monic E and F = W from Lemma A and this argument alone.

**P3, the general case is unproved.** For k ≥ 1, the step "along E₀ ⊗ Dʲ⁻¹ → (A ⊗ Dʲ⁻¹) ×_A E₀, which is a localisation at mixed cells, …, so τ factors through (A ⊗ Dʲ⁻²) ×_A E₀" needs more than it shows.
- It needs (A ⊗ Dʲ⁻²) ×_A E₀ ≃ (A ⊗ Dʲ⁻¹) ×_A E₀ ⊔_{E₀ ⊗ Dʲ⁻¹} E₀ ⊗ Dʲ⁻². That follows if (A ⊗ K) ×_A E ≃ (E ⊗ K)[vertical mixed cells⁻¹], naturally in K.
- This is the cylinder formula (1) of Lemma C (`truncation-of-initial-models.md` §5.3), but for a generic cocartesian E₀ → A. Lemma C proves it only for fibre products of slices over pasting objects.
- Base change along E₀ → A preserves colimits, so it preserves that A ⊗ σ is an epimorphism. That gives uniqueness of the factorisation, but not its existence.

The claim is plausible: it checks at A = ⊤ (C1′) and at E₀ = A. But it needs a proof, and Lemma B for k ≥ 1 depends on it. Proposition 1′ is otherwise correct as written: Map(W, Z) ≃ Map(P, Z) for every Z that is `grpd_m` holds by Lemma A at j = 1, and the conclusion from L_m P ≃ L_m W holds.

## 3. The monos claim, against each use of detection in round 5

| Place | What it uses | (GLT)? |
|---|---|---|
| Gluing lemma (r3 gluing §1; used in `groupoid-core.md` §1.14 step 2, in the r5 prompt's reduction for low cuts, and by `-followup`) | Its *proof* shows Z = W ⊔_V K groupoidal by mixed localisation on the globes of W. That is (GLT) in the kernel reading. Its *statement* is Proposition 1′ for a monic E and F = W. | **Not needed.** It is replaced by Lemma A and monic Lemma B, both unconditional (§2). |
| Detection principle (r5 analysis, `-comma` §§1–2) | `groupoid-core.md` §1 says that `-boundary` §1 uses it. In fact `-boundary` §1 only borrows its *technique*, the naturality of the comparison of chosen lifts ("as in the cylinder argument for detection"). It does not invoke the proposition. | Not used, so not needed. The note on `groupoid-core.md` should be corrected. |
| `-boundary` §2 and the last step of `-low-cuts` §4 ("a glued preserving map … whose restrictions over groupoidal points are the prescribed inclusions detects the degree d test") | Item 4 (FULL) on the two relative (−2)-tests at groupoid-parametrised points, then (T). No Proposition 1. The kernel's FULL-uni tests at point variables, a special case, so the item 4 premise transfers. | Not needed. |
| `-boundary` §3, steps 2–3 | The lax detection lemma (`-squares` §2): one cell at a time, at its own groupoidal parameter G, by currying into G\Y. | Not needed. |
| `-low-cuts` §5 | Lax graph gluing and fullness at the two K-parametrised ends. | Not needed. |
| `-two-core` | "Top mixed cell invertible by product localisation" is the mixed test at groupoidal parameters. | This is a high cut, outside the low-cut reduction. Not addressed by §2.1. |

So the claim holds: **the detection steps of the low-cut reduction need no (GLT).** The one place where they did, the gluing lemma, is a mono, and it is covered without P3.

**S1, scope remark.** (GLT) also enters the cores line through its definition of a cell. A "cell" has a groupoidal parameter by definition (r5 prompt, "Cells of level k"). The kernel's rules transfer in the right direction for the lifting rule: SUB-uni's premise at a generic X includes the groupoidal ones, and FULL-uni tests at points. But the kernel's (SUB-tail) clause, that cells of a k-core at levels ≥ k are `inv` at every W, is a (GLT) instance for the core itself. The core is not known to be bounded beforehand, so Lemma A does not reach it. That clause belongs to the tail (high) profiles, not to the low-cut reduction. I did not check how the kernel reads the non-tail clause of a low core at a generic parameter. If it is read at every W, that is a further (GLT) instance outside §2.1. The sentence "the low-cut reduction does not need (GLT)" should therefore say "its detection steps".

## 4. Where the bound sits

| Statement | Bounded object | Correct? |
|---|---|---|
| Lemma A | the target Z of the cell (W and X generic) | yes |
| Lemma B | the fibres of the family, relatively, with m ≥ k + 1 | yes |
| Proposition 1′ | the fibres of E and F over W, and the test objects Z of L_m. W is unbounded. | yes |
| Gluing lemma | the fibres of M → W (propositions). W is generic. | yes |
| Proposition 3, C `grpd_m` | C, entering Lemma A through Z = [Dᵐ⁻¹, C], which is `grpd_m` by the exponential ideal | yes |
| Propositions 4 and 5, Theorem 6 | C, entering Proposition 1′ as the relative bound of E_K, B_K, E and B. Their vertical cells are cells of [∂Dⁿ⁺², C] or [Dⁿ, C], which are `grpd_m`. The bases K × C and C are unbounded. | yes |

The table in §2.1 lists the fibres in each row, which matches this. Theorem 6's mirror uses (MIX-intro) on its other side, which the rule's two-sided form provides, and the mirror of P3.

## Owners

P1, P2, P5, the citation for the point test, and the S1 wording are text repairs to `truncation-from-homs.md` §2.1, owned by "Verify coherence for homwise Steiner diagrams". P3 (the cylinder formula over a generic cocartesian base) has the same owner. Until it is proved, (T-hom-pt^b) is conditional on it, but the gluing lemma is not. The correction to `groupoid-core.md` §1 (that `-boundary` §1 does not use the detection proposition) and the S1 scope are for "Get the groupoid core by comprehension".
