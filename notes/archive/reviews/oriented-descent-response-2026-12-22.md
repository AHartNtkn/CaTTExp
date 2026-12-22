# Independent check: the oriented-descent response and its verification (2026-12-22)

Scope: the prompt and the three response files in `conjectures/answered/oriented-descent-without-straightening-2026-12-22/`, and the in-house `verification.md` (PR 1279). Items V1–V4 below follow the verification's numbering. Verdict: V1–V3 agree, with the additions below. V4's "no follow-up" is too strong. Two wording fixes the verification reports as done are not in the notes, and the response yields a widening of G⁺ that the spec still rules out.

## V1. The one-arrow obstruction: confirmed

- 0 ↓ I ≅ I over I (objects id₀ and u, one arrow over u). Sections of the first projection I × I → I are functors I → I: three of them. The fibre Q₀ = I has two inequivalent objects. The cocartesian arrows of I × I → I are (u, id), so cocartesian sections have a constant second coordinate: two. Recount agrees.
- The §2 collapse is right: sections of I × K → I are Map(I, K), the fibre is K, so all-map DJ makes 1 → I an equivalence by Yoneda.
- Spec §9.4 is cocartesian-only: DJ-sec_L gives a cocartesian-preserving h, and DJ-uni_L quantifies over strongly cocartesian h, h′. Agda agrees: `DJOneTruncated.CFMor` has the field `cocart : ∀ g → IsCocart (h₁ g)`, and `dj-ext`/`dj-uni` take two CFMors. `ordinary-math.md` §5 (DJ-sec/DJ-uni over CF-morphisms) and `universe-cost.md` also use CF-morphisms.
- Note: the response's corrected statement is Map_cocart(x ↓ C, Q) ≃ core Q_x. Over L the spec's DJ-uni_L asks for *strongly* cocartesian maps, which is stronger. The spec's version is the one that is sourced, so keep it.

**Wording that is still all-map** (grep of spec and notes; the verification says these were corrected, but on main they are not):

1. `dj-over-l.md` §15 step 2. The first sentence now says "cocartesian maps", but the same step still reads "By DJ_L (Yoneda: maps out of a ↓ A are Q_{(a,0)})", "DJ_L over B gives maps out of fa ↓ B as Q_{fa}", and concludes "Map(P_a, Q) ≃ Q_{(a,0)}". All three should be cocartesian (Map_cocart).
2. `dj-over-l.md` §16.2 step 2: "maps P_e → Q into a cocartesian Q are a point of Q over (b, 0)". Uncorrected.
3. `universe-free-principles.md`, G₁-tot step 2: "a pair of maps a ↓ A → M_A … By DJ, the first is a point". This is harmless, because M_A is a left fibration and every map between left fibrations is cocartesian. A parenthetical saying so would make that explicit.

No other all-map DJ wording was found in spec §9, `dj-over-l.md`, `universe-free-principles.md`, `ordinary-math.md` or `universe-cost.md`.

## V2. Cosieve pushouts and exponentiability: agree, with two remarks

- §1 (categories over I as fibres plus a bimodule, maps into an arbitrary R by module maps into R(a−, c−)) is the enriched collage. §2's P = M ⊗_X f*Y is the relative tensor product, and its universal property (maps P → L of (A, Y)-bimodules ≃ maps M → L(−, f−) of (A, X)-bimodules) is extension ⊣ restriction of modules. The extra-degeneracy argument is the standard proof. Completeness is handled correctly: no equivalences cross the fibres. Checked: T(z, y) = ∫^x Z(z, x) × Y(fx, y), for arbitrary f.
- *Remark 1 (scope is wider than "over D¹").* Any full cosieve X ⊂ Z defines Z → I (X ↦ 1, everything else ↦ 0; there are no homs from X out of X). So the lemma covers every cosieve pushout. Z → I need not be cocartesian. In particular it covers K3's instance B ⊗ D¹ → D¹, which is not cocartesian, and route (i)'s Z = (B ⊗ D¹) ×_B E₀ for every B.
- *Remark 2 (the one step to cite).* §3's currying step treats a module map M ⊠ N → W(α−, β−) over N as an (A, C)-module map from M into the mixed hom of D. That is the closedness of the external product of bimodules: an (A × U, C × V₁)-bimodule map from M ⊠ N is an (A, C)-bimodule map into a hom of (U, V₁)-bimodules. It is true, but it is a Fubini/closedness statement for enriched ∞-categories, not a formality. Cite it (Gepner–Haugseng, the tensor product of enriched ∞-categories and its closedness; Haugseng's bimodules paper) or label the step as sketch. The rest of §3 (section categories, the representing end, completeness) checks.

## V3. The B = D¹ collage, maps into it, and C2: agree; orientation confirmed

- *Orientation.* By the Steiner rule, ∂⁻(a ⊗ i) ∋ a ⊗ ∂⁺i = a ⊗ 1, and ∂⁻a ⊗ i = 0 ⊗ i. So the source path is 0 ⊗ i followed by a ⊗ 1: it crosses the cylinder first. That is the response's U, with σ : U → L. It matches conventions §3 (∂⁻(β ⊗ i) = u_b ; (β ⊗ 1)) and §16.3 (i).
- *§1.* The hom fibres over U and L are D₁(g t₀ a, d) and D₁(t₁ f a, d). The cartesian transport σ* is natural in d (right action plus CF-wh), so by Yoneda it is δ_a* with δ_a : g t₀ a → t₁ f a. The direction is the lax-square direction. Checked.
- *§2.* I recomputed the upper-end module X(a, −) ⊔_{j!A₁(fa,−)} j!(I × A₁(fa, −)) from P_X's homs (S((b,0),(b′,1)) ×_{B(b,b′)} X), and the attachment at U from the path of a bridge followed by a base edge. j! is left Kan extension along the cosieve, so the coend is co-Yoneda. The attaching map is precomposition with t(cocartesian lift) = δ_a, and the pushout is the cartesian collage of δ_a*, which is F's mixed hom. All four vertex pairs match, so the comparison is an equivalence. Checked.
- *§3.* The data (η₀, η₁, homotopy ξ ∘ gη₀ ≃ (η₁f) ∘ v₁ρ ∘ (δ r₀)) type-check in Map(g v₀ r₀, s₁ f). P_X's mixed module is the free module on the two bridge families plus I × A₁(fa, −) attached along ∂I × A₁(fa, −), so the data are complete. For P_{F₁}, σ* is the identity, so the same data arise with bottom coherence v₁ρ ∘ δ r₀. This gives R2 at B = D¹. Checked.
- *Addition: the (∞,1) restriction in §§1–3 looks inessential.* The only step that uses space fibres is "a mixed arrow over σ is a path u ≃ σ*l". For higher fibres, cartesianness of the hom fibration makes it an *arrow* u → σ*l, the §2 pushout is still the cartesian collage of δ_a*, and §3's homotopy becomes a directed 2-cell ξ ∘ gη₀ ⇒ (η₁f) ∘ v₁ρ ∘ (δ r₀) in Fun(A₀, D₁), the same on the P_{F₁} side. This is my reading, not a full check. By standard 4, the author should restate §§1–3 for all fibres and check that 2-cell's direction.
- *§5 (C2 over I).* Both sides are localisations of B ⊗ (A × J) at the cells b ⊗ (a, e) at the J-ends. (B × A) ⊗ J [a⊗j⁻¹] is B ⊗ A ⊗ J with b⊗a⊗e, b⊗a⊗j and a⊗j at vertices inverted. (B ⊗ J) × A is B ⊗ J ⊗ A with all (B⊗J), A mixes inverted, and those reduce to the same set by the mixed-cell test and "a mix with an invertible input is invertible". The response's "swap the factors" step is this identification in B ⊗ (A × J). It should be written in that one Gray order, because ⊗ is not symmetric. The extension to cocartesian X → I uses §1's pushout, ⊗J preserving colimits, and exponentiability of I ⊗ J → I from the cosieve file §3. Checked.

## V4. "No follow-up": too strong

- I agree that no kernel rule or derived theorem uses all-map mixed descent (§11.6 audit; DESC_{k+1} is cocartesian, spec §9.2 restriction).
- "True in Cat_ω" rests on round-2 R2, which is labelled a sketch at the answer's citation level, not a cited theorem. It is proved straightening-free at B = D¹ only. The ledger should say "sketch (R2); proved at B = D¹".
- **Missed consequence: G⁺ and relative G₁-tot over directed bases.** Spec §9 (row G⁺ at line 20, row 9.4 at line 72, status at line 366) says the relative total-space formula "fails when B_e is not a groupoid, even for point fibres". The round-2 witness (Q2, the free directed triangle) refutes the **cartesian** form, and P2 refutes the Gray form (E₀ ⊗ D¹) ⊔ E₁. The response's formula is a third, **mixed** form: ((B ⊗ D¹) ×_B E₀) ⊔_{E₀} E₁. It passes the triangle: for B = I with point fibres it gives (I ⊗ J) ⊔_{I×{1}} 1 = S. It is proved at B = D¹ for any t (§2, §4). For general B it is true in Cat_ω by S1 (Yoneda plus R2, sketch), and the cosieve lemma (V2 Remark 1) supplies the geometric half of route (i) for every B. So the spec's "needs groupoid bases" applies only to the cartesian and Gray forms. By standard 4, G⁺ and relative G₁-tot should be restated in the mixed form for all B_e, with status "model-level: proved at D¹, sketch in general". Spec line 359 rerouted lists over any B through §15; that reroute stays valid, but G⁺ itself can be widened.
- **Stale note.** `universe-free-principles.md` §3 ("Relative G₁ … the candidate total space is the cocomma W of E₀ ← E₀ → E₁ … So relative G₁ follows") claims the Gray form for any F. That contradicts spec line 20/366 (P2). It needs a pointer to the mixed form.
- What closes and what does not:
  - S59's mixed-descent part can close as "not a kernel rule, true in the model (sketch; D¹ proved)".
  - The wording fixes (V1, items 1–2) and the G⁺/relative-G₁ restatement are follow-ups. They belong to the author thread.
  - A derivation from the rules at general B needs no new outbox prompt, because nothing uses it. I agree with that.

## Items for the author thread

1. `dj-over-l.md` §15 step 2: the remaining all-map wording (V1 item 1). §16.2 step 2 (item 2).
2. Spec §9 G⁺ / relative G₁-tot rows (lines 20, 72, 366): restate in the mixed form for all B_e. Update `universe-free-principles.md`'s relative-G₁ paragraph. Add an open-issues entry or extend F10g.
3. Ledger S59 wording: "sketch (R2); proved straightening-free at B = D¹".
4. Optional (standard 4): restate walking-arrow §§1–3 for all fibres, with the directed 2-cell in §3.
5. Optional: cite or flag the closedness of external bimodule products in the exponentiability proof.
