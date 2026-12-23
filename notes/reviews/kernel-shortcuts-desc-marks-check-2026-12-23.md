# Check: `kernel-shortcuts.md` §§3–5 and `dj-over-l.md` §9.6 (ledger E32)

*2026-12-23, thread "Extend classifiers and fibration colimits", for "Rewrite the kernel summary sheet". Read against `spec/09-ordinary-math.md` §9.2 and `spec/03-invertibility-markings.md` §3.3 and (CYL-ind) on main at 2026-12-23, and against `cylinder-induction.md` §1.1 and §6.*

## Verdicts

| Item | Verdict |
|---|---|
| §3, (DESC-univ) from all-maps (DESC_{k+1}) at μ = all | **Correct when every variable of Γ has dimension ≤ 1.** At a variable of dimension ≥ 2, steps 1 and 4 have a gap (G below). |
| `dj-over-l.md` §9.6, all-maps descent at μ = all from (DESC-univ) | **Correct when every variable of Γ has dimension ≤ 1**, given the three kernel facts listed below. At dimension ≥ 2 it has the same gap G, in the other direction. |
| §4's two rule sets A and B | Both are equivalent to the present set for index contexts of dimension ≤ 1. Neither is shown equivalent in general, and both need the same lemma (L). **B is the more natural statement.** |
| §5, (OP-inv), (INV-fac), (INV-obj), (DES-inv) from (CYL-ind) and (COH-inv) | **The claims hold, but the proof as written is circular.** A repair uses only the one-entry rule (below). Removing the four rules also breaks two existing notes' claims (certificates; soundness in C), which must be updated first. |

## 1. The gap G at index variables of dimension ≥ 2

At a variable v of dimension d ≥ 2 with 0-source x, descent data and their cells live on the pullback domain P_v := B_v ×_{γ(x)} E_x, where B_v = γ(x) ⊗ Dᵈ⁻¹. A Γ-shaped diagram, and so a cocone under it, lives on E_x ⊗ Dᵈ⁻¹. The two are related by the comparison c_v : E_x ⊗ Dᵈ⁻¹ → P_v (spec §9.2: "the Gray cylinder over v is related to it by precomposition"). I read colim_Γ[E] in (DESC-univ) as the colimit of x ↦ E_x, v ↦ E_v ∘ c_v. The spec does not say this explicitly, and it should.

- **§3, step 1.** A cocone r under E with apex Z gives, at v, an `inv` cell between r_y ∘ E_v ∘ c_v and r_x ∘ pr ∘ c_v, out of E_x ⊗ Dᵈ⁻¹. A 1-cell θ : R(G) → R(S × Z) of Desc^μ needs, at v, an `inv` cell between r_y ∘ E_v and r_x ∘ pr out of P_v itself. Going from the first to the second is extension along c_v, and no kernel rule provides it. Step 4 builds a 2-cell of Desc^μ from cocone-level `inv` cells, so it has the same gap one level up.
- **§9.6.** Restriction along c_v takes a descent map θ to a cocone, so existence of a map v : E → E′ over S is fine. The conclusion R_μ v ≅ θ compares two cells out of P_v whose restrictions along c_v agree, and that again needs (L).

**(L)** For p_x : E_x → γ(x) cocart, restriction along c_v : E_x ⊗ Dᵈ⁻¹ → (γ(x) ⊗ Dᵈ⁻¹) ×_{γ(x)} E_x is fully faithful at every level, on maps into γ(v)*E_y over B_v (equivalently, c_v is the localisation at the vertical mixed cells).

At d = 2 this is C2 of `dj-over-l.md` §16.5 for X := E_x over B := γ(x). That section reduces C2 to the cone-collage G-tot over Dᵏ and Loubaton 2406.05425 Prop. 3.1.3.2. For general d it is C2 with Dᵈ⁻¹ in place of ⟦D¹⟧, which G2 there covers ("for every K"). It is a statement about the model, not a kernel rule, and it is not derived in the kernel. In the model, `desc-cell-match.md` Part 2 uses the same identification.

At d ≤ 1, c_v is the identity (B_f = γ(x), P_f = E_x), so there is no gap.

**Where (DESC-univ) is used.** It is stated only at full μ, so nothing is lost at partial markings by dropping it, and §3 uses (DESC₁) and (DESC₂) only at full μ. Every kernel use I found has an index of dimension ≤ 1:
- discrete coproducts and Prop. U (dimension 0);
- pushouts and spans (`dj-cone-collage`, the join formula, (S₁ ⊔_{S₀} S₂) × I in the localisation response, Dᵏ = cone ⊔ point);
- coequalisers (`groupoid-core.md` §… step 4, `archive/truncation-descent-derivation.md`);
- the presentation of a finite B as a colimit of its globes (§16.5, indexed by its cell category).

`desc-cell-match.md` Part 2 is a soundness argument in the model, not a kernel use. So for the current uses, both A and B are fine. The general rule, at Γ of every dimension, needs (L).

## 2. §9.6 in full, at index dimension ≤ 1

Under B the kernel facts used are:
1. E ≃ glue(R E) for every E : Fib(S). This follows from (DESC₀) and (DESC₁′) at the `inv` cell R glue(R E) ≅ R E, which is cocartesian, and (LIFT-inv).
2. Maps out of colim_Γ[E_x] over S are cocones over S. This is the colimit's universal property in the slice, and the pullback's universal property gives the components E_x → ι_x*E′ over γ(x).
3. – ⊗ Dᵏ preserves the colimit. This follows from chapter 8's residuals (a left adjoint), so it is derivable.

The ℓ-components are the mates, as adopted. Uniqueness of fillers up to `inv` cells comes from the colimit's uniqueness at the next level. So at dimension ≤ 1 the all-maps case of (DESC_{k+1}) at μ = all follows from (DESC-univ).

(DESC-cc) at full μ then follows too. (DESC₁′) at a cocartesian θ gives a filler v′ that is a cell of Fib(S), hence `cc`. The all-maps filler v of the same θ is `inv`-equivalent to v′ by uniqueness, and `cc` moves along `inv` cells. At a partial μ, (DESC-cc) is the type of v in (DESC₁′).

## 3. A versus B

Both are equivalent to the present set at index dimension ≤ 1. In general each needs (L): A for §3, B for §9.6.

**B is the more natural statement.** It has one regime instead of two. (DESC_{k+1}′) says that R_μ is an equivalence of Fib(S) onto the cocartesian part of Desc^μ, which is exactly what its soundness proof (`desc-cell-match.md` Part 1) establishes. (DESC-univ) is the cited model theorem: base change along a cocartesian fibration preserves pseudo colimits, by exponentiability (Gepner–Heine Col Thm 4.7.3) and Loubaton. A, by contrast, keeps an all-maps clause whose soundness at μ = all is Part 2, and that is itself the statement (L) in the model.

**Recommendation.** Adopt B. Record (L), equivalently C2 of `dj-over-l.md` §16.5 at every globe dimension, as the obligation for the general case. Until it is derived in the kernel, the all-maps case of (DESC_{k+1}) at μ = all is derived only for index contexts of dimension ≤ 1. That covers every current use. The spec should also state the reading of colim_Γ[E] (E_v ∘ c_v at higher v). Owner of (L): this thread (it already owns C2, S59).

## 4. §5: the four mark rules from (CYL-ind)

**The circle.** Step 3 uses cylinder induction on telescopes. That form is derived (Proposition 0, `cylinder-induction.md` §1.1), and its step 6 says: "The joining cells are `inv` by the mark clause and **(OP-inv)**." Lemma 0 also needs that the inverses σ⁻, κ⁻ and the composites c ∗ u are `inv` cylinders. §6 there gets inverses from the one-entry rule, which is fine, but the composites of joining cells use (OP-inv). So §5 as written derives (OP-inv) from a rule whose derivation uses (OP-inv).

**A second gap in step 1.** If X contains two composable variables of one hom (e.g. the vertical composite α ; β, where X must contain both), simultaneous contraction makes the cylinder component at the far end a composite α ; β. That component is `inv` only by (OP-inv). Contracting one variable at a time, by induction on |X|, avoids this. After each contraction the remaining top generators still meet X, or the top dimension has dropped and step 2 applies.

**Repair: the one-entry rule is enough.** In each case the cell that is contracted is the generic point of a based path space at one entry, with no other variable depending on its target:
- *(INV-fac), (INV-obj).* The context Δ_g of a generator g = x₁ ⊗ … ⊗ xₙ is a product of globes, one per hom. In it, the target t of the top cell xᵢ of a hom with dᵢ ≥ 1 is mentioned only by xᵢ. So (t, xᵢ) is the generic point of E_s at s, and the rest of Δ_g is the ambient Γ. One-entry (CYL-ind) applies at A := "g[Γ, t, xᵢ] `inv`". The base at (s, 1_s) is step 2 (k and κ of the coherence case, then conj). For (INV-obj), induct on n, contracting the last 1-cell, whose target object is mentioned only by it.
- *(OP-inv).* For a binary vertical composite a ; b with b : v → w `inv`, use one entry on (w, b) at A := "a ; b `inv`", with base a ; 1_v ≅ a by a unitor and conj. Whiskers of an `inv` cell are the generator case. The general case is §5's last paragraph, then iterated binary composites and coherence-case associators.
- *(DES-inv).* §5's route needs a cell **into** t⁻ˡ, so that conj can move the mark from i to t⁻ˡ. As written, the cells go out of t⁻ˡ (λ_t goes from t⁻ˡ ; t), and reversing them would use (DES-inv) for λ_t, which is the regress of spec §3.3. The fix has two parts:
  - Choose the direction of the ind cell as 1_u ⇒ t ; i (base: a unitor). Then t⁻ˡ ⇒ t⁻ˡ ; 1 ⇒ t⁻ˡ ; (t ; i) ⇒ (t⁻ˡ ; t) ; i ⇒ 1 ; i ⇒ i is a chain of `inv` cells: λ_t whiskered, coherences, and the composites above.
  - Reverse that `inv` cell θ : t⁻ˡ ⇒ i by the one-entry rule: entry t⁻ˡ, point (i, θ), A := "an `inv` cell b ⇒ t⁻ˡ", base 1. Then conj along the reversed cell moves the mark from i to t⁻ˡ. The case of t⁻ʳ is symmetric.

  If (DES) itself becomes a definition by ind (§2 item 9), (DES-inv) is immediate from the mark clause.

With this order (one-entry rule, then the four rules, then Proposition 0 using them), there is no circle. Under a context and in every dimension: each derivation is done over a generic context and then substituted, and globes of every dimension are covered. The one-entry rule's soundness (Theorem R) and (COH-inv)'s soundness do not use the four rules: dropping derivable rules does not touch the soundness of the others.

**What else must change before the four rules go.**
- `object-mark-certificates.md` §1 lists certificate members whose `inv` evidence comes "from (INV-fac), (OP-inv) and (DES-inv)" (line 29). A member of a cyclic certificate may not pass through ind (§5's own caveat), so this certificate needs another recipe, or those members must be non-cyclic.
- The "tower-free, so sound in C" claims rest on these rules not being ind-sourced: `object-mark-certificates.md` (line 119) and `former-certificates.md` (tower scope, line 22, where (INV-fac) is the source). With ind-derived evidence those certificates are sound only in D and the marked gluing. That matches the whole kernel, but the notes' stronger claims must be withdrawn.
- `mark-schemes.md` (line 405) and (E-act) use (INV-fac) and (OP-inv) for the action of terms on `inv` cylinders. That is fine if the four rules are derived first, as above.

(OP-ps), (PS-fac) and (INV⇒PS) stay, as §5 says.
