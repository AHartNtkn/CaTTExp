# Review: DJ_L at full height under the new CF-L (`dj-over-l.md` §12, §12.1)

Independent review, 2026-12-22, worked from the text of §12 and §12.1 (PRs 1169, 1178–1180), against Steiner, *Omega-categories and chain complexes*, HHA 6 (2004), arXiv:math/0403237, and Gepner–Heine arXiv:2607.18418.

**Verdict.** DJ-cocart_L at full height is correct at sketch level. That covers Lemma A, the Claim(n) induction, and CF-wh at points, with the precisions below. **DJ-sec_L and DJ-uni_L are not proved.** The construction of h applies ℓ^♮ to a family that is not pseudo (F1), and the strongness and uniqueness steps are not arguments as written (F1, F2). Two citations are wrong or imprecise (F3).

## (a) Lemma A

- **Every e-boundary flips: yes.** With ∂^α(x ⊗ y) = ∂^α x ⊗ y + x ⊗ ∂^{(−1)^{|x|} α} y and ∂^α σx = σ∂^α x for |x| ≥ 1 (no sign), the e-term of ∂^α(σx ⊗ e) is σx ⊗ ∂^{(−1)^{|x|+1} α} e, the opposite of x ⊗ ∂^{(−1)^{|x|} α} e. I checked the vertex case |x| = 0 separately, since there ∂^α σx is a vertex of Σ: ∂^−(σx ⊗ e) = v₀ ⊗ e + σx ⊗ 1, i.e. the composite (σx ⊗ 1) ∘ (v₀ ⊗ e) ↦ v ∘ f, and ∂^+ ↦ g ∘ u. So the cell runs v f ⇒ g u, while x ⊗ e runs from x ⊗ 0 to x ⊗ 1. Exchanging the ends uniformly makes all levels match.
- *P1 (the exchange is bookkeeping).* After relabelling, the result is simply
  Hom_{[I,C]}(f, g) ≅ Hom(b, b′) ×_{Hom(a,b′)} [I, Hom(a, b′)] ×_{Hom(a,b′)} Hom(a, a′),
  with source leg (– ∘ f) and target leg (g ∘ –). No reversed I is needed. The alternation then comes from *which end is fixed*. For a ↓ C = {a} ×_C [I, C] the source component is fixed at 1_a, so the connecting cell is kφ ⇒ φ′, which is a slice. For X/b the target component is fixed at 1_b, so the cell is t ⇒ t′u, which is a coslice. This is GH Cor. 2.3.24, **second line** (Mor in Fun^oplax(D¹, B) as the oriented pullback ×⃗). The kernel's [I, C] is GH's Fun^oplax(D¹, C), since maps W → [I, C] are maps W ⊠ I → C (`conventions.md` §3). §12.1 should cite that line.
- **Freeness citation.** The theorem is **Steiner 2004, Theorem 6.1**: if K has a loop-free unital basis, then νK has a presentation with the atoms as generators and the boundary relations d^α⟨b⟩ = w^α(b). That is exactly "a functor νK → C is an assignment on atoms compatible with the boundaries". Thm 5.7 gives the "freely composition-generated" form. Two further facts are needed:
  - closure of (strongly) loop-free unital bases under ⊗, which is Steiner 2004 §3 (the paragraph after Example 3.9: strong loop-freeness of A ⊗ B under the stated order);
  - ν(K ⊗ L) ≅ νK ⊗ νL and ν(ΣK) ≅ Σ νK on Steiner complexes (strongly loop-free), which is Ara–Maltsiniotis (the Gray tensor is defined that way). arXiv:1607.00668 is the right reference for suspension and joins. Use *strongly* loop-free throughout, since the monoidality of ν needs it.
- *P2.* Step (iii) needs naturality in maps of globular sums (Θ), not just globes, to get an isomorphism of ω-categories rather than of globular sets. The same freeness argument covers globular sums, which are Steiner complexes.

## (b) Claim(n) and CF-wh

- **Level 1 is direct from Lemma A.** Mor((c′, kφ), (d, ψ)) = Mor(c′, d) ×_X X/ψ along (– ∘ kφ). Pasting the pullbacks gives GH Def. 3.2.2's square for (k, 1). This is cleaner than "§3.2 is representable", and it holds at every height.
- **Induction: closes.**
  - The hom maps of π_a are pullbacks of X/φ′ → X along (– ∘ φ). X/b → X is GH-cartesian at level 1 (a lift with specified target is (x, t∘u) → (y, t) with identity filler).
  - "Dually for C/a" is justified by the total dual: (C/a)° ≅ a ↓ C°, because (A ⊗ B)° ≅ A° ⊗ B° and I° ≅ I with its ends swapped. GH-cartesian is the coop-dual of GH-cocartesian (Def. 3.2.3). So Claim(n) for C/a is Claim(n) for a ↓ C°, and the simultaneous induction is sound.
- **CF-wh at points: holds, but the argument must say why.**
  - Post-whiskering by (k′, θ′) is the map of slices X/φ′ → X′/φ″, t ↦ θ′ ∘ (k′ t), over the functor k′ ∘ –. It preserves identity fillers.
  - Pre-whiskering by (k₀, θ₀) sends a distinguished 2-cell (κ : k ⇒ l, θ = ψ ∘ κφ) to a cell whose filler is the **interchange** of κ and θ₀, (κφ)(kθ₀) versus (lθ₀)(κ k₀φ₀). That is an identity only because C is an ω-category, so interchange inside C is strict.
  - *F2a:* say this, and put the characterisation "distinguished ⟺ invertible filler at each level" into the induction hypothesis, since CF-wh uses it.
- **F2b (generalised elements).** Spec §9.2 states CF-hom "for all generalised elements x, y : T → E". If Hom_E(x, y) means the fibred hom T ×_{E×E} [I, E] over T, everything reduces to points by Lemma B. If it means the hom of Fun^lax(T, E), then the interchange above is a Gray cell between T-families. It is non-invertible in general (the Gray square again), and the whiskered cartesian cell is then *not* distinguished, so CF-wh fails for π_a. The spec must say which reading it uses, and it should be the fibred one.

## (c) DJ-sec_L and DJ-uni_L

- **F1 (h is not constructed).** §12 applies ℓ^♮ to "the radial family … which is pseudo, with identity fillers, hence in the marked image". It is not pseudo. Its naturality at (1, α) in 0 ↓ D² is α, which is the very example of §11.1 and `Descent/DJCocartFamilies` (`families-defect`). Likewise the universal comma cell φ : a! ⇒ π_a, viewed as an (a ↓ C)-point of the comma, is lax at every non-invertible θ, so it is not a point of the marked comma, and ℓ^♮ does not apply to it.
  - The old proof used the lax ℓ, which the new CF-L no longer has.
  - What is needed is the lift of *lax* families into the distinguished arrow object: r : B_d ≃ p ↓ X restricted to distinguished squares, which is GH Cor. 4.3.15. Response 2 §4 of the fibrations answer uses it.
  - So either cite Cor. 4.3.15 (it is not Thm 4.5.6, so §12's goal survives), or derive "CF-1 + CF-hom ⇒ r|_{B_d} is an equivalence" in house. The latter is the real content, and it is not in §12.
- **Strongness at level n+1.** "Sends identity-filler lifts to lifts because h is built from ℓ^♮ and CF-wh" is not an argument. The working argument (Response 1 §4, Response 2 §6) is:
  - c_l (h(b) χ_x) = c_k with c_k distinguished;
  - cancellation of distinguished cells gives that h(b)χ_x is distinguished;
  - reflection along the cocartesian χ_x by its hom pullback gives that h(b) is distinguished.
  
  At the strict height it used "local ⟺ cartesian filler" for the lax hom-adjunction, which is gone at full height. With h defined through B_d (F1), the squares of h are distinguished by construction, and the argument runs level by level, using (FF) with prescribed image at each level. Review P1 covers (m, 1) at every level, because its comma filler is an identity.
- **DJ-uni_L.** As written it is a one-line claim. The full-height argument is Response 2 §6 ("Why (7) also computes the requested cells"): pseudo on radial arrows ⟹ strong, by cancelling the last cartesian factor, plus existence and uniqueness. Existence and uniqueness there come from Thm 4.5.6 or from the K_x construction of Response 1 §5, which again used the hom-wise locality. §12 needs either that argument rewritten with B_d, or a citation.

## (d) Gepner–Heine citations

- **Thm 1.7.1 (3): correct** as used. Its alternation at every level follows by iterating it with its dual. Def. 3.2.3 *is* available (locally cartesian = locally coop-cocartesian), so §12 item 2 can be closed on the text: GH's level-n variance and Lemma A's level-n slice/coslice parity both alternate strictly from the same level-1 values.
- **Cor. 2.3.24: correct.** It is the hom of Fun^{lax/oplax}(D¹, B) as an oriented pullback. Cite the oplax line (P1).
- **F3: "§3.3 (limit closure of fibrations)" is wrong.** §3.3 is "Locality principles for fibrations" (Lemma 3.3.1, Prop. 3.3.2, Cor. 3.3.3: fibrewise detection of equivalences and truncations). Pullback stability is **Remark 3.2.7**, stated for (n-)anticocartesian fibrations, and for GH's (co)cartesian ones by the duality. (Response 2 of the lax-straightening answer makes the same miscitation.)

## Disposition

F1 (construction of h, and with it strongness and uniqueness), F2a/F2b (CF-wh) and F3 go to the author thread ("Re-derive DJ and its consequences over L"). Until F1 is fixed, §12's status line should read: DJ-cocart_L at full height, sketch; DJ-sec_L and DJ-uni_L at full height, open (or by citation of Cor. 4.3.15 and Thm 4.5.6).
