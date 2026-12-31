# Metatheory rows for (unit) in the contraction form

*2026-12-23, thread "Review the conservativity reduction proof", at the coordinator's request (ledger S117). Argument level. Read (`reviews/contraction-unit-metatheory-check-2026-12-23.md`): holds, with U-1 to U-3 applied. The rule is `morphisms-by-contraction.md` §9, and it is on the sheet (`spec/kernel-summary.md` §6). Its background is `reviews/unit-by-contraction-attack-2026-12-23.md`. "Check kernel derivations and decidability" reads the rule itself. This note is the companion of `contraction-nat-metatheory.md`.*

```
(unit)     p : C[[τ]]     ⟹   p⦃h⦄ : C        for the generic h : υ → τ (Δ first) or h : τ → υ (Δ last)
(unit-β)                  ⟹   p⦃[τ]⦄ ≡ p
           τ a structure of Δ over Γ,  C any type over Γ, h of multimaps or of cells between them
```

## 0. Result

**Each row is the row of (coh′) and (coh-β), with the space of morphisms in place of the based path space.** That space is contractible in every model the theorems use, and this is the only input. There is no condition on C, because restricting a family of any variance along an equivalence of bases is an equivalence. For (nat) the base was a coslice with an initial object, which is not contractible, and that is why (nat) needs a covariant target.

Write M(τ) for the **space of strong morphisms** between υ and τ, in the direction of the rule: the core of the hom *(U-2)*. h is a context entry, so C is a family over this space, and families are invariant under its paths, which are invertible. Nothing in the rule indexes over a directed cell between morphisms.
- **M(τ) is contractible.** That is what "υ is initial (first) or terminal (last)" means: an initial or terminal object has contractible mapping spaces.

| Row | Replaces | Content |
|---|---|---|
| **Soundness** in C and D | (unit) in the §6 first and last rows of `kernel-soundness.md` S.2, which held only at carriers (S117) | a family over a contractible M has a section with a given value at [τ], unique up to a contractible choice (§1) |
| **Theorem R** | (unit) in P4 (first) and in P4 with the last-structure lemma (`theorem-r-proof.md` §4.4, S.3) | P10's package with base M_{J′}(τ), contractible in 𝒱^{J′} for every shape J′ by P4. (unit-β) is the comp of P10 (§2) |
| **T5, Gl^J** | the (unit) part of the §6 rows of `kernel-soundness.md` §62 | the same package, with M contractible in Gl^{J′} by H5 there. No new input (§3) |
| **Canonicity** | (unit) in the glued first and last structures (`canonicity-new-kernel-assembled.md` §§10, 14.1, 17) | the value is the transport of p along the path [τ] ⇝ h in M_Gl. Its syntactic part is p⦃h⦄ (§4) |

*Why no translation route.* For (nat) both forms were sound, and `contraction-nat-metatheory.md` §1 moved the rows across. The old (unit) had no complete statement at entries other than the carriers (S117), so there is no sound old row to translate from. The rows here are direct.

## 1. Soundness in C and D

- **Data.** Γ, a structure τ of Δ over Γ, and the family C over Γ, M(τ), with the value p at [τ].
- **Value.** M(τ) ≃ ⊤, by the universal property. So restriction to the point [τ], from sections of C over M(τ) to elements of C([τ]), is an equivalence. This holds for C of any variance: C is a functor out of the category of contexts over Γ, M(τ) and C([τ]) its restriction along ⊤ → M(τ), which is an equivalence. p⦃h⦄ is the section with value p, at h. (unit-β) is the identification of its value at [τ] with p.
- **In D** *(corrected after U-1)*. D, the coinductive model, is the reflective subcategory of coinductively complete objects (`kernel-soundness.md` §61.3). First and last structures exist there (the S.2 rows marked D), and an initial or terminal object has contractible mapping spaces in any (∞,1)-category. So the row is the same. (The total dual of S.3 is a different thing, and it keeps first structures first and last structures last.)
- **Inputs beside the carrier.** Here h = (f, θ), as in `morphisms-by-contraction.md` §9. The space of such pairs is the fibre of the currying equivalence over α or σ (`kernel-soundness.md` S.2, inputs beside the carrier, read in `reviews/tensor-and-inputs-rows-check-2026-12-23.md`), so it is contractible too. The row is the same.

## 2. Theorem R

The package of (coh′) is P10 (`theorem-r-proof.md` §4.1, "the general form"): an iterated based path space, contractible, and families invariant under paths. Here the base is M_{J′}(τ), for a shape J′.

- **Data.** At a shape J′: Γ's value, τ a J′-structure of Δ in 𝒱^{J′}, and h ∈ M_{J′}(τ), a morphism of J′-structures between υ_{J′} and τ. Also the values of the ends of C.
- **M_{J′}(τ) is contractible.** υ_{J′} is the initial (or terminal) Δ-structure in 𝒱^{J′}, by P4 (first, with H5 by the relative Ran of Lemma 1.2) or by P4 with the last-structure lemma. This is the same P4 that gives (form) and (lift). It holds at every J′, including J′ = J × Λⁿ. So a Λ-family of h's is an arrow in a contractible space, and the variance of C along Λ never enters.
- **Solutions.** A triple (γ, c, ι): a path γ : [τ] ⇝ h in M_{J′}(τ), an element c of C at h, and ι : c ≃ γ_* p. The space of (c, ι) for a fixed γ is contractible, and so is the space of γ. *(S-contr)* holds.
- **(S-face), (S-deg).** The data and the solutions restrict along faces and projections, since M, C and the transport do (P4's values are natural in J′, and the ends of C are by Theorem R for those terms).
- **(unit-β).** On the data with h ≡ [τ], prescribe γ := the constant path and (c, ι) := (p, id). These data are closed under faces and projections, so the relative Lemma S extends the choice. Then p⦃[τ]⦄ has the value p, and unitβ is the degenerate cell. This is "comp of P10: the path is constant", the (coh-β) row of S.3.
- **What drops out.** P4 at present also carries "model-morphism cells" for (unit), with a uniqueness clause at carriers only. That clause goes. The cells of [τ] ≡ h at every entry are items 2 and 3 of `morphisms-by-contraction.md` §9, so they are instances of this package.

## 3. T5 in Gl^{(J)}

The package of §2 in Gl^{(J′)} needs:
- M_Gl(τ) contractible. *First:* the glued initial model is initial, by H5 for Gl^J with Lemma L. *Last (U-3):* the glued terminal object is (P, U_syn, x), with P the last C-structure over G(U_syn) (`canonicity-new-kernel-assembled.md` §10.4). For a glued structure (S, X_syn, s):
  1. the syntactic parts of the morphisms form M_𝒮, which is contractible because 𝒮 is a model of (unit): by (unit) at C := cells between two morphisms, and again at their cells, any two morphisms are joined at every level;
  2. over a fixed syntactic morphism m, the C-parts are the morphisms of C-structures over G(U_syn) from (S, G(m) ∘ s) to P. P is terminal in that slice, by its construction through presentability of the fibre. With sources N ×_P X this needs N_C ×_{P_C} – to preserve colimits, which holds because pullback in Gl is componentwise (G preserves pullbacks) and N_C → P_C is a fibration of C. With `grpd_k` it needs closure under colimits, which holds;
  3. so M_Gl is a fibration over a contractible space with contractible fibres, and it is contractible;
- the ends of C natural, which is the relative Theorem R in Gl for those terms;
- nothing about C's variance.

So the row is H5 together with the package of §2. **No new input.**

## 4. Canonicity

- **In Gl.** The value of p⦃h⦄ is the transport of p along the path [τ] ⇝ h in M_Gl(τ), in the glued family C_Gl. Its syntactic part is ≡ p⦃h⦄ by determination in 𝒮 (item 1 of §9). Its C-part is the transport in the C-part of C_Gl. That C-part is a transport along [τ]_C ⇝ h_C in M_C only when the structure is glued componentwise (first structures, and last ones whose glued terminal object is componentwise). For a last structure the glued terminal object is (P, U_syn, x) with P over G(U_syn), and the transport lives in P. This is the lesson of K-1 for (nat). Canonicity reads C-parts only at free shapes, so nothing downstream changes.
- **The cells of [τ] ≡ h.** They are p⦃h⦄ at p := refl, so they are covered by this row. This also covers the clash list of `canonicity-new-kernel-assembled.md` §14.1 (fl-unit) and the flc-unit row of §17: each becomes the instance of (unit) at C := (the lift ≡ h) with p := refl, and its uniqueness is determination.
- **The algorithm (a pointer for `canonicity-algorithm.md`, not checked here).** At a closed h the evaluator has to compute p⦃h⦄. When C does not mention h it may use p⦃h⦄ ≡ p (determination). In general, the strength argument of §9 gives a body: build the cell k : [τ] ≡ h entry by entry, then contract k by (coh′), moving p along the (coh-β) cells. At a closed h the cell k is computed on canonical elements. For a first structure these are constructor words, and k is built by recursion on the word from the cells h_e. For a last structure an element is observed, and k is built on each observation, so only to a finite depth for a closed observation. This is the old uniqueness program. It leaves the checker's trusted text but stays in the evaluator. It needs the condition of §7.6 (a) that canonical elements of υ_X are constructor words, or observations for last structures. Owner: the algorithm's author, like K-3 for (nat).

## 5. What changes elsewhere

- `kernel-soundness.md` S.2: in the §6 first and last rows, the clause for (unit) points to §1 here. The note on S117 ("(unit) at entries other than the carriers is open on the sheet") is closed by the rule.
- `theorem-r-proof.md` S.3: a row for (unit), (unit-β) by contraction points to §2. P4's (unit) clause becomes "(form) and (lift); (unit) is P10 over M".
- `kernel-coverage.md`: a row like the (nat) one.

## 6. With one path in place of the rule (added after PR 3597)

`conjectures/answered/kernel-assumptions-2026-12-23.md` §1 (read in `reviews/kernel-assumptions-sections-1-2-check-2026-12-23.md` §1, recorded in `morphisms-by-contraction.md` §9) shows that the rule follows from one premise. The premise is a term k(h) : Path_H(a, h), a list of ≡-cells, with nothing said about k(a). Then p⦃h⦄ := move_C(k(a)⁻¹ · k(h), p), and (unit-β) is the cancellation. Every other step is (coh′) and (coh-β).

**What the rows gain.** The input does not change. A section h ↦ k(h) of the paths from a over M(τ) exists exactly when M(τ) is contractible, so §1 and §3 are as they stand. Two steps get shorter.
- **Theorem R (§2).** The package for k has solutions γ : [τ] ⇝ h in M_{J′}(τ), with no (c, ι) and **no prescription**: (unit-β) is no longer a rule, so the step "on the data with h ≡ [τ], prescribe the constant path and extend by the relative Lemma S" goes. What is left is (S-contr), the space of paths in a contractible space, and (S-face), (S-deg) as in §2. p⦃h⦄ and its β are then terms built from k by (coh′) and (coh-β), so they are covered by those rows (P10 and its comp).
- **Canonicity (§4).** The glued value of k(h) is a path in M_Gl(τ), whose syntactic part is k(h). p⦃h⦄ is a (coh′)-move, so its value is that row's value. There is no separate transport row for an arbitrary C. The K-1 point stays: for a last structure the C-part of the path lives in P (U-3).

**What does not change.** The algorithm pointer of §4 is the same, since at a closed h the evaluator still needs k(h), which is the old uniqueness program. Whether the sheet states (unit) or k is the sheet's choice. These rows hold for either form.

## 7. Inputs beside the carrier: Theorem R and canonicity (added 2026-12-31)

*By "Check kernel derivations and decidability", at the coordinator's request (ledger S117). Argument level, **read, holds** (`reviews/unit-inputs-and-late-duals-reading-2026-12-31.md`, V-1 and V-2 written in). §1 gave soundness for (con) at (lift) with the inputs beside the carrier, the two cases of the sheet (§6, *Inputs beside the carrier*). §§2 to 4 did not treat them, and no other note has their Theorem R or Gl rows. This section writes them. The pattern is that of §§2–4. Only the space of morphisms changes.*

**The two spaces.**
- *(arrow), j ≥ 0.* h = (c, κ₀, κ₁, κᵢ). Write R := X⃗\A/Y⃗ and c_j : ⟦Q_j⟧ → K_j := ⟦Dʲ⟧ ⊗ I, as in `s122-s123-metatheory.md` §1. Then c is a map K_j → R relative to (s, t), and (c[0], c[1], c[i]) is its restriction along c_j. The triple of cells is a path from that restriction to (p, q, r) in Map(⟦Q_j⟧, R): κ₀ and κ₁ on the ends, and κᵢ on the top cell, moved along them by mv. So M_arr(p, q, r) := the fibre of c_j^* over (p, q, r). At j = 0, Q₀ = D¹ and c₀ is the identity. Since S178, mv(c[i]; refl, refl) contracts to c[i], so the point ([p, q, r], e₀, e₁, eᵢ) is the lift and (unit-β) is stated at it, as the sheet does.
- *Residuals, n ≥ 0.* h = (f, κ) with κ : f ; υ ≡ σ. M_res(σ) := the fibre of f ↦ f ; υ over σ, from (W₁, …, Wₙ ▸ A\C) to (A, W₁, …, Wₙ ▸ C). The same for C/A.

Both are fibres of equivalences: c_j^* by (arrow), and f ↦ f ; υ by the currying equivalence, which holds for lists in every gap (`multimap-presentation.md`, read). So both are contractible, and families over them are invariant under their paths, which are of type ≡.

**Theorem R.** At a shape J′, the data are the parameters in 𝒱^{J′} and the point (p, q, r) or σ. The package is P10 with base M(J′), as in §2.
- *(arrow).* ⟦Q_j⟧ and K_j are constant in J′, and c_j is an equivalence, so c_j^* is one into any R, also when R is not pointwise at vertices (H-1 does not enter). M_arr(J′) is contractible. End faces and projections preserve the data and the solutions, since currying is natural in J′ (Lemmas 1.2 and 1.3) and so is restriction along a constant map. This is the (arrow) row of `theorem-r-proof.md` S.3, read as a P10 package.
- *Residuals.* Currying is the adjunction ⊗ ⊣ \, /, which holds in 𝒱^{J′} by P2's definition, naturally in J′ (§4.12 (a)), and for lists in every gap by `multimap-presentation.md`. So M_res(J′) is contractible, natural in faces and projections.
- *(unit-β)* in both: on the data with h ≡ the lift, prescribe the constant path and extend by the relative Lemma S, as in §2. With the one-path form of §6, there is nothing to prescribe.

**T5 in Gl^{(J)}.** M_Gl has to be contractible.
- *(arrow).* Restriction along the glued c_j is the pullback of three restrictions, each an equivalence (`s122-s123-metatheory.md` §1, canonicity). So its fibre M_arr,Gl is contractible.
- *Residuals.* The glued residual is the residual of Gl, which is H3 for Gl (`kernel-soundness.md` §62). So currying holds in Gl^{(J′)} and M_res,Gl is contractible. *It is not componentwise:* its C-part is A_C\C_C ×_{A_C\G(C_s)} G(A_s\C_s), with residuals of C (V-1), as for any closed structure on a comma along a lax monoidal G. So the residual is a last structure whose glued terminal object is not computed componentwise, the case of U-3.

**Canonicity.** The value of p⦃h⦄ is the transport of p along the path from the lift to h in M_Gl, in the glued family C_Gl. Its syntactic part is p⦃h⦄, by determination in 𝒮.
- *(arrow):* the C-part is the transport along the corresponding path in the fibre of c_{j,C}^*, because Gl's restriction is the pullback of the three. Free shapes and their tensors are glued componentwise (Lemma L, (G2)). If X⃗ or Y⃗ is not empty, R is itself a glued residual, and R_C is the pullback of the next item, not the residual of the C-parts. c_{j,C} is an equivalence, so c_{j,C}^* is one into this R_C too (V-2).
- *Residuals:* the C-part lives in the pullback above, not in A_C\C_C alone. This is the lesson of K-1 for (nat) and of U-3, and it is harmless for the same reason: canonicity reads C-parts only at free shapes.
- *The algorithm* (a pointer, as in §4). At a closed h the evaluator needs the path k(h) from the lift. For (arrow) that is the instance at κ := refl, [c[0], c[1], c[i]] ≡ c, so a closed j-cell with an input I has to evaluate to a cylinder [p, q, r] up to its three β cells. For residuals it is [f ; υ] ≡ f, so a closed multimap into A\C has to evaluate to a lift. Both are the condition of §7.6 (a) of `canonicity-algorithm.md` for these formers. Owner: the algorithm's author.

**No new input.** Every step uses (arrow), currying, H3 for Gl and the pullback of `s122-s123-metatheory.md` §1, all read.
