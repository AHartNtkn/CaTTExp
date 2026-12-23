# (DESC-univ) at v = − as a primitive: soundness, and whether one sign gives the other

*2026-12-23, thread "Extend classifiers and fibration colimits". This is the model side of `localisation-from-descent.md` (PRs 2585, 2593). The derivation itself is being read by "Review the Rocq port". By hand, at citation and argument level. Ledger E32.*

## 1. Verdicts

- **(DESC-univ)^− is sound as a primitive over every base,** in C and in the coinductive model D, with the sources the project already uses. Exponentiability is the coop-image of Gepner–Heine's theorem. The higher-dimensional cocone (c_v) is the coop-image of C2 (`lemma-l-all-dimensions.md`). The transfer to D does not depend on the sign.
- **Neither sign is known to follow from the other inside the kernel without (LOC-fib),** and I see no route. The model's sign symmetry is coop, which is not a kernel operation. The kernel's own duality D is a symmetry of the rule set, not a derivation: it turns a derivation at + into one at − only if the D-image of every rule used is available. So the statement in `localisation-from-descent.md` §0 ("Both signs are needed, as far as I know") is right. Counting (DESC-univ) as one schema at both signs is the honest count.

## 2. Soundness of (DESC-univ)^−

The rule (spec §9.2, read at v = −): μ marks every positive-dimensional variable of Γ, and p : E → S := colim_Γ γ is a cartesian fibration (Gepner–Heine's, spec §9.2 "These are Gepner–Heine's cartesian fibrations"). The conclusion is that the comparison colim_Γ[E] → E is `inv`. Here the cocone at v is E_v precomposed with c_v : E_x ⊗ Dᵈ⁻¹ → B_v ×_{γ(x)} E_x, in the same factor order, since D keeps the factor order of ⊗.

1. **Cartesian fibrations are exponentiable.** GHF Def. 3.2.9 defines p as cartesian iff p^op is anticocartesian, and cocartesian iff p^co is. Since co and op commute and are involutions, p is cartesian iff p^coop is cocartesian. coop is an automorphism of ∞Cat. It preserves pullbacks and colimits and commutes with slicing, so (p^coop)^* is the coop-conjugate of p^*. GHC (arXiv:2608.02592) Thm 4.7.3 says every cocartesian fibration is exponentiable. So p^* : ∞Cat/S → ∞Cat/E preserves all small colimits, over every base S. (Loubaton's Thm 3.2.3.15 and Cor. 3.2.3.16, cited for v = +, are stated for left cartesian fibrations. His dual statements give the same, but GHC with coop is enough.) Hence E is the colimit of its base changes to the pieces of the presentation of S.
2. **The pieces at d ≥ 2.** The cocone uses E_x ⊗ Dᵈ⁻¹ and not the base change P_v. This needs c_v to be the localisation at the vertical mixed cells, for cartesian p_x. That is C2 at the sign −, which is the coop-image of C2 for p_x^coop. coop is monoidal for ⊠ without reversing the factor order (GHC Prop. 2.2.37), and (Dⁿ)^coop ≅ Dⁿ (`lemma-l-all-dimensions.md` §4, "The sign −"). C2 holds over every base, because in the model finiteness is not needed (same note, §4, "Any base"). The remaining step, that those cells are already invertible in colim_Γ[E] at μ = all, is the same argument at both signs. It is the step for v = + in `reviews/kernel-shortcuts-desc-marks-check-2026-12-23.md`.
3. **In D.** The transfer of (DESC-univ) to the coinductive model (`kernel-soundness.md` §22 and its review, principle (P)) uses only universality in C and ∞-surjective completion units stable under base change. Neither depends on the variance of p.
4. **Gluing Gl and 𝒱^J.** (DESC-univ) is componentwise and pointwise there (`kernel-soundness.md` §§ on Gl and 𝒱^J). The argument does not use the sign.

So (DESC-univ)^− is sound as a primitive at the same level as (DESC-univ)^+. The base change is at citation level. The d ≥ 2 cocone rests on C2, which is argued and unchecked (the check is assigned to "Check the strict inner interchange proof").

**One correction found on the way.** `lemma-l-all-dimensions.md` §4 said the bases B_v are finite because index contexts are finite. γ(x) is any object, so that was wrong. It is now replaced by the observation that the model lemma needs no finiteness. The finiteness in `dj-over-l.md` §16.5 was needed only for an in-kernel derivation through the finite rule.

## 3. One sign from the other, without (LOC-fib)

- *The model's symmetry is coop,* which reverses 1-cells too. The kernel's D = D_{2,3,…} keeps 1-cells. Neither is an internal operation, since without universes there is no internal op of an object. So the model proof in §2 does not give a kernel derivation.
- *D is a meta-symmetry.* Applied to a derivation of an instance of (DESC-univ)^+, D gives a derivation of the corresponding instance of (DESC-univ)^−. But that derivation uses (DESC-univ)^− itself, since that is the D-image of the rule. D can only show that the two signs stand or fall together.
- *Internal routes tried.*
  - *Factor q through a free fibration.* q is cartesian. The inclusion j : E → Env⁺(E) = Fun^oplax(D¹, S) ×_S E has a cocartesian second leg, so (DESC-univ)^+ applies to that leg. But j* would also have to preserve colimits. Nothing gives that: j has no adjoint over S unless q is also cocartesian.
  - *Retract onto the free cartesian fibration.* E is a retract over S of S ↓ q, through r : (s, e, f) ↦ f*e. Retracts of colimit-preserving pullbacks preserve colimits. But S ↓ q → S is the source map composed with a base change of q, so the argument is circular. The comma's source map is itself only cartesian.
  - *The retract argument of `truncation-from-homs.md` §8.4.* This one works, but it uses (LOC-fib), which is what the derivation removes.

  None of these routes gives a derivation, and no proof that one is impossible is known.

So the choice in `localisation-from-descent.md` §0 is correct as stated: keep (DESC-univ) at both signs, as one schema, and drop (LOC-fib) at both, once the derivation is checked.

## 4. Items

| Item | Owner |
|---|---|
| The derivation of (LOC-fib) itself (Lemmas A, B, §§2–3) | "Review the Rocq port" (reading) |
| Spec §9.2 "Primitive and derived": record (DESC-univ)^− as primitive with the soundness of §2 above, once the derivation passes | "Rewrite the kernel summary sheet" |
| The check of `lemma-l-all-dimensions.md`, including the sign − and the "any base" correction | "Check the strict inner interchange proof" |
