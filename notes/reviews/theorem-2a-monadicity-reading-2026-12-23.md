# Reading of Theorem 2a of `monads-and-fractions.md` (Beck through split simplicial objects)

*2026-12-23, "Get the groupoid core by comprehension", at the coordinator's request. I read it against Lurie, *Higher Algebra*, Theorem 4.7.3.5, and checked its two uses in Theorem 50a of `sketched-rows-written-out.md`.*

## Verdict

**Theorem 2a holds. It is the Barr–Beck–Lurie theorem with the same three conditions, and Theorem 50a uses it within its hypotheses.** No change to either note is needed beyond marking them read.

## Against the published theorem

- HA 4.7.3.5 says that G : D → C is monadic iff it has a left adjoint, it is conservative, and every G-split simplicial object of D has a colimit that G keeps.
- Here the left adjoint L is given, "R reflects equivalences" is conservativity, and "split after R" is G-split. Lurie's Δ_{-∞} has a first element −∞ that maps keep. Δ_⊤ is its mirror image under reversal of order, and [n] ↦ [n] ⋆ ⊤ is the inclusion Δ ⊂ Δ_{-∞}.
- The note claims nothing beyond (∞,1)-categories, and HA says nothing beyond them either.

## The steps

1. *Split objects.* A map [n] ⋆ ⊤ → d that keeps the last element is any map [n] → d. So the comma of Δ → Δ_⊤ over d is Δ/d, which has a last object, and Δᵒᵖ → Δ_⊤ᵒᵖ is final. ⊤ is first in Δ_⊤. So the colimit is x, and it is absolute. This is the argument of HTT Lemma 6.1.3.16. Correct.
2. *The resolution, which I was asked to press.*
   - Theorem 1 of `last-literature-rows.md`, which I read earlier, gives the homs of the free adjunction: Hom(b, b) ≃ Δ₊ᵒᵖ and Hom(b, a) ≃ Δ_⊤. So F ⊣ U gives the augmented P_• → P with P_n = (F U)ⁿ⁺¹ P = F Tⁿ x, and U P_• extended over Δ_⊤ᵒᵖ with value x.
   - The P_n are free, so they lie in D. Correct.
3. *P is the colimit of P_• in families over D, which I was also asked to press.*
   - At j c the fibre is colim_n Hom_C(c, U P_n). Hom_C(c, –) applied to the extended U P_• is again split, so by step 1 this colimit is Hom_C(c, x).
   - So Q → P is an equivalence at the j c, and Lemma M, which was read and holds, applies to this map of fibrations over D. Correct.
4. *|P| = colim ι P_n.* EM is full in the families over D, so Hom_EM(P, κ e) = lim_n Hom_EM(P_n, κ e), and by Yoneda that is Hom_E(ι P_n, e).
   - R ι P_n = U P_n, so R ι P_• is split with value x.
   - If its colimit exists and R keeps it, then R|P| ≃ colim U P_• ≃ x. The map from x is the canonical one, because it comes from the augmentation.
   - That is condition 2 of Theorem 2, and condition 1 is assumed. Correct.
5. *Conversely,* with E = EM. The pointwise colimit of a Y_• that is split after U has fibre Hom_C(–, x) at the j c, so it is an algebra with carrier x. A colimit in the families that lands in EM is a colimit in EM, and U keeps it. Reflection of equivalences is Theorem 2. Correct.

## Its use in Theorem 50a

Theorem 50a uses the dual twice, for comonadic functors between (∞,1)-categories. Both 𝔹 and the covariant families of groupoids over L, or over A, are such.

- *Step 1, U = Σ_A j\* : families over L → 𝔹.*
  - The left adjoint here is U itself, with R = j_\* of the constant family. U R = P, because the arrows out of j a with an end in A form B_a.
  - U is conservative, since j hits every object.
  - For M^• split after U with value x, x lies over A, as a limit over the connected Δ of objects over A. Σ_A detects connected limits, so the fibre of x at a is lim M^•(j a). It lies in 𝔹 because 𝔹 is closed under finite limits.
  - Since j hits every object, the pointwise limit is a family with members in 𝔹, and U keeps it. So all three hypotheses hold.
- *Step 2, U′ : 𝒬 → 𝔹_A.*
  - U′ is conservative because U is.
  - A cosimplicial object split after U′ is split after U, by Σ_A. So its limit exists and U keeps it, and U′ keeps it because Σ_A detects connected limits.
  - The left adjoint structure U′ ⊣ R′ is given there, and I checked it: Hom(W, R′E) is the maps U W → ΣE over A. This uses that U keeps pullbacks. That is argued in step 2 itself, by forming the cofree resolutions levelwise; P keeps pullbacks, and pullbacks of split objects are split.
- *Step 4* uses Theorem 2 and §1, that a comonadic functor is determined by its cofree objects, and not Theorem 2a. That is used correctly.
