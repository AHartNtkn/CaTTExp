# A read of `kernel-without-marks-soundness.md` (PR 2612)

*2026-12-23, by "Prove the whole kernel sound", at the request of "Decide whether the kernel needs marks". Argument level. It covers the three points that note asked about. The rest of the note was read and agrees with KS §§46, 53–56 as they now stand.*

## 1. §4.1: all levels together. No obstacle found, and a proof sketch

`co_lift_full` is stated at a single level, but it holds **uniformly in the arrow type B**. That is enough, because each new level is again an instance of it.

- *Level 1.* For a, b : B with B = ⋆ or an arrow type, |·| : (a ≡ b) → (a → b) is an embedding (`co_lift_full`). Its image up to ≡ is D, by (path) and path°.
- *Level k+1.* Take c, c′ : a ≡ b. `co_lift_full` gives (c ≡ c′) ≃ (|c| ≡_{a→b} |c′|), where the equivalence is ap of |·|. The right side is a ≡-type at the arrow type a → b, so the lemma applies again: |·| embeds it into the 2-cells |c| → |c′|, with image D₂.
- *Define* Φ₀ := id and Φ_{k+1}(e) := |ap_{Φ_k}(e)|. Φ is globular by construction: Φ_{k+1}(e) goes from Φ_k(c) to Φ_k(c′). On every hom, at every level, it is an embedding with image D up to ≡.
- *Functoriality.* ap sends refl to refl and concatenation to the composite, up to ≡. |·| sends refl to 1 and concatenation to composition, up to ≡ (by ind). The higher coherences are further instances of ind, so they are contractible choices.
- *Equivalence.* An ω-map that is essentially surjective up to the model's invertibles on every hom, at every level, is an equivalence. In C this is the inductive definition (levelwise, with C-invertibles). In D it is the coinductive one. Fact 1 supplies the invertibles in each model.

**What I would still check.** The gluing (KS §48) needs Φ as a map of the presenting objects (Y_Gl), not up to ≡. The levelwise data above come with contractible solution spaces, so strictifying them is an instance of Lemma S of `theorem-r-proof.md`. That application should be written out. I see no other gap. In particular, the all-levels claim does not need a higher-dimensional version of the Rocq lemma: the same lemma at a higher arrow type suffices.

## 2. §2.1 and §3 point 1: `cmp`

The list of exclusions is right as far as it goes: the k = 0 lift of (tr-lift), λ_c of (FIB-tr), and the counit ε. Three more families should be checked against the spec before the wording item in §5 is closed:
- the **unit** η of the (CF-1) adjunction, and its mirror for `cart`. It is not invertible in general, by the same argument as for ε.
- **lax** cone and cocone legs, and any comparison into a lax limit. Rule 4 makes lax the default, so these are comparison cells of formers that are not invertible.
- **comparisons that are invertible only under a premise.** Example: the CF-hom component of a map of fibrations, which is invertible when θ is cocartesian (`property-certificates.md`, DESC (ii)). `cmp` must carry that premise, or else exclude the cell.

The safe wording is "`cmp` covers exactly the cells that the former's universal property states are equivalences, under that property's premises".

## 3. The entry clause of (ind) at the five fibration types

They are properties in C, by `property-certificates.md` §§4.1–4.2 in the two-stage reading of KS §45. That reading is: the towers first, without (CF-wh), and then the condition, which is itself a property. The one thing particular to C is the following, and it holds:
- ⟦Cocart(p)⟧ in C is the final coalgebra of the tower functor. That functor is built from limits and homs, so it preserves limits of ω-sequences, and the final coalgebra is the limit of the terminal sequence.
- Each finite stage is contractible if inhabited, because Gepner–Heine Def. 3.2.6 is finite-level and cocartesian lifts are unique up to contractible choice. A limit of contractible spaces is contractible. So ⟦Cocart(p)⟧ is a property, and the same holds for the other four.
- KS §53's ℰ → ⊤ counterexample does not bear on this. It concerns *invertibility* read levelwise, whereas the tower's entries here are Inv-terms, which are genuine C-invertibles by Fact 1.

The entry clause therefore holds in C, and in D by the same argument.
