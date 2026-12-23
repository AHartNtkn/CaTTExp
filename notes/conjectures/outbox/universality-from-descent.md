# Universality of the lax cylinder along cocartesian fibrations from descent axioms

## Setting

Work in an (∞,1)-category 𝒜 equipped with:
- finite limits and finite colimits;
- a monoidal "Gray" tensor ⊗, with unit ⊤, preserving colimits in each variable;
- objects Dⁿ (globes) and the walking arrow I = D¹.

𝒜 also carries a class of maps called **cocartesian fibrations**, and for each such p : E → B a class of maps of total spaces over B called **cocartesian maps**. The model to keep in mind is 𝒜 = Cat_(∞,ω), with Gepner–Heine's Gray tensor and Gepner–Heine's cocartesian fibrations (arXiv:2607.18418, Def. 3.2.9).

For a cocartesian fibration p : E → B, write P := (B ⊗ I) ×_B E, using the projection B ⊗ I → B ⊗ ⊤ = B. A *vertical mixed cell* of E ⊗ I is a cell w ⊗ i, where w is a positive-dimensional cell of E lying over an identity of an object of B and i is the generating arrow of I. Write κ : E ⊗ I → P for the comparison map.

## Axioms

The fibrations are assumed to satisfy the following.

1. **Closure.** Cocartesian fibrations are stable under base change and composition, and they contain equivalences and product projections X × Y → Y.
2. **Pseudo descent.** Let S be a finite pseudo colimit (a colimit in 𝒜) of a diagram γ. Restriction is an equivalence from cocartesian fibrations over S to compatible families of cocartesian fibrations over the γ(x). Here compatible means: with *invertible* comparisons, and with *all* maps of total spaces over S, not just cocartesian ones.
3. **Lax descent at the cylinder.** Let B ⊗ I be the one-arrow lax colimit of 1_B. Then:
   - cocartesian fibrations over B ⊗ I are triples (E₀, E₁, t : E₀ → E₁), where t is any map over B;
   - cocartesian maps between such fibrations are given by cocartesian data on the pieces, with invertible comparison.
4. **Gray versus product.** E × I is the localisation of E ⊗ I at all mixed cells w ⊗ i.

No axiom says that base change along a cocartesian fibration preserves colimits. Axiom 2 implies this for pseudo colimits indexed by diagrams of dimension ≤ 1.

## Known

- In 𝒜 = Cat_(∞,ω) every cocartesian fibration is exponentiable (Gepner–Heine, arXiv:2608.02592, Thm 4.7.3). From this, together with Loubaton (arXiv:2406.05425) Prop. 3.1.3.2 and Ex. 4.2.3.12, one gets that κ : E ⊗ I → P is the localisation at the vertical mixed cells, for every cocartesian p and every base B.
- Without the restriction to vertical mixed cells the statement fails. Over B = I, consider the universal Gray cocone of 1_I. It is a map E ⊗ I → Z that does not factor through P.
- For B = ⊤, the statement is Axiom 4.

## Questions

1. **(Main.)** Do Axioms 1–4 imply that, for every cocartesian fibration p : E → B, the comparison κ : E ⊗ I → (B ⊗ I) ×_B E is the localisation of E ⊗ I at its vertical mixed cells? Equivalently: do they imply that maps P → Z, for arbitrary Z, are exactly the maps E ⊗ I → Z that invert the vertical mixed cells? If not, give a structure (𝒜, ⊗, fibrations) that satisfies Axioms 1–4 and in which this fails.
2. If the answer to 1 is no, which single additional axiom, weaker than "base change along cocartesian fibrations preserves all colimits", makes it true? A candidate is: base change along cocartesian fibrations preserves the lax colimit B ⊗ I.
3. *(Fallback.)* The same as Question 1, for B = I only.
