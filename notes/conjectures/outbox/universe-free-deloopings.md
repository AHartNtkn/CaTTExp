# Univalent families without a universe: delooping Aut(F) for every n-type F using only descent

## Setting

Work in a dependent type theory 𝕋 in the style of homotopy type theory, **without any universe**. 𝕋 has:
- Σ-types, identity types (with J), a unit type, and dependent products Π_{x:A} B(x) for type families (so, semantically, every slice is locally cartesian closed);
- higher inductive pushouts A ⊔_C B with dependent elimination into **type families** (not into a universe);
- n-truncations ‖–‖_n for every n ≥ −1, with dependent elimination into families of n-types;
- **descent for pushouts** as a rule: given families P over A and Q over B and a fibrewise equivalence e : P(f c) ≃ Q(g c) over C, there is a family R over A ⊔_C B with R(inl a) ≃ P(a), R(inr b) ≃ Q(b), and transport along glue(c) corresponding to e(c). Also the matching rule for maps of families: fibrewise maps over the pieces that commute with e glue, uniquely up to homotopy;
- **descent along truncation**: families of n-types over a type Y extend uniquely along Y → ‖Y‖_{n+1}.

Every rule is valid in any ∞-topos, where families are maps into the base and descent is van Kampen-ness of colimits. Without a universe, no type of types and no map into one is available. Large elimination is replaced by the two descent rules.

A type family El over B is **univalent** if, for all x, y : B, the transport map (x = y) → (El(x) ≃ El(y)) is an equivalence. The type (El(x) ≃ El(y)) is formed with Σ, Π and identity types.

For a type F, a **univalent F-family** is a pointed type (B, b₀) with B connected (‖B‖₀ contractible) and a univalent family El over B with El(b₀) ≃ F. If F is an n-type, B is then an (n+1)-type, and B is the delooping BAut(F) of the higher group Aut(F) = (F ≃ F).

Write "E is merely F over I" for a family E over a type I with ∀ i. ‖E(i) ≃ F‖₋₁.

## Known

- With a univalent universe 𝒰, BAut(F) := Σ_{X:𝒰} ‖X = F‖₋₁ is a univalent F-family (Buchholtz–van Doorn–Rijke, *Higher groups in homotopy type theory*, LICS 2018).
- Rijke's join construction (*The join construction*, arXiv:1701.07538) builds the image of f : A → X, for X locally small, as the colimit of iterated fibrewise joins A, A *_X A, …. The map from the k-th stage to the image is (k − 2)-connected. Applied to F : 𝟙 → 𝒰, the stages need only the identity types of 𝒰 at F, i.e. equivalences, together with descent to define the codes on each stage. That is Milnor's construction of BAut(F). Rijke uses the universe to define these codes.
- Wärn (*Path spaces of pushouts*, arXiv:2402.12339) describes the identity types of a pushout by a zigzag construction, without univalence beyond descent.
- For a set F (n = 0), a univalent F-family exists in 𝕋. Take B the 1-truncated higher inductive type with a point b₀ and loops l(g) for g ∈ Aut(F), with l(gh) = l(g)·l(h) and l(1) = refl. Take El from descent, with fibre F and transport by the action. Univalence at (b₀, b₀) is (b₀ = b₀) ≃ Aut(F), proved by encode–decode with the codes defined by descent.
- If a univalent F-family exists, it classifies. For every type I, maps I → B correspond, by pullback of El, to families over I that are merely F. Proof: for E merely F over I, the family i ↦ Σ_{b:B} (E(i) ≃ El(b)) is a family of propositions (by univalence) that are merely inhabited (by connectedness), hence contractible. This uses only Σ, Π and identity types.

## Questions

1. **(Main.)** Prove that for every n ≥ −1 and every n-type F, 𝕋 constructs a univalent F-family. Alternatively, give a model of 𝕋 (a structure validating every rule above) and an n-type F for which no univalent F-family exists.
   A candidate construction, uniform in n, is the finite join construction: A₀ := 𝟙 with E₀ := F; A_{k+1} := A_k ⊔_{Fr(E_k)} 𝟙 with Fr(E_k) := Σ_{a:A_k} (E_k(a) ≃ F), and E_{k+1} the family obtained by descent from E_k, F and the tautological equivalence on Fr(E_k); then B := ‖A_{n+2}‖_{n+1} with El from truncation descent. If this works, prove that the transport map (x = y) → (E_k(x) ≃ E_k(y)) on A_k is (k − 2)-connected, using only the two descent rules, so that it becomes an equivalence after (n+1)-truncation at k = n + 2. If it fails, say which step needs a universe.
2. Can the construction be done uniformly as one rule schema, so that the contexts and proof terms are generated from n by a fixed procedure? Or does every known construction need data, such as the coherence cells of a truncated bar construction, whose size and shape depend on F beyond its truncation level?
3. *(Fallback, only if 1 is out of reach.)* In 𝕋, prove the connectivity estimate for fibrewise joins: if f : A → X is m-connected and g : B → X is m′-connected, then A *_X B := A ⊔_{A ×_X B} B → X is (m + m′ + 2)-connected, using only the two descent rules (no universe).
