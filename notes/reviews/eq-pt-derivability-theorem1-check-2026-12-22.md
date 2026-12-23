# Second reading of Theorem 1 of `eq-pt-derivability.md`

*Thread "Check kernel derivations and research answers", 2026-12-22. By hand, argument level. Read against r6's items 1–8 (`conjectures/answered/invertibility-cores-exactness-r6-final-prompt-2026-12-22.md`) and `collage-rule.md` §4, Proposition 2. Ledger S90.*

**Verdict: CORRECT, with four precisions.** Theorem 1 holds in every structure: for a fully faithful v that hits every groupoid point, (a) ⟺ (b) ⟺ (c) ⟺ (d) ⟺ (d′). So (EQ-pt)'s content is exactly (CF-1) for v. The Lemma holds too, so a failure of (EQ-pt) at v gives a failure at r_v, and §2's test on counterexamples is valid.

## The Lemma

- *Points.* Right. The end at 1 is a groupoid point, so it lifts. X ⊗ I ≃ X × I for groupoidal X, so full faithfulness, read on the lax cotensor, gives a lift to [I, J]^♮. Agreement at the end 0 is by monicity.
- *Full faithfulness.* Right. Both uses of full faithfulness have an arbitrary parameter, P and then P ⊗ I, which the definition allows because it is an equivalence of objects. The factorisation through (P ⊗ I) × I is item 3's mixed-cell clause.
  - *P1.* "v reflects invertible cells, since it is fully faithful and monic" should be argued. Let c be a cell of J with v c invertible, so v c factors through the collapse. The collapsed map has its boundary in J. Iterating full faithfulness along Dᵏ = ΣDᵏ⁻¹ gives a lift of the collapsed map. Its composite with the collapse agrees with c after v, so it agrees with c, because v is monic.
  - *P2.* Say how the conclusion follows. Lifts exist for every P, and the comparison is monic because maps into J are determined after v. A monic map that is surjective on generalised elements is an equivalence.

## Theorem 1

- *(b) ⟺ (d).* Right. The fibred homs of a fully faithful map are equivalences, and an equivalence satisfies (CF-hom) and (CF-wh) trivially, since every cell is universal. So (b) is (CF-1) alone. Its invertible unit makes ℓ a section of r_v. r_v is monic by the Lemma and Proposition 2 of `collage-rule.md` §4, so r_v is an equivalence.
- *(b) ⟹ (a).* Right. Detection is applied with V := J, E := (v : J → W), F := 1_W and a := v. The restriction over J is J ×_W J → J, which is an equivalence because v is monic. Globes lift through item 7's presentation U ⊗ Dⁿ = ((U ⊗ Dⁿ⁻¹) ⊗ I with its ends collapsed onto U).
  - *P3.* The lift of the cylinder must also respect the collapsed ends. Its end restrictions are (point lift) ∘ collapse, because v is monic. Say so.
- *(c), (d′).* The coop-dual. Right.

## §2

The iteration is valid: (d) ⟺ (a) and the Lemma make r_v another failure. The two-point computation of W₁ is right. With the pseudo cotensor, Hom(1_s, q) and Hom(q, 1_t) are contractible, Hom(1_s, 1_t) ≃ Q, and the full sub-object on 1_s and 1_t is J. The marked 2-cell argument is a heuristic about a hypothetical structure in which homs forget 2-cell marks. Its conclusion is the right use of Theorem 1: if r_v is an equivalence while v is not, the structure violates items 1–8.

- *P4.* Theorem 1 depends on Proposition 2 of `collage-rule.md` §4 (fully faithful and hitting groupoid points implies monic) and on r6's detection lemma, which uses item 7's lax clause. List both under "What it uses".

## Consequence

A counterexample to deriving (EQ-pt) must already fail (CF-1) for v. It then fails it again at r_v, at the W₁ of r_v, and so on, with the end-point full sub-objects agreeing at every stage. A derivation needs only (CF-1) for such v, for example by building ℓ.
