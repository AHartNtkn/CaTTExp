# Descent for contravariant families from descent for covariant ones

*2026-12-23, ledger S115. "Check the strict inner interchange proof". **A sketch, unread,** handed to "Verify the repaired inner interchange proof", which owns the question whether the sign v can leave (universal) and (effective). D⁺ and D⁻ are descent for cocartesian and for cartesian fibrations. Fun is the function object for ×.*

## 0. Claim

> D⁻ is not a separate assumption. With last structures, (cells), (img), (prod) and lift→, D⁺ gives a classifier for contravariant families with given fibres. Every contravariant family over a glued base has its fibres in a given family, so it can be glued by gluing maps into the classifier.

By standard 14 the sign should then go from (universal) and (effective). It stays in the definition of Fib^v, and in the condition on N → P for last structures, where it costs nothing: "of either variance" is one clause.

## 1. A function object out of a covariant family is contravariant

> **Lemma 1.** Let N → P be a cocartesian fibration and Π := ∀(q : X → P, σ : N ×_P X → Z). Then Π → P is a cartesian fibration.

*Sketch.* For s → q(x), transport of N gives N_s → N_{q x}. Compose it with σ. As a term: α⁻ : P ↓ q → Π has the σ-part N ×_P (P ↓ q) → N ×_P Π → Z. No descent is used.

## 2. The classifier

Let M → K be a family over a groupoid.
1. Let B be its covariant classifier with El → B (`directed-classifier.md`). By `equivalences-without-directed-descent.md` it needs D⁺ only.
2. Let Bᵒᵖ be the opposite category (`wanted-rows-second-batch.md` §4). It is a full image in Fun(B, B″), with B″ the covariant classifier for the homs of B. So D⁺ again. It comes with a family R → Bᵒᵖ × B, covariant in both, with R_c = c ↓ B.
3. Put El⁻ := ∀(q : X → Bᵒᵖ, σ : R ×_{Bᵒᵖ} X → El over B, preserving transport over B). By Lemma 1 it is contravariant over Bᵒᵖ. By Yoneda its fibre at c is El_c. And Hom_{Bᵒᵖ}(c, c′) ≃ Hom_B(c′, c) ≃ Fun(El_{c′}, El_c), acting by transport.

## 3. What it classifies

> **Lemma 2.** Let W be a groupoid and E, E′ cartesian fibrations over W × I. Maps of fibrations E → E′ are pairs of maps on the ends that commute with transport.

*Sketch.* It is enough that E is the pushout L⁻ of E₁ × I and E₀ along t : E₁ → E₀. Compare homs between objects.
- *In L⁻, from f in E₀.* Glue the covariant family C over L⁻ by D⁺ at ≡: f ↓ E₀ over E₀, and over E₁ × I the pullback along the projection of G := t*(f ↓ E₀). Maps of fibrations from this second part to F are maps G → F|₀, by (DESC-maps)⁺ at →. So C represents the fibre of F at f, and the arrows from f to (y, 1) are the arrows f → t(y).
- *In E* the same holds by the property P of cartesian lifts.
- Then use full faithfulness tested on objects. The cores are those of the ends.

> **Theorem.** Maps S → Bᵒᵖ are the cartesian fibrations over S whose fibres are merely among the M_k.

*Sketch.* As in Theorem 2 of `directed-classifier.md`: the object Cl of (s, c, E_s ≅ El⁻_c) is fully faithful over S, tested over Core(Cl), where Lemma 2 applies, and it hits every object.

## 4. D⁻

- *(effective)⁻ at ≡.* Given E_B, E_C and an equivalence over A, take K := Core(B) ⊔ Core(C) with the fibres. The two families are maps B → Bᵒᵖ_M and C → Bᵒᵖ_M, writing Bᵒᵖ_M for the object of §2. They agree on A, so they give one map out of S. Pull El⁻ back.
- *(universal)⁻ at ≡* is known without descent.
- *(effective)⁻ at →, with an arbitrary map h : E₁ → E₀ over A.* One needs that h is the same as an arrow A ⊗ I → Bᵒᵖ_M between the classifying maps. *The step that is open:* lax cells between maps into the classifier are arbitrary maps over A. Route: let H be the object of pairs (a, an arrow of Bᵒᵖ_M over a that acts as h). Test H → A on objects, and on homs over Core(H), where a 2-cell of Bᵒᵖ_M is a transformation between functors of the fibres.
- *(universal)⁻ at →, over any A.* From the previous item, or by Lemma 2's method with A in place of W. Then the arrows from f to (y, 1) also carry a factorisation in A, as in Lemma 3 of `universal-from-descent.md`. Not written.

## 5. The two rows left

- *Algebras of a monad* need §§2 and 3 only: contravariant families over D with given fibres are maps D → Bᵒᵖ. They do not need the open step.
- *The total object as a lax colimit.* `universal-from-descent.md` proves the comparison for covariant families. Its only contravariant input is that pulling back to an end of the cylinder preserves pushouts ({0} → I is a cartesian fibration), and that is (universal)⁻ at ≡, so last structures. So D⁺ is enough there. *To check:* that `universality-new-kernel.md` §5 has no other use of D⁻.
- *Theorem A of `pointwise-kan-extension.md`* uses D⁻ at → for maps over a groupoid. That is Lemma 2.

So even without the open step of §4 no wanted row seems to need D⁻.

## 6. What to check first

1. Lemma 1, with the condition "preserving transport over B" added, and its lifts with the property P.
2. Lemma 2, the description of maps out of C.
3. That the opposite category and the classifier use no D⁻ through a citation.
