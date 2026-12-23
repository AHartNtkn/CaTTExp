# Check of `fibrations-from-cells.md`: commas, cocone families and Yoneda

*2026-12-23, "Verify the repaired inner interchange proof", at the coordinator's request (S113, S114). By hand, argument level. The form of Fib(X) in `../fibrations-by-lifts.md` is taken as given, since "Extend classifiers and fibration colimits" reads it. So is (lift) at cells, with the corrections. f ; g is f first.*

*Another reading was merged while this one was written: `fibrations-from-cells-check-2026-12-23.md`. The two are independent and agree. This one adds the orientation in Lemma 1 (S-1), which that one did not see, and the edges of Propositions 4 and 5, which it did not redo. Its F-1 to F-4 are not repeated.*

## Verdict

| Part | Verdict |
|---|---|
| §1, the counterexample and the correction | **right.** The gap condition of `cells-of-structures-second-reading-2026-12-23.md` §5 is the same clause |
| Lemma 1 | **holds, with the 2-cells turned round** (S-1) and one sentence on uniqueness (S-2) |
| Lemma 2, Propositions 1, 2, 3 | **right.** All displayed types agree with the rule |
| Propositions 4 and 5 | **right,** with one sentence on gluing over the middle fibre (S-3) |
| Yoneda, all five points | **holds** |
| §6, the rows | right as "given (lift) at cells" |

Nothing here is unsound or needs a further rule. The open input of `pointwise-kan-extension.md` §5 is settled, given the rule.

## 1. Lemma 1

**S-1. Orientation.** The arrow w is a cell between maps W → T E, and ℓ is a cell between maps out of T E. So w comes first, and the rule of the sheet gives
```
σ_w :  ℓ_t ; α(w)  →  w_E ; ℓ_{t′}
```
The note has the opposite direction, although its own convention for k_r is this one. The proof is the same after reversal:
1. *v* as in the note, with ℓ_t ; v ≡ w_E ; ℓ_{t′}. It exists because the 2-cell φ of w is invertible: v has to lie over cod w, and p(w_E ; ℓ_{t′}) ≡ p w_E ; f′ ≡ f ; cod w by φ. Now σ_w is a cell ℓ_t ; α(w) → ℓ_t ; v. Its image in X is φ, by c, which is the cell used for v. So it is a 2-cell of Q over the identity of cod w, and σ_w ≡ ℓ_t ▹ τ for one τ : α(w) → v.
2. *At the parameter I.* The square from w_E to v with sides ℓ_t, ℓ_{t′} has a filler ℓ_t ; v → w_E ; ℓ_{t′}, which is the given cell. It factors through ℓ_w by a square α(w) → v with sides 1, whose filler is a cell τ′ : v → α(w). The composite with ℓ_w has the filler (ℓ_t ▹ τ′) ; σ_w. So (ℓ_t ▹ τ′) ; σ_w ≡ 1.
3. Hence ℓ_t ▹ (τ′ ; τ) ≡ 1, and τ′ ; τ ≡ 1. For the other order, the square on α(w) with sides 1 and filler τ ; τ′ is sent by ℓ_w to (ℓ_t ▹ τ) ; (ℓ_t ▹ τ′) ; σ_w ≡ σ_w, as the identity is. So τ ; τ′ ≡ 1. ∎

**S-2. Uniqueness and the sides.** In 3, uniqueness at the parameter I joins two *squares*. To compare the fillers, the joins of the two sides must be trivial. They are: at each end the join lies over the identity of a point of Q, and there it is unique, because P is an equivalence in every dimension. A sentence should say so.

*Squares used:* one in E and its image in X, each with a filler of type ≡. Both come from (lift) at k = 1 for the cone (a, b, r).

## 2. Propositions 1 to 3

- *T Y.* k_f : f ; g → 1 ; (f ; g) ✓. For v = (w, b, ψ : (f ; g) ; b → q w ; f″), the filler of ℓ ; v is f ; (g ; b) → (f ; g) ; b → q w ; f″ ✓. So P is composition with the associator, as a map of limits over the generic parameter.
- *X ↓ s.* The entry is r : x → s y, so the type is (g ; f) ; s(1) → g ; f ✓. P sends ψ : f″ ; s w → b ; (g ; f) to its composite with the associator ✓.
- *Base change.* i⁻¹ ; b g : p e → b x′ ✓. The entry i has type ≡, so its component is a cell of type ≡, and after contraction P is P_E beside the component in X′ ✓. It agrees with `fibrations-by-lifts.md` §4.
- *s ↓ t* is the base change of s ↓ C along t ✓.
- *Composites.* An arrow out of e over f ; k factors first in the base through ℓ^Y, by P_Y, and then in E, by P_E ✓.

## 3. Propositions 4 and 5

*The component.* m has source E ×_B W. So its component at an arrow over (w, k) is a cell between maps Y_w → C, by the corrected definition ✓. E ×_B – preserves the pushout W ⊗ [2], since it has a right adjoint, the last structure ∀(b, E ×_B W → C) ✓.

*The squares,* each as (from, to) with the type c_r ; (v ◃ κ) → (u ◃ κ) ; c′_r:

| Square | between | filler |
|---|---|---|
| (1, g) | c ∘ pr → ĝ | 1 ; g → 1 ; g |
| (g, 1) | (g ; k)^ → k̂ | g ; k → (g ; k) ; 1 |
| (1, g, 1) | (1, g ; k) → (g, k) | the two above, on the two edges |
| (g, 1, 1) | (g, k) → (1, k) | g ; 1 → g ; 1, and units |
| (v, 1) | v̂ → b ∘ pr | v ; 1 → v ; 1 |
| (1, v) | ŵ → (w ; v)^ | 1 ; (w ; v) → w ; v |
| (1, v, 1) | (w, v) → (w ; v, 1) | the two above |
| (1, 1, v) | (w, 1) → (w, v) | units, and 1 ; v → 1 ; v |

All fillers are units, so on a long edge each is determined by its two sides ✓.

*Proposition 4.* The ends of ℓ are m and m ; g ✓. The square of m̂ at ρ is that of m ∘ π followed by one of a cell that is constant along ρ, so it is invertible ✓. R(V₀) starts at m ; g and ends at m″ ✓. For P(R V₀): on the first edge q*V₀ is m ∘ π, so with (1, g) it is ℓ. On the second it is V₀ ; (g, 1) ✓. For R(P V): on the first edge (1, g) ; (g, 1) has the sides g and g and a unit filler, so it is the constant g ✓. The long edge of n is P(V) ✓.

*Proposition 5.* pr ∘ R_v ≡ pr, since lifts of f ↓ B over B are constant in A ✓. R_v commutes with ρ, since both are cells into a comma with the same components and unit fillers ✓. The first composite: on the second edge it is R_v ; V₀|₁ = R_v ; m ✓. The second: (1, v) ; (v, 1) has the sides v and v, so it is constant, and R_v after it is v_* by Lemma 2 ✓.

**S-3. Gluing on Y_{w,v}.** Two cells on a pushout are joined if they are joined on the two pieces **and the joins agree on the middle fibre.** In each of the four comparisons the joins at the middle fibre are coherences over the same cells (for example m ; (g ; 1) ≡ m ; g), so they agree. One sentence is enough.

## 4. Yoneda

- *Point 2.* The 2-cell of w = (1, f′) is f ; f′ → 1 ; (f ; f′) ✓. Lemma 1 gives ℓ_{(gy,f)} ; α(w) ≡ ℓ_{(gy, f;f′)}. The property P for ℓ_f and for ℓ_{f ; f′} gives it for α(w), by cancellation ✓.
- *Point 4.* The cell h(ℓ_{((y,1),f)}) is over the parameter T Y, by restriction along (y, f) ↦ ((y, 1), f). So the comparison α(h s y, f) → h(y, f) is one cell of maps out of T Y, and is natural by itself ✓. It is over 1 in X, and invertible since both arrows have P ✓.
- *Point 5.* With W on the left the word is (W, T Y, I), so the cells ℓ stand after both, next to T Y ✓. The equation p ∘ g ≡ q ∘ pr_Y forgets W, as it should ✓.
- *The false statement* is excluded at point 4 only, since point 2 needs nothing of g ✓.

## 5. Items

| Item | Owner |
|---|---|
| S-1 is applied in the note with this review. S-2 and S-3, one sentence each, too | done |
| Mark the rows of `wanted-results.md` §3.2a "given (lift) at cells" | "Verify the repaired inner interchange proof", with this review |
| `pointwise-kan-extension.md` §5: the input is settled, given the rule | "Find unbiased rules for the kernel" |
