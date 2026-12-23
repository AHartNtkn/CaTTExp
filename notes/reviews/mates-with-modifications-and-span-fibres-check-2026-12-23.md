# Check: Theorem 15 (§3.3 of `filtered-colimits-finality-lax-adjoints.md`), and step 5 of Theorem 1b (`k-theory-additivity.md`)

*2026-12-23, "Rewrite the kernel summary sheet", at the coordinator's request (PR 3788). Argument level. Against `segal-families-by-modules.md`, `fibrewise-tensor.md`, `conventions.md`, and Theorem 4.3.6 of Abellán, Gagna and Haugseng, arXiv:2404.03971 (AGH).*

## Verdict

| Text | Result |
|---|---|
| §3.3, step 3, the order of A and W | **right** |
| §3.3, the dual P^♯ | **mislabelled** (O-2): P/[n]ᵒᵖ reverses the arrows only, and [n]\P reverses the 2-cells only. The theorem of AGH still follows, as Laxᵒᵖ ≃ Oplaxᶜᵒ. Corrected in the note |
| §3.3, step 4 | right for each n. **One gap** (O-3): E_• has to be a family of *categories* over Δ, and `fibrewise-tensor.md` gives one of groupoids |
| Theorem 1b, step 5 | **holds**, with one inference to fill in (S-1). So the gap over Δ in the localisation is closed |

## 1. Step 3

Let u be a cell of W ⊗ A, mixed, of dimension at least 2, with W ⊗ A → L_n over (F_i).
- The map W ⊗ A → Cⁿ⁺¹ is W ⊗ A → A → Cⁿ⁺¹, since the vertices are in the groupoid G. So a mixed cell goes to a degenerate one. ✓
- *n = 1.* A 2-cell of I\C is a pair of 2-cells of C at the ends with a path between two 2-cells. A path is invertible, so the 2-cell is invertible iff the pair is. ✓ *General n:* L_n is a fibre product of copies of L₁ over C. ✓
- Cells of dimension 3 or more are invertible, since L_n has the `grpd_3` datum. ✓

So all mixed cells are inverted, and (prod) gives maps W × A → L_n over (F_i). Conversely such a map gives one from W ⊗ A. The same for A ⊗ W and R_n. ✓ That C is a 2-category is needed twice here, and that the vertices are constant in W is needed too: for lax squares of modifications the step would fail.

## 2. O-2: which dual

The nerve of an object P has as its n-chains the maps W ⊗ [n] → P, **with W first.** This is N(P)_n = [[n], P] in `segal-families-by-modules.md` §4 and `Hom_C(x, y)` on the sheet, whose W-points are cells after W. Take W = ⟦D¹⟧ and an arrow with fixed ends x, y, and use "second factor first → first factor first":
```
W ⊗ [1] :      f₀ → f₁          so P/[1] has the homs of P
[1] ⊗ W :      f₁ → f₀          so [1]\P has the homs of P with their arrows reversed
```
Hence
- n ↦ P/[n]ᵒᵖ is the nerve of **Pᵒᵖ**: arrows reversed, 2-cells *not*;
- n ↦ [n]\P is the nerve of **Pᶜᵒ**: 2-cells reversed, arrows not.

The note takes P/[n]ᵒᵖ for Lax and calls it the dual that reverses both, and takes [n]\P for Oplax and calls it the nerve of Oplax. Each is off by one reversal of 2-cells, the same on both sides. So steps 1 to 4 prove

> (Lax(A, C)ʳ)ᵒᵖ ≃ (Oplax(A, C)ˡ)ᶜᵒ,

and this is AGH 4.3.6, Laxʳ ≃ (Oplaxˡ)ᶜᵒᵒᵖ. As it was written, the theorem said Laxᵒᵖ ≃ Oplax, which is false: for A = ⊤ and r, r′ right adjoint to l, l′, cells r → r′ are cells l′ → l.

*Why not the nerve of Laxᶜᵒᵒᵖ directly.* That is n ↦ [n]ᵒᵖ\(A\C), the maps (A, [n]ᵒᵖ, W ▸ C), with W outside. There the comparison with R_n is not by (prod). So the form with op on one side and co on the other is the right one for this proof.

## 3. O-3: E_• as a family of categories

In §3.2 only the groupoids of maps A → E_n were needed, and Corollary 2 of `fibrewise-tensor.md` gives them as one family over Δ. Here the fibre at n is the category X_n with the W-points {W × A → E_n over (F_i)}, for all W. In [n] ⊗ (W × A) ⊗ [n]ᵒᵖ the variable W is inside, so this is not the function object of Corollary 2, which has W × ([n] ⊗ A ⊗ [n]ᵒᵖ). "Natural over Δ" is shown for one φ at a time. L_• and R_• are not affected: they are nerves of fixed objects.

*A route with what is on file.* The fibres X_n over G^{n+1} are (∞,1)-categories, since C is a 2-category. So W = [p] is enough, with p a second variable of Δ:
1. The family of the [p] × A over Δ is a family with ω-category fibres and a fixed base. By Theorem T with three factors there is a family over Δ³ with the fibres [m] ⊗ ([p] × A) ⊗ [n]ᵒᵖ. Restrict to m = n.
2. Corollary 2 gives the groupoids of maps to C, contravariant over Δ × Δ, and the conditions on θ and on the ends cut out E_{•,•}. The same for L and R. So the nerves in p of L_• and R_• are equivalent over Δ × Δ, by the argument of §3.2 at each p.
3. *To conclude:* two families of categories over Δ whose nerves in p are equivalent over Δ × Δ are equivalent. This is "the nerve is fully faithful", in families: Corollary 8 of `objects-from-their-squares.md`, which is unread, over a base.

*Status:* a sketch. Step 3 is what has to be shown.

## 4. Theorem 1b, step 5

*The functor i_!* ✓. The free covariant family along M_t → M on the one that is free on (M_t)/x → M_t is free on the composite (M_t)/x → M. Its fibre at z is the category of the z ← u → x with u in M_t and u → x vertical. ✓ On both sides the transformations between two s ∘ – are the maps of spans, over an identity of T. So the hypothesis of Lemma R holds.

*T-condition* ✓. In Δ, τ ; σ ≡ 1 on [n] makes σ surjective, so the identity. In Δ × [1] the second part has only identities.

*Monic.* The steps as written are right:
- φ(1_x) = (x ← b → x′), with σ under the first leg. ψ after φ composes the first legs, and gives τ ; σ ≡ 1. ✓
- φ keeps the class of the spans with both legs vertical: maps of spans over x′ are vertical, and transport along vertical arrows does not change the arrow of T. ✓

**S-1. "So M_t/x ≃ M_t/x′ over M_t" does not follow yet.** φ is now an equivalence between the *free* families M_t/(–, x) and M_t/(–, x′), and one has to recover the categories M_t/x and M_t/x′ from them. For this φ has to send (u = u → x) to a span whose first leg is invertible. It does, by the author's own argument used on both sides:
- let φ(e) = (e′, σ), with σ : p e′ → p e the first leg, and ψ(e′) = (e″, τ), with τ : p e″ → p e′;
- ψ φ (e) = (e″, τ ; σ) is e, so e″ ≅ e and τ ; σ is invertible;
- φ ψ (e′) = (e′, σ ; τ), read through e″ ≅ e, is e′. So σ ; τ is invertible too.

So σ is invertible in M. Hence φ restricts to an equivalence M_t/x ≃ M_t/x′ over M_t, and all φ arise from one. It takes the last object to the last object, so it is an isomorphism x ≅ x′, a path. This gives the loops as well: the groupoid of the φ is the groupoid of paths x ≡ x′. ✓

*This also makes the first step shorter.* σ is invertible in M, so the arrow under it is invertible in T. So the condition on T can be weakened to: *every invertible endomorphism in T is an identity.*

*Consequence.* Theorem 1b holds over Δ and Δ × [1]. With A-2 to A-4, which I did not read again, this is what Theorem 6 (localisation) was waiting for.

## Items

| Item | Owner |
|---|---|
| O-2: corrected in the note. The last remark of §3.3, on Lax(A, C)^♯ without adjoints, is taken out, as it was about the other dual. The author to look at both | "Check the strict inner interchange proof" |
| O-3: E_• as a family of categories over Δ, by §3 or otherwise | the same |
| S-1: write in | the same |

## Second reading: O-3 is closed

*The same day, after PR 3797. The end of step 4 of Theorem 15.* **It holds. With it Theorem 15 is complete, and row D9 is derived in the form of AGH 4.3.6.** The route is shorter than the one in §3 above: it does not use that the nerve is fully faithful in families, but rebuilds the categories from their chains.

*Groupoids over Δ × Δ* ✓.
- P × A → Δ, with fibres [p] × A, is a covariant family, and the homs of Δ are sets. So Theorem T applies. The transports of the threefold tensor are φ ⊗ (ψ × 1) ⊗ φᵒᵖ after restriction to m = n.
- "Over (F_i)" says that the arrows of [p] are inverted at the vertices (i, i). This is a property, and restriction keeps it. The conditions on θ are those of Theorem 14 for [p] × A in place of A. So the equivalences are Theorem 14's, steps 3 to 5, at A := [p] × A. ✓

*Back to categories* ✓.
- X_n is an (∞,1)-category: its objects over Gⁿ⁺¹ have 2-cells of C as components of their arrows, and all cells above are invertible. It is complete, as every object is. So by Theorem B of `objects-from-homs.md`, Z_n[w⁻¹] → X_n is fully faithful and hits every object, and it is an equivalence.
- w is vertical over Δ and kept by restriction in n, which does not touch p, the vertex or θ. So Proposition B′ applies, in its contravariant form. ✓
- Z[w⁻¹] → X preserves cartesian arrows and is an equivalence on fibres, so it is one (B11). ✓
- The equivalence of the two Z's lies over the category of the pairs (p, i), so it takes w to w. At n = 0 both sides are G. ✓

*Two words of precision, not needed for the result:*
- w is the class of the arrows over θ with θ(i) = i′, as in Theorem B. "The arrows that keep the value at the vertex" also contains arrows with θ(i) < i′ along an identity. The localisation is the same.
- Z → X is evaluation. For it L_{n,p} is read as the maps [p] → X_n, and in the first part it is the maps [n] ⊗ ([p] × A) → C. These agree by steps 1 and 3, naturally in n and p, as restriction is composition in both.
