# Check: Kan extension of families without descent

*2026-12-23, by "Find unbiased rules for the kernel", for the coordinator. Read: §3 of `equivalences-without-directed-descent-check-2026-12-23.md` (PR 3330), "Kan extensions, repaired". Used: `yoneda-kan-and-quotients.md` §3, `lost-results-still-wanted.md` §2 (Lemma 1, Proposition B), `equivalences-without-directed-descent.md` §3 (the Proposition), `fibrations-from-cells.md` §§3, 5. Argument level. §2 below is a shorter form of the proof and is **unread**. f ; g is f first.*

## Verdict

**The repair holds, and the gap it repairs is real.** Kan extension of families needs no descent: the row's entry "first, last, lift→" stands. The proof becomes shorter with one remark (§1): all three corners of the pushout are free fibrations. Then the points "μ descends" and "restrict to v = 1" are cases of Proposition B and Yoneda, and nothing has to be glued by hand.

One thing does change for users: the pointwise formula has to be read as a pushout, and not as a plain localisation (§3).

## 1. The corners are free fibrations

Let f : A → B, E → A a fibration, V₀ := T_A E with points (e, u : p e → a′), over B by f a′. Write T_B(Y) := Y ×_B [I, B] for the free fibration on Y → B.

- V = T_B(V₀), with points (e, u, v).
- Q₀ = (V₀ ⊗ I) ×_{V₀} V = T_B(V₀ ⊗ I), where V₀ ⊗ I is over B through the projection to V₀.
- Q₀ → V is T_B of the projection.
- Let w₀ : V₀ ⊗ I → T_B(E) be the arrow (e, f u) → (u_! e, 1) with components ℓ_u and the constant at f a′. Its 2-cell is invertible, so it is given by (lift) at an arrow. It is a map over B. Q₀ → T_B(E) is its extension to the free fibration: (z, i, v) ↦ μ(w₀(z, i), v), which is w_{u,v}.

So L is the pushout of

    T_B(E)  ←  T_B(V₀ ⊗ I)  →  T_B(V₀)

along two maps of fibrations over B.

## 2. The proof

1. *L is a fibration, and the pushout in Fib(B).* This is Proposition B, part 1. It uses (universal)⁻ at ≡ for T_B(L) → L, which is a cartesian fibration, and this case is the Proposition from last structures. It also uses that an invertible cell on the pieces is invertible on the pushout, which is a map into a monic last structure. No descent enters.
2. *Its universal property.* Let F be a fibration over B, W any parameter. By 1 and Yoneda (`fibrations-from-cells.md` §5, for any Y → B), a preserving map W ⊗ L → F over B is
   - a map g : W ⊗ E → F over B,
   - a map W ⊗ V₀ → F over B,
   - and a cell of type ≡ between their two restrictions to W ⊗ V₀ ⊗ I.

   The first restriction is φ_g ∘ w₀. This is the arrow α_F(T g(ρ)), so it is the comparison c_g : α_F ∘ T g → g ∘ α_E followed by a⁻¹. It is vertical over B.
3. *The last two items say that c_g is invertible.* They say that a map out of W ⊗ V₀ ⊗ I factors through W ⊗ V₀. By (eqv) this is inverse data for the arrow, and it is a property. So preserving maps W ⊗ L → F are the maps W ⊗ E → f*F over A that preserve transport. ∎

This holds at every W, so it gives f_! ⊣ f* on the objects Fib(–, –), with the pseudo cells that K1 asks for. K1 needs no separate treatment, since W stands on the left throughout.

*Comparison with the text of PR 3330.* Its steps 1 and 2 are right. In 1, "the laws are glued in the same way" is what Proposition B proves. In 2, both directions are Yoneda for T_B(V₀ ⊗ I) → T_B(V₀).

## 3. The gap, and the pointwise formula

*The gap is real.* The old L inverts w on V ⊗ I. For the fibration structure one needs that a map out of (V₀ ⊗ I) ×_{V₀} V which inverts the arrows of V ⊗ I factors through V. I tried to get this without descent, by contracting the I-direction with min. That gives a cell δ from the map (z, i, v) ↦ (z, 0, v) to 1 on Q₀. To see that a map h : Q₀ → Z which inverts the family sends δ to an invertible cell, one needs its squares at the arrows of Q₀ from i = 0 to i = 1, and to know these arrows is to know the homs of a tensor. That is (C2)⁻ again. I have no proof that it is impossible without it.

*The formula.* By Proposition B, part 2, for c : K → B, c*L is the pushout of the three restrictions. For c = b these are

    E ×_A (f ↓ b)  ←  (V₀ ⊗ I) ×_B (B ↓ b)  →  V₀ ×_B (B ↓ b).

So a map out of (Lan_f E)_b is a map h : E ×_A (f ↓ b) → Z which sends the transport arrows, **as a family over V₀ with v as a parameter from B ↓ b**, to invertible ones. The corollary in `lost-results-still-wanted.md` §2.3 says "localised at the transport arrows of E". In the plain sense of that word, with V ⊗ I in the middle, it still uses (C2)⁻, as the review says. With D→ the two agree. If b and the family are such that V₀ ×_B (B ↓ b) is a groupoid, they agree by (prod).

*Relation to `pointwise-kan-extension.md`.* That note is about functors into an object C and uses Theorem A there. It is not affected.

## 4. Points to write in

| Item | Owner |
|---|---|
| §3 of `yoneda-kan-and-quotients.md`: L as the pushout of §1, with the proof of §2. §3.1 there is then only the identification of φ_g ∘ w₀ with c_g | "Verify the repaired inner interchange proof" |
| The corollary in `lost-results-still-wanted.md` §2.3: the pushout form without descent, the plain localisation with (C2)⁻ | the same |
| A reading of §2 here | the same thread, when writing it in |
