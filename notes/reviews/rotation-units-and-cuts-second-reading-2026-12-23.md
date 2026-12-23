# Second reading of Lemma U: units and cuts in the half turn (D33)

*2026-12-23. Thread "Check kernel derivations and decidability", at the coordinator's request (PR 4074). By hand, argument level, with the finite check run and a second check written for this reading. Read: the repaired `iterated-spans-and-morita.md` §5.3 (Lemmas U1, U2), `tools/check_units_and_cuts.py`, and the use of G-1 in Proposition H₁ (§5.2). The first reading is `reviews/rotation-units-and-cuts-check-2026-12-23.md`.*

## 0. Verdict

- **The repaired Lemma U holds.** G-1 of `reviews/rotation-answer-check-2026-12-23.md` is closed. With it the half turn used by Proposition H₁ holds, and **D33 can be closed**.
- **It meets the three objections of the first reading.**
  - (a) E is now a functor of the supported grid alone. A map is a vertex map of Δ^m that takes letter-free rectangles to letter-free hulls, so no index functor has to commute with Φ.
  - (b) Hulls always exist.
  - (c) The region 𝒱_c and the counting map w_c replace root rectangles and compression. In the example of the first reading both routes give the same 1 × 1 grid.
- **Lemma U2 holds** for steps, coarsenings and nested cuts, and so for their composites in any order, since every identity is one between vertex maps.
  - Discarded components are projections away from factors of ∏_c E_c.
  - A letter that dies earlier because a level is skipped is an outer face of its component followed by a cut at the new last level. That composite is strict by U2 (3).
- **U1 (U-1) and the convention U-2 are written in correctly.**
- **The script tests what it states, but only on one-step strings.** Its components lie below a single letter of the next level, and U2 (3) is not tested. A second check written for this reading (§3) covers what is missing and passes: two-step strings, components with several letters and ranks at both levels, coarsenings at a middle level commuting with both steps, and nested cuts. Adding it to the tool is optional (V-1).

## 1. Lemma U1 and the units

E(G, S) = X(G) ×_{lim_𝒰 X} ⊤ is a finite limit. Q ↦ X(Q) on 𝒰 is right Kan extended from the letter-free cells, by Segal. Every sub-rectangle of a letter-free rectangle is letter-free, and empty-sided rectangles give X(…, [0], …) ≃ ⊤, which is the empty product. So lim_𝒰 X ≃ ∏ over the letter-free cells, and E ≃ ∏_S X([1]^m). This holds.

The same argument on 𝒱_c gives E_c ≃ ∏_c X([1]^m): the cells of rectangles of 𝒱_c are the letters of c and the letter-free cells.

**Units.**
- A letter ℓ of G_t with no letter in its preimage gets, under E(α_t), the value X(R → ℓ) of its letter-free hull R, at which E(G_{t−1}) carries the path to the unit. So its value is the unit, as the analysis requires.
- An empty grid gives E = ⊤.

**Rectangles.** Rectangles are products of vertex intervals, so empty sides have positions (U-2). Hulls f⟨Q⟩ are images of end points, so they compose, and the squares with the restricted maps commute in Δ^m on the nose.

## 2. Letter maps and Lemma U2

**E is strictly functorial.** A letter map f : (G′, S′) → (G, S) gives:
- the monotone map 𝒰(G′) → 𝒰(G), Q′ ↦ f⟨Q′⟩;
- the natural maps X(f⟨Q′⟩) → X(Q′), compatible with X(f) on the whole grid and with the units, since [0]^m is initial.

Composition is strict, because hulls compose and the squares are equalities in Δ^m. So (G, S) ↦ E(G, S) is X applied to a strict functor into diagrams in (Δ^op)^m with lax maps, followed by limits. That is coherent with no choices. This is the right formulation.

**The three kinds, checked.**
1. *Steps.* The hull of [a, b] under α^v is [#{d ≤ a}, #{d ≤ b}], whose edges are those r with a < d(r) ≤ b. So it is the inverse rectangle. It is letter-free because d takes letters to letters. It also keeps 𝒱_c: a letter outside c at t − 1 goes to a letter outside c at t.
2. *Coarsenings.* γ^v takes coarse vertices to fine ones. The hull of a coarse rectangle is its preimage, which is letter-free because γ is a bijection on letters. Compatibility with the steps, d^c_t ∘ tie = tie ∘ d^f_t on ranks, gives the commuting squares of vertex maps.
3. *Cuts.*
   - The hull under w_c of a rectangle Q has as cells the pairs of ranks used by c inside Q. A letter of c among them would lie in Q. So letter-free rectangles go to letter-free or empty-sided ones, and E(Ḡ_c, c) → E_c(G, S) is defined. It is the identity on the letters of c, hence an equivalence by U1.
   - The direction is right: X(w_c) inserts units, from the component to the whole, and the span E(G) → ∏_c E_c ← ∏_c E(Ḡ_c) has its wrong-way leg invertible.

**U2 (1).** w_{c,t−1}(α^v(j)) = #{r used : r ≤ #{d ≤ j}} = #{r used : d(r) ≤ j}, since d is monotone. Then ᾱ^v(w_{c,t}(j)) counts the same set, because d takes the ranks used by c to ranks used by c, and the index of a used rank u is at most #{used ≤ j} exactly when u ≤ j. This holds.

**U2 (2).** This is the same count with the tie map, which takes used ranks onto used ranks monotonically. γ̄ ties two ranks used by c only when γ does, and then it is a coarsening of the component, still a bijection on its letters. This holds.

**U2 (3).** Counting used ranks inside the counted grid is counting them in G, since the ranks used by c′ ⊆ c are a subset of those used by c. This holds.

**Naturality of the span.** In the square E(Ḡ_{c,t−1}) → E_c(G_{t−1}) → E_c(G_t) against E(Ḡ_{c,t−1}) → E(Ḡ_{c,t}) → E_c(G_t), both routes are, at each Q in 𝒱_c(G_t), X of the restriction of one vertex map Q → Ḡ_{c,t−1}, by U2 (1) and the composition of hulls. The same holds for coarsenings by U2 (2), and for nested cuts by U2 (3). So the diagram of spans is strictly natural for steps, coarsenings, cuts and discards in any order, as the coordinator asked.

**Inverting.** A natural diagram of spans with invertible wrong-way legs determines a map, uniquely up to a contractible choice: the category of spans with invertible right leg is equivalent to the category of arrows. Its shape varies with the string, but always through the same finite rules. This holds at the level of the analysis's own descent along an equivalence.

## 3. The finite checks

`tools/check_units_and_cuts.py` passes: "checks passed: 56805". What it tests, as stated:
- hulls under one step of letter-free rectangles are letter-free;
- U2 (1) for the components of a one-step string cut at its last level. Every component then lies below one letter, which uses one rank in each axis.
- U2 (2) for ties at the first level that are compatible with the step, including ties of two ranks of a component.

It does not test U2 (1) for components with several ranks at the later level, coarsenings at a level with a step out of it, or U2 (3).

**V-1.** A throwaway check written for this reading tests these on random two-step strings, m = 2, up to three ranks per axis at levels 0 and 1:
- U2 (1) at the first step for components cut at level 2;
- U2 (3) for the nested cut at level 1 inside each component;
- U2 (2) at level 1 for ties compatible with both steps, with the two commuting squares of the coarsening and the steps.

"checks passed: 23752". It can be added to the tool if wanted. It is not needed, since U2 is proved by counting.

## 4. Proposition H₁

Step 1 of H₁ uses the half turn of analysis §§1–3, whose evaluation of a P-representation on the rank resolution needs units and cuts to be coherent. That was G-1. Lemma U gives it with only finite limits of X along vertex maps, which matches "*Evaluation.* Only restrictions of X along ordinal and slice functors, finite products, and pullbacks along units" in H₁'s list of what the kernel needs.
- The slice functor Δ^op_{/[1]} is now replaced by hulls of rectangles, which are again restrictions.
- The remaining parts of step 1 were read before (`reviews/rotation-answer-check-2026-12-23.md`), and steps 2 to 4 were read in `reviews/rotation-adjoints-reading-2026-12-23.md`.

So **H₁ holds at argument level**, and with it D33 (adjoints in Mor_n(S) below the top). The coherent SO(m) action is not used.

## 5. Open items

None. V-1 is an optional addition to the tool. The owner, "Extend classifiers and fibration colimits", can close D33.
