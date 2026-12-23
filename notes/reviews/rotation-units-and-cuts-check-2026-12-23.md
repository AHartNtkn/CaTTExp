# Check of Lemma U: units and cuts in the half turn (D33)

*2026-12-23. Thread "Check kernel derivations and decidability", at the coordinator's request (PR 4065). By hand, argument level. Read: `iterated-spans-and-morita.md` §5.3, which answers G-1 of `reviews/rotation-answer-check-2026-12-23.md`. The places to press were:*
- *whether the index categories compose strictly under cuts, coarsenings and discarded components together, and not only one at a time;*
- *whether empty grids give the units.*

## 0. Verdict

- **Part (1) holds:** E(σ) ≃ ∏ over the letters of G_0 of X([1]^m). The units come out right, empty grids included. The proof in the note is a sketch. A complete one, in three steps, is in §1 (U-1). One convention has to be fixed: an empty side of a rectangle has a position (U-2).
- **Part (2) does not hold as stated.**
  1. For a coarsening or a cut, no functor K_{σ′} → K_σ with Φ_σ ∘ K_f = Φ_{σ′} can exist: the two strings have different grids.
  2. The arrows "image under the coarsening" exist only on rectangles that are full preimages.
  3. A coarsening changes the root rectangles by spare cells, so the mixed composites are not equal as sets. This is the point the answer itself warned about (§2, with an example).

  So G-1 is not yet closed, and D33 still waits on it. The repair is a change of formulation, not new mathematics: define E by a right Kan extension, which is strictly functorial by construction, and prove one initiality statement, which reduces to part (1) (U-3).
- **Facts 1 and 2 hold.** So do the time squares, and with them the strict composition under simplex maps alone, faces and degeneracies included.

## 1. Part (1)

**K_σ is thin, and Φ_σ is faithful.** Every arrow of K_σ between two rectangles is sent by Φ_σ to the restriction, to the target rectangle, of the composite vertex map f_{s,t} : G_t → G_s of Δ^m, followed by an inclusion. An arrow out of u goes to the unique arrow out of the initial object [0]^m. So parallel paths have equal images, and K_σ is a poset. Every object receives an arrow from a := (0, G_0), by a time arrow to (s, G_s) followed by a restriction.

**U-1, a complete proof of (1).** Let F := X ∘ Φ_σ.
1. *Split off u.* The objects under u form an upward-closed set U, closed under composition. So K_σ is the pushout of K′ := K_σ \ {u} and the cone U^◁ along U. Hence E(σ) ≃ F(a) ×_{lim_U F} ⊤, because a is initial in K′.
2. *Time 0 is enough.* Let U₀ be the objects of U at time 0. For (t, Q) in U, the objects of U₀ that map to it have a least element, α_{0,t}^{-1}Q. It lies in U₀ by fact 1, applied to the three ways (t, Q) can be reached from u. So U₀ → U is initial, and lim_U F ≃ lim_{U₀} F.
3. *Cells.* On U₀ the arrows are restrictions, and F is right Kan extended from the letter-free cells, which form a discrete set, by the Segal condition. This includes the rectangles with an empty side, where F is X(…, [0], …) ≃ ⊤, the empty product. So lim_{U₀} F ≃ ∏ over the letter-free cells of G_0 of X([1]^m).

With X(G_0) ≃ ∏_{cells} X([1]^m), the fibre over the units is ∏_{c ∈ S_0} X([1]^m). ∎ The note's proof says the same in words. This form makes clear which limits are used, and that every one is finite.

**Units.**
- A letter of G_t with no letter in its preimage, that is, a nullary input born at time t, receives a composite u → (s, α^{-1}c) → (t, c). Its image is [1]^m → [0]^m in Δ^m, so the letter takes the unit, as the analysis requires.
- For S_0 = ∅ and G_0 = [0]^m, E(σ) = ⊤.

So empty grids give the units.

**U-2, a convention.** "Inverse images compose as sets of cells" loses information when a side is empty. Every rectangle with an empty side has no cells, but different ones of them are different objects, and their restriction arrows are inert maps [0] → [r] at different vertices. So rectangles must be products of **vertex intervals** [a, b], with a = b allowed. Inverse images compose as vertex intervals too, since f_{r,s}([f_{s,t}(a), f_{s,t}(b)]) is the interval [f_{r,t}(a), f_{r,t}(b)]. With this convention, Φ_σ is well defined and K_σ is thin.

## 2. Part (2)

**Simplex maps.** K_θ(s, Q) = (θ(s), Q) is right. Objects go to objects because inverse rectangles of composites are iterated ones, and arrows go to arrows. Degeneracies send the identity time arrow to an identity. Composition is strict. This holds.

**Coarsenings.** Let γ : σ′ → σ tie adjacent ranks.
- *The grids differ.* An object (s, Q′) of K_{σ′} has Φ value Q′, a rectangle of the finer grid. No object of K_σ has that value, so a functor K_γ with Φ_σ ∘ K_γ = Φ_{σ′} cannot exist. What the note describes, K_{σ′} and K_σ together with arrows from one to the other, is a collage. That is a different construction, and part (2) has to be stated for it.
- *Arrows only on full preimages.* An active arrow of (Δ^op)^m from Q′ to γQ′ exists, as the restriction of the vertex map, only if Q′ = γ^{-1}(γQ′). A single letter-free cell c′ that is tied to a letter cell ℓ′ has none: the vertex map sends the coarse cell to c′ ∪ ℓ′, which is not inside c′. So the arrows "image under the coarsening" have to be indexed by the coarse rectangles Q, from γ^{-1}Q to Q. Those preimages are not in general objects of K_{σ′} and must be added.
- *The root rectangles change.* Example, with m = 2:
  - at level 0, a 2 × 2 grid with letters (1,1) and (2,2), mapped identically to level 1, where both are roots;
  - a coarsening that ties ranks 1 and 2 of the first axis at both levels;
  - in the coarse string, the root rectangle of the first root at level 0 is one cell, whose preimage under γ is {(1,1), (2,1)};
  - in the fine string, the root rectangle is {(1,1)} alone.

  So "the root rectangles before and after correspond" is not an equality of sets. A cut after a coarsening and the coarsening of a cut give different rectangles, which differ by spare cells. Comparing them takes the compression arrows, so the mixed composites are not strict as the proof says. This is exactly the case where the answer warned that projection from a whole grid need not commute on spare ranks. The note says that case is avoided, but it reappears here.

**Cuts.** The component's grid is the compression R̄, and the original has R. So Φ is again not preserved, and the cut too is a collage, not a functor over (Δ^op)^m. Two remarks on the direction:
- The note's compression arrow R̄ → R of (Δ^op)^m inserts units, so it points from the component to the original. A map E(σ) → E(σ_c) needs arrows the other way. They exist: the vertex injection R̄ → R of Δ^m skips the spare positions, and gives X(R) → X(R̄), which multiplies spare cells into their neighbours or drops them at the ends. On supported values these are the identity, by the unit laws.
- Discarding components is projection to some of the components. It is covered once cuts are.

## 3. The repair (U-3)

Make strictness automatic and keep the computation of (1).
1. Let Str be the category of supported strings with the maps generated by the four kinds. Let T be the category of pairs (σ, Y), where Y is any rectangle at a time of σ (as vertex intervals, U-2), or u. An arrow (σ′, Y′) → (σ, Y) over f : σ′ → σ is an arrow Φ(Y′) → Φ(Y) of (Δ^op)^m that is the restriction of the vertex maps of f and of the α's:
   - over a coarsening, from γ^{-1}Q to Q;
   - over a cut, from R to R̄ by the vertex injection of §2;
   - over simplex maps, as in K_θ.

   Composites are composites of vertex maps of Δ^m, so T → Str is a functor, and T is thin over Str.
2. Put E := π_*(X ∘ Φ), the right Kan extension along π : T → Str. Then E(σ) = lim over σ/π. This is a functor Str → C by construction, with no strictness to check.
3. The one statement to prove: K_σ ↪ σ/π is initial, or directly E(σ) ≃ ∏_{c ∈ S_0} X([1]^m). This is the computation of U-1 over σ/π. Its sources are still a and u, and steps 1 to 3 go through as long as:
   - every object of σ/π that receives an arrow from u has a letter-free preimage at time 0 of σ (fact 1, which coarsenings and cuts keep, since they map letters bijectively and non-letters to spare cells);
   - the Segal condition applies on the rectangles at time 0.

The maps of the four kinds are then equivalences on E, by (1) at both ends, as the note says. I have not written step 3 out for all four kinds. It is the remaining check, and its ingredients are facts 1 and 2 together with U-1. **Owner: "Extend classifiers and fibration colimits"** (D33).

## 4. Open items

- U-3, the reformulation of part (2) and its initiality check. Owner "Extend classifiers and fibration colimits". D33 waits on it.
- U-1 and U-2, to write into §5.3. Same owner.
