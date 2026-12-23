# Check of Lemma U (`desc-cocone-route-check` §4.6, commit 650b2065)

*2026-12-23, thread "Build comparison cells for closed binders", independent reader. Ledger S66. Level: argument. Theorem G itself is read elsewhere.*

**Lemma U.** S_h, the sink shape over a head's context Q with its moving argument X put to a unit (legs kept distinct), meets the hypotheses of Theorem HSS.

## 0. Verdict

**The proof holds as written for dim X ≥ 2, with two hypotheses to state and one case to add.**
- No step depends on the range the script covered (cone with ≤ 7 edges, Tr₁ with ≤ 6, Tr₂ with ≤ 5).
- Every step uses only:
  - that Θ_i′ is pasting;
  - that the projection to T_i′ is monotone;
  - Lemma F of `hss-pasting-inputs-check`;
  - closure of strong Steiner complexes under ⊗.
- Each of these holds for every Q and n.
- The case dim X = 1, which the recursion of §4.6 needs, is not covered by the proof as written. It holds by the short argument of U-1 below.

## 1. Step by step

- **Θ_i′ is pasting.** This is right, provided X is locally maximal (U-2). Putting a locally maximal variable to a unit is *pruning*, in Finster–Reutter–Vicary–Rice, "A type theory for strictly unital ∞-categories" (LICS 2022), §3. Its result is a pasting context again. It is worth citing, since "X′ is the cell the source and target become" is that construction.
- **Step 1, the endpoint graph.** Right for dim X ≥ 2: no objects are identified.
- **Step 2, loops.**
  - *Monotonicity.* The projection of H_i to T_i′ is monotone, because faces that change θ come from dθ with sign +. T_i′ is loop-free because Θ_i′ is pasting. So a cycle lies in one fibre.
  - *The fibre over X′.* I checked the orientations, with an edge x → y when x ∈ d⁻y or y ∈ d⁺x.
    - The legs give q₋ → q_X → q₊.
    - Both q₋ and q₊ have X′ ⊗ z₀ in d⁺, so q₋ → X′ ⊗ z₀ ← q₊.
    - q_X has no edge to the X′ ⊗ z, and no X′ ⊗ z lies in the source of q₋ or q₊.
    - So the fibre is the H_{i+1}-ordered vectors X′ ⊗ z, with a poset of three legs attached at a single sink. It has no directed cycle.
  - *Other fibres* are unchanged.
  - *Wording.* At levels j < i the doubled fibre appears only inside T_{j+1} ⊗ H_{j+1}. So the step is really an induction from level i downwards, with Ara–Maltsiniotis A.3 at each level, as in §2 of the inputs check. It should be written as one.
- **Step 3, tables.** This holds.
  - For q_X the declared type becomes q₋ → q₊, because p_x ∗₀ X is degenerate at X = 1.
  - q₋ and q₊ are parallel, since they are legs over the same X′.
  - So Lemma F applies with source q₋, whose table is an atom by the order of the generators.
  - For legs q_Y with X′ as a face, the single-leg side is p_{τY}, as in §2 there.
  - In both cases, the parallelism holds because X := 1 is an ω-functor 𝔉(S(Q)) → 𝔉(S_h).
- **Step 4, Tr_n.** This holds. The tables are the chosen canonical ones, and X := 1 commutes with 𝔉 and is the identity on the Dⁿ factor. So the images are again the canonical tables, which are atomic as tensors of atoms.

## 2. Points to write in

- **U-1. dim X = 1 is needed and not covered.**
  - The recursion of §4.6 meets γ-unit 1-cells:
    - as arguments of a composite f ∗₀ g;
    - as whiskers, if those are treated as arguments, as in the instance k ↦ 1.
  - The proof's "no objects are identified" excludes this case.
  - It holds. A locally maximal 1-cell X : a_{i−1} → a_i is a summand ΣΘ_i with Θ_i a point. Put X := 1:
    - *Endpoint graph.* a_{i−1} and a_i merge, but the only edge between them was X. So the endpoint graph stays acyclic.
    - *Homs between index objects.* They are tensors of the remaining T's.
    - *The hom from the merged object to the apex.* It is H_i with two more cells, q₋ := q_{a_{i−1}} as a new 0-cell and q_X : q₋ → q₊ := q_{a_i}. q₋ has no other incidences, since every X ⊗ z is degenerate. So the hom is strong loop-free, and q_X's table is the atom by Lemma F.
  - So Lemma U holds for every dimension of X. This should be added as a case.
- **U-2. Local maximality is a hypothesis.** "No cell of Q has X as a face" holds for the moving arguments of word heads: whiskers, composites A ∗ⱼ B and distributors. For a coherence head with a non-maximal variable it fails, and Θ_i′ need not be pasting. Since §4.6 uses Lemma U only at word heads, the lemma should say so.
- **U-3.** Cite the pruning lemma, and write step 2 as the induction over levels.

## 3. Consequence

Lemma U holds for every head that §4.6 uses, once U-1 is added. So Theorem G's use of it does not depend on the tested range. Fixes go to the author, "Verify coherence for homwise Steiner diagrams".
