# Reading: associativity of substitution from the other rules (S184)

*2026-12-30, "Check kernel derivations and decidability". An independent reading of `associativity-from-connection.md` §8, with §7 and `one-pasting-rule.md` Proposition 1, at origin/main of 06:00 UTC. I tried to break it. By hand. I also ran `tools/map_coherences.py` (516 derived, 0 failed; 40 left) and read 15 of the 40 equations and the researchers' notes behind §4h.*

## Verdict

**The idea is sound, but the proof is not right yet.** Testing a *property* (α invertible) on cubes, instead of building the equation, is the right move, and step 1 holds. **Step 5 of Theorem T is false as a general lemma (N-1).** Its repair needs cubes to be gaunt as well as antisymmetric, and the groupoid factor has to be split off. **Step 4 uses identifications of tensors with groupoids that have no source in K₀ (N-2).** The standard proof of them goes through an equation of pasting, so they are a possible circle. Two smaller points: the uniformity in k (N-3), and the transfer to the new substitution, which is a sketch (N-4). **I find no circle through §4h:** the sources use (tree) only in forms that §7's (nat) cases or Lemma N cover. Until N-1 and N-2 are repaired, the condition in S162 stays.

## The four points of §8.3

**3. Step 1 holds.** In 𝔉(Δ), for the tree with one vertex fattened to w : e → e′, the two composites L(e) and R(e′) name ∂⁻τ_Δ and ∂⁺τ_Δ, because 𝔉 does not see bracketing. So L(e) → R(e′) is of the operation case. Composites over planar trees are themselves coherences (sheet §2, "Over a planar tree"), so the type is operation-free. α and β exist.

**N-1. Step 5 is false as stated.** Claim: if Z is antisymmetric, then arrows a : f → g and b : g → f between maps X → Z force a to be invertible. *Counterexample.* Let Z be the 2-category with one object whose hom is the poset (ℤ, ≤) with + as composition.
- Z is antisymmetric. Every 1-cell is invertible, and s ≤ t ≤ s forces s = t.
- Take f = g : D¹ → Z, both naming 0. Take a with end components 1 and 0 and cell 0 + 0 ≤ 1 + 0. Take b with both end components 0 and the identity cell.
- Both are lax transformations, and a is not invertible, since 0 ≤ 1 is not.

*Where the proof breaks.* "The components at the two ends are invertible and can be contracted" is true for a. But b's end components are then *loops*, here 1 and 0 against a's −1, not the inverse of a's. So what is left of b is an arrow g → ℓ · f · ℓ′, not g → f, and the induction has nothing to apply to.

*Repair.* Prove step 5 only for Z ≃ W′ × Q_m. Maps into the groupoid W′ have every arrow invertible. In the factor Q_m use that it is **gaunt** as well as antisymmetric, in every hom: then invertible components are identities, no loop is left, and the induction goes through. Lemma H (§4c) already gives gaunt by the same induction as §8.2. So the property of cubes to prove with the new substitution should be "gaunt and antisymmetric". *Base case with a parameter:* detection gives maps from a groupoid W″ into Z, not points. In the Q factor these factor through the components of W″ because Q is gaunt. This should be said, since "j = 0 is the assumption" is literally about points only.

**N-2. The identifications in step 4 need a source.** Step 4 uses W ⊗ X ≃ W × X ≃ X ⊗ W for a groupoid W, and hence (W × Q_k) ⊗ (W′ × Q_l) ≃ (W × W′) × Q_{k+l}. Note that detection really gives the *cartesian* W × Q_k, since Cube(X) = Core([Q, X]) and [Q, X] is made from Q ↓ W. I find no note that proves this in K₀.

The usual proof runs like this. A lax square in W ⊗ X at an invertible cell of W is invertible, because its pasting with the square at the inverse is the square at an identity. That pasting is an equation of (coh) over a tree with cells, of the kind S162 derives, which is a possible circle.

Either prove these equivalences in K₀ with the new substitution, or avoid them. One way to avoid them is to prove the property of §8.2 directly for every ⊗-word in objects W × Q_k. But the groupoid letters are not gaunt, so Lemma H's induction does not apply to them as it is.

**2 / N-3. Uniformity in k.** (cubes) and (fill) are stated with the family Q → ℕ and Core([Q, X]), so q : W → ℕ need not be constant. §8.2 proves the property "by induction on k", which is external. For a generic k : ℕ with parameters one needs ℕ-induction inside the kernel. That requires the property as an object over ℕ, for instance Inv of a map, and the step A ↦ A ⊗ I done once, uniformly. The step in Lemma H is uniform, so this looks routine, but it has to be written. With ℕ a set, Q ↓ W splits over the components, by (effective) at ≡, so the cartesian form in step 3 is right summand by summand.

**4 / N-4. The transfer to the new substitution is a sketch.** The rules used in §§4 to 4h have types that mention substitution: (arrow) (c[0] ≡ p), the residual, (tensor), (lift) into ⋆, and the coherences of the operation case. For the new substitution each has to hold again. The argument is that the new operations differ from the old by natural automorphisms r, s and t, which can be moved into the data. That needs r, s and t natural in arrows and cells of every dimension, not only in maps. This is (nat) at signatures with cells, as in §7, and it should be cited. It also needs, rule by rule, that the universal property is invariant under twisting by such automorphisms. I believe it, but it is not written.

**1. Which instances are used: no circle found.**
- *The 40 of §7.* I read `ptM`, `tcC`, `ptR`, `asc`, `d5`, `asu`, `ib4`, `ae3`, `pe1`, `sa2`, `iip`, `jw1`, `avw`, `z4` and `zv`. Each puts a point, or an arrow of points, into a tree of two vertices, or says that such a cell is natural. `zv` says that it preserves a vertical composite, which is the same kind of statement. None compares two composites of multimaps with two or more inputs without a point.
- *The sources behind §4h* (`conjectures/outbox/associativity-from-units-*.md`). The researchers assume a monoidal ∞-category, so I looked for uses of the coherence of ⊗ itself.
  - The interval test's grid: "the two orders agree because both precompose by the tensor of the subdivisions". This is (u ∘₁ f) ∘₂ g ≡ (u ∘₂ g) ∘₁ f with *maps* f and g, a tree of three vertices with no point. So the author's sentence "none ... without a point" is not quite true. But this is one of §7's (nat) cases (a map before a last factor), so it is derived. It also holds for the new substitution, since it comes from (nat).
  - The lift retraction's "associator" is that of arrows, which is Proposition V, not of ⊗.
  - The follow-up answer says "one can arrange this without a pentagon", and the interval test says "we do not need a triangle or pentagon equating the paths".
  - I found no equation between two composites of associators of ⊗.

  So the hand part does not use (tree) beyond Lemma N's triangles and the cases (nat) covers. The circle risk is in N-2, not in §4h.
- *Lemma N itself* holds as a construction, and the three corrections are compatible as written. In step 3 of its proof, t_{⊤,T} ≡ 1 and t_{A,⊤} ≡ 1 use λ_⊤ ≡ ρ_⊤, which holds since ⊤ is terminal.

| | Item | Owner |
|---|---|---|
| N-1 | Step 5 of Theorem T is false for antisymmetric Z (counterexample above). Restrict it to W′ × Q_m, prove cubes gaunt and antisymmetric, and state the base case with groupoid parameters | "Derive the coherence rule's equations" |
| N-2 | Prove (W × A) ⊗ (W′ × B) ≃ (W × W′) × (A ⊗ B) for groupoids in K₀ without equations over trees with cells, or avoid it | same |
| N-3 | Prove the property of cubes by ℕ-induction in the kernel, uniformly in k, for (cubes) | same |
| N-4 | Write the transfer to the new substitution rule by rule, with r, s and t natural in cells of every dimension | same |
