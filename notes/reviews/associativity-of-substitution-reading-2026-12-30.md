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

## Second reading: the repaired §8 (2026-12-30, morning)

*At origin/main of 06:30 UTC, read as a new proof and by hand. I reproduced the count of directed coherences (431 equations and 7 directed coherences about multimaps in the 76 files that vignette 179 imports; the author has 77 files, and the difference is probably `core`). I also checked the step from the old substitution to the reading through ⊗.*

**Verdict.**
- **N-1, N-3 and N-4 are repaired.** (R) on maps from any X removes the old step 5. Theorem C is an induction inside the kernel. The table and (θ) hold where I checked them.
- **N-2 comes back in one place (P-1).** The left half of Lemma (N-2) rests on Theorem C′ of `groupoid-on-the-left.md`. Its proof composes the two-input multimap t with two two-input multimaps, ev_K and ev′_W, into a list of four inputs, and argues with that composite. For the old substitution these are instances of (tree) of a kind that neither the 40 nor the (nat) cases cover. So used as written, they are a circle.
- **The right half (P-2) has the same open question.** It was read at argument level under the whole of (coh), and its equations are listed only by kind.

The repair looks cheap (below). Until P-1 and P-2 are done the condition in S162 stays.

### What holds

- *(R) and (N).* Each is one property: B(Z) is the object of pairs of arrows with swapped ends, and (N) says the diagonal is monic. For products only (R) is needed, so W × Q_k has (R) without (N), as the text says.
- *Lemma R1.* The components at the ends are invertible, and b's become loops that (N) removes. In step 2, a 2-cell with fixed ends, read in the other order of I and I′, is an arrow between the maps X ⊗ I′ → Z in the last gap. a and b give the two directions, and both are read the same way, so the flip of direction does no harm. (R) for Z at the source X ⊗ I′ then applies. ✓
- *Lemma R2.*
  - (i) The step 2 of Lemma H that is used does not use that Z is gaunt. (ii) is `collage-rule.md` Proposition 5. (iii) follows from (thin).
  - (N): the fibre inclusions are monic and I has (N), so loops lie in the fibres or in H_T. ✓
  - (R): step 1 uses that [I, I] → I × I is monic, so the composites are identities by (thin). In step 3 the 2-cells of a and b at h, read in the other gap as in R1, are arrows between maps V → [I, T] that land in H_T, which is rigid by R1. Step 4 applies (ii) to the monic map P → X. ✓
- *Theorem C.* The induction over ℕ is right, given two things that should be said.
  - The locus is that of the family over L, so it holds at generalized k.
  - Q_L ⊗ I is a family over L whose fibres are Q_k ⊗ I. This uses the projection Q_L ⊗ I → L ⊗ ⊤ ≃ L, and that – ⊗ I commutes with pulling back to the points of the set L, by universality.

  (P-3, small.)
- *Theorem T.* Step 5 now needs only (R) of Z ≃ W′ × Q_m, and that holds. The higher equations use R1, step 2, once in each dimension. ✓
- *(θ).* I derived the relation between the old composite and the reading through ⊗ for trees of depth one. Take g ∘₁ h with h : (A, T ▸ X) and g : (X, V ▸ Z). Then the old (ĝ ∘ u) ∘₁ (ĥ ∘ u) is ≡ ĝ ∘ (ĥ ⊗ V) ∘ a⁻¹, using only:
  - the cases of (nat) in §7 (the last map ĝ; the map ĥ between two multimaps u, contracted at (X; w : (X, V ▸ Y)));
  - ⊗ on maps, defined by u ∘₁ ĥ ≡ (ĥ ⊗ V) ∘ u;
  - the definition of a.

  In the same way a point into a slot is λ or ρ, with λ⁻¹ := u ∘₁ t₀. So θ = 1 for lists of at most two inputs holds up to derived cells. *A by-product:* `iip` of vignette 163, one of the 40, is then derived for the old substitution too, by λ_⊤ ≡ ρ_⊤ and bifunctoriality. Deeper trees give one composite of a's that the shape fixes. No equation between two such composites is needed.
- *The table.* The (arrow) row is right by naturality of θ at the point and at the cell i. The operation case has, in the checked part, only the 7 directed coherences listed, and none has a tree of two vertices. ✓

### P-1: Lemma (N-2), the left half

The text says that Theorem C′ uses "no equation of pasting", and that is so. But its step 1 forms t ∘ (ev_K ⊗ ev′_W) : [I, K] ⊗ I ⊗ I ⊗ (I\W) → Z. Its step 3 replaces ev_K along a cell of type ≡ inside that composite and reads off the restriction to the middle I ⊗ I. Both use equations between composites of trees whose vertices have several inputs, for instance (u ∘₁ f) ∘₂ g ≡ (u ∘₂ g) ∘₁ f with f and g two-input multimaps, and insertions into a list of four inputs. For the old substitution, before Theorem T, these are not available. Theorem T step 4 uses the Lemma, so as written this is a circle. `groupoid-on-the-left.md` is also marked unchecked in the index.

*Repair.* The Lemma is about objects, so prove it with the new substitution, after §§4 to 4h, and then use it as it stands. For the new substitution the equation above holds by naturality of a′ in its third input and bifunctoriality of ⊗ alone. Both sides come to û ∘ (f̂ ⊗ ĝ) ∘ a′⁻¹_{A,B,C⊗D}, with no pentagon. I checked that one. What is to do: list every equation between tree composites that the proof of C′ uses, and check that each comes out of naturality of a′, ⊗ on maps and λ/ρ, without an equation between two composites of a′.

### P-2: Lemma (N-2), the right half

The "checked" of `groupoid-on-the-right.md` Theorem C was a reading at argument level, under the whole of (coh). The text lists its equations by kind (§8.4, 4). It needs the same audit as P-1: each equation either has lists of at most two inputs, so that θ = 1, or holds for the new substitution by naturality alone. Its use of descent, Theorem A and gluing over I comes after §§4 to 4h for the new substitution, which is the right order.

| | Item | Owner |
|---|---|---|
| P-1 | Theorem C′ (left half of Lemma (N-2)) uses tree composites with several multi-input vertices. Run it with the new substitution, and check that each equation needs only naturality of a′, bifunctoriality and λ/ρ | "Derive the coherence rule's equations" |
| P-2 | Audit the equations of `groupoid-on-the-right.md` Theorem C in the same way | same |
| P-3 | Theorem C: say that the locus is relative, and that Q_L ⊗ I has the fibres Q_k ⊗ I over the set L | same |
| N-1, N-3 | repaired, read | — |
| N-4 | repaired, read, apart from P-1 and P-2 | — |
