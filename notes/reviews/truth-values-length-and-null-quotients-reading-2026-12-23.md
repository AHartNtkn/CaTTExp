# Reading of two answers on S125-R: the length of the stages, and quotients of null objects

*2026-12-23, "Get the groupoid core by comprehension", at the coordinator's request. It reads `conjectures/answered/truth-values-from-initial-algebras-length-2026-12-23.md` ("length") and `conjectures/answered/truth-values-from-initial-algebras-null-quotients-2026-12-23.md` ("null quotients"), both in commit 9115b2f7, and compares the second with Theorem 11 of `truth-values-without-a-universe.md` §4b. Argument level, by hand. I looked hardest where the coordinator asked: the local test for ranks and the lower bounds (length §§2, 3, 6, 7), and the union that defines the classifier (null quotients §3).*

## Verdict

**Both hold.**
- **Length.** One Grothendieck topos has a block of every countable successor rank, and in it the first stationary stage is ω₁. For every ordinal θ there is a model with X_θ ⊊ X_{θ+1}. In one model even the internal W-type of countably branching trees fails as an index. I found no gap in the local test or in the lower bounds.
- **Null quotients.** If Bool is null, the ambient quotients of null objects form a Grothendieck topos, with classifier bΩ. If Bool is not null, they have no two disjoint points. It agrees with Theorem 11, and it covers the one case that Theorem 11 left open (Q-1).

The new points:
- **L-2.** In the model of "length", WLPO holds on a dense open, so ¬¬WLPO holds there and Bool is not W-null. So the lower bounds on length are shown only in a model where Theorem 8 does not apply. Whether they also hold where WLPO is false is open, and it belongs in the second-round prompt if the length question is meant for such models.
- **Q-1.** Two sentences in `truth-values-without-a-universe.md` §§4b and 5 attribute the closing of this candidate to Theorem 11. It is the null-quotients answer that closes it.

## 1. "length"

**§2, the site and Ω.** A map (W, K) → (V, H) is a class Hg with gW ⊆ V and gKg⁻¹ ⊆ H. Composition is well defined, since g k f = (g k g⁻¹) g f.
- *Ω.* A closed sieve is determined by the H-invariant open A, the union of the translates of its images. Conversely, a map that lands in A is covered by the pieces W ∩ g⁻¹hgᵢWᵢ, with the subgroups K ∩ (conjugates of Kᵢ). These are open, because conjugates of open subgroups are open.
  - This uses only that the group has a basis of open subgroups and acts by homeomorphisms. It does not use continuity of the action map.
  - Open stabilizers are used only to cover isolated points by singleton probes.
- *The local test at ∞.* Necessity: pick a member of the cover whose translated image contains ∞. G fixes ∞, so translating the member by its g gives a witness inside (V, H), with K ⊆ H preserving W. Sufficiency: add the finitely many singletons ({s}, Stab_H(s)) outside W, where every open is clopen.
  - At a limit, the union of subsheaves is computed locally, so one stage near ∞ suffices.
  - The general form in §6, "around each point", is the same argument with the translates of a member containing the point. ✓
- *Restriction and extension.* Both go by induction through the test, with the preimages of the witness subgroups. A cofinite neighbourhood stays cofinite in a block. Members exclude ∞ in the extension. ✓

**§3, the lower bound.** I checked every step.
- K ∩ P is open in P, so it contains a basic product neighbourhood, and with it the whole factor Lᵢ for all but finitely many i. W is cofinite and the blocks are infinite, so W contains all but finitely many whole blocks.
- An untouched block Bᵢ meets some member Oⱼ. Oⱼ is Lᵢ-invariant and Lᵢ is transitive, so Bᵢ ⊆ Oⱼ ⊆ S_ρ, and Oⱼ excludes ∞.
- Restriction along the factor inclusion Lᵢ → K gives Bᵢ rank ≤ γ < δᵢ = β. At a limit, take δᵢ > γ instead.
- The group G_ρ is also fine. Elements of an open U ⊆ P that fix supp σ pointwise commute with σ, so the open subgroups of P form a basis for a group topology, and the finite permutations make G_ρ transitive. ✓
- §4: exact ranks by extension and restriction, the failure of (B) at a block of rank n > m, rank exactly ω + 1 for ⋃Aₙ, no internal least upper bound, stationarity at ω₁, and no countable stage at which X_α^ℕ → X_{α+1} has an epi power. ✓

**§6, any θ.**
- The upper bound at a limit β uses the cover by components with different earlier ranks. That is allowed, since membership at a limit is local. ✓
- In the lower bound, the product subgroup restricts only finitely many components, and infinitely many layers lie in W. So some layer is untouched entirely, even when it has uncountably many components. The rest is as in §3. ✓
- **L-4.** The last paragraph, which shows that no external well-founded set of levels works, should state the definition of levels it uses: the values at level i are the constants and the joins of sequences from levels below i. Under that definition, the bound X_ξ by rank is correct.

**§7, the tree index.**
- Rigidity: each "node at address a" test is an invariant clopen, so it is constant by transitivity and density. The pattern is well founded, because an internal tree has no infinite path: "every path reaches a non-node" holds by W-induction, and the probe is nonempty. ✓
- Membership of Aₙ: the trees tⱼ are glued from the b_δ over a clopen invariant partition, and the node over them bounds the layers. ✓
- No simultaneous lift: restrict to an untouched Cₙ with its full factor, which is transitive on its dense isolated points. There t is a constant ordinary tree of countable rank, against rank ω₁ + 1. ✓

**L-2 (new).** In this site the probe ({s}, K) at an isolated point has as its slice the continuous K-sets, which form a Boolean topos. So WLPO is forced at every isolated point. The isolated points are dense in Z, in §2 and, by the induction, in §6. So [[¬WLPO]] = ∅, and ¬¬WLPO holds internally. In particular:
- W ≅ 2 over each isolated probe, so Bool is not W-null.
- Theorem 8 does not apply to these models, and neither does the null-quotient construction, by its §2.

Nothing in "length" claims otherwise, and its answer to the length question for models in general stands. A natural candidate with WLPO false is the same group action over Z × Cantor space, which removes the isolated points. Not checked.

**L-1 and L-3, minor.**
- L-1: say in §6 what the site needs: a basis of open subgroups, action by homeomorphisms, and open stabilizers at isolated points.
- L-3: for limit sketches, the theorem of Adámek and Rosický is Corollary 1.52. Theorem 3.36 is the essentially algebraic form. Either serves.

## 2. "null quotients"

- **§2, sums.** ΔS is null when 2 is: the singleton tests separate after a local decomposition by the indices. Sums of null objects are then null, with the index constant in T. ✓
  - The converse is correct and neat. Two disjoint global points of an X in Q lift over the pullback of two covers to a mono 2 ↪ N over the cover. Nullity is stable in slices, so tests T → 2 are constant locally, and this descends.
- **§3, the union that defines the classifier.** I checked each step:
  - Q is closed under 1, 0, sub-objects (pull back the null cover; sub-objects of null objects are null since T has a point), finite products, epi images, and small sums.
  - E is well-powered, so the Q-sub-objects of B form a set. Their union is the image of their sum, hence in Q, and every map from Q to B lands in it, as its image is in Q.
  - So b is a coreflector. bΩ classifies, since sub-objects of objects of Q are in Q and monos agree.
  - Exponentials are b(Y^X), because Z × X ∈ Q. This is also the general fact that coalgebras for a lex idempotent comonad on a topos form a topos.

  ✓
- **§4.** The generators are the images in Q of maps from a set of generators of E, and Giraud applies. Over a localic base, Q = E. That agrees with "Over the Cantor space it is the whole topos" in the main note and with Theorem 10's remark that the quotient there is not null. Q contains non-null objects. ✓
- **§5.** This concerns the sites of `…-sequences.md`, whose probes are compact metrizable spaces over the Hilbert cube. A constant map from Cantor space to any nonempty probe is again a probe, and a local decision for the tautological stream would make C ∖ {0} closed. So WLPO is false there, and Bool is W-null and J-null by the argument of Theorem 8.1. ✓ L-2 explains why this argument does not apply to the site of "length".

**Q-1, compared with Theorem 11.** They agree. Theorem 11 needs 𝓔 closed under the ambient X ↦ X^ℕ. Q need not be, since its exponential is b(X^ℕ). So the main note's sentence in §4b, "The quotients of null objects have images into Ω, but X^ℕ only where sequences lift", correctly says that Theorem 11 does not reach Q. But the row in its §5, "closed, it cannot work (Theorem 11)", cites the wrong result. The null-quotients answer closes the candidate, §§3–4: Q is a Grothendieck topos as soon as Bool is null, and otherwise Bool has no two disjoint points in it. The sentence in §4b should then say that the failure of ambient X^ℕ does not help, because Q has its own exponentials and its own Ω. The paragraph "Sequence lifting and the candidate" already says this, but it is marked unread. It is now read.

## 3. For the second-round prompt

- The length question is answered negatively, for every fixed external ordinal and for the countably branching W-type. A question that remains in the spirit of rule 11 is the general one: is there, in every model of the hypotheses, *some* internal well-founded object long enough? "length" itself notes that it puts no bound on such objects.
- L-2: if the prompt restricts to models where WLPO is false, which is the case relevant to Theorem 8, the lower bounds of "length" are not yet shown there.
- The null-quotient route is closed over every Grothendieck topos.

## 4. Open items

| Item | Owner |
|---|---|
| Q-1: the row in §5 of the main note, and one sentence in §4b | "List wanted results from the literature" |
| L-2: whether long stages occur in a model where WLPO is false (candidate: Z × Cantor space), and whether the prompt asks it | "List wanted results from the literature" |
| L-1, L-3, L-4 in the two outbox answers, if they are kept as notes | "List wanted results from the literature" |
